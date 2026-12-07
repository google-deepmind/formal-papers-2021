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

public import Papers.arxiv_2111_00597.TimeVaryingOcp

/-!
# A Posteriori Error Bounds for the Time-Varying Coercive Discrete Optimal Control Problem

Formalizes the reduced basis a posteriori error bounds for `(\hat{P})` and `(\hat{P}_N)` from
Section 4.2 (`rb_mpc_arxiv.tex`, lines 1210–1282, building on Section 2.2, lines 655–814) of
Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for Parametrized
Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`), under
standard Lean axioms: adjoint residual and coupled adjoint energy bounds, optimal control error
bound `tvDeltaControl` (`prop:ExpOptControlErrBound`), optimal state and repaired optimal adjoint
error bounds, DWR cost functional error bounds (`tvDeltaOptCostConstrained`,
`tvDeltaOptCostUnconstrained`), and `ZeroInit` sharpenings for `y₀ ∈ Y_N`. -/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

namespace TimeVaryingParabolicOcp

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
  calc τ * |∑ k : Fin K, f k (v k)| ≤ (Real.sqrt τ * Real.sqrt τ) *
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
  calc |τ * ∑ k : Fin K, f k (v k)| ≤ Real.sqrt (τ * ∑ k : Fin K, ‖f k‖ ^ 2) * (B / Real.sqrt α) :=
        (abs_tau_sum_strongDual_le hτ f v).trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
    _ = (Real.sqrt (τ * ∑ k : Fin K, ‖f k‖ ^ 2) / Real.sqrt α) * B := by ring
    _ = _ := by rw [← Real.sqrt_div hnn α, div_mul_eq_mul_div, mul_div_right_comm]

private lemma sqrt_le_three_scaled {x c₁ c₂ c₃ a b d : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : x ≤ c₁ * a ^ 2 + c₂ * b ^ 2 + c₃ * d ^ 2) :
    Real.sqrt x ≤ Real.sqrt c₁ * a + Real.sqrt c₂ * b + Real.sqrt c₃ * d := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hc₁, Real.sq_sqrt hc₂, Real.sq_sqrt hc₃,
    mul_nonneg (Real.sqrt_nonneg c₁) ha, mul_nonneg (Real.sqrt_nonneg c₂) hb,
    mul_nonneg (Real.sqrt_nonneg c₃) hd]

private lemma two_mul_tau_le_sq {τ α a b x : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) (hx : x ≤ a * b) :
    2 * τ * x ≤ (2 * τ / α) * a ^ 2 + (τ * α * b ^ 2) / 2 := by
  have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * τ)
  have h2 : (2 * τ / α) * a ^ 2 + (τ * α * b ^ 2) / 2 - 2 * τ * (a * b) =
      (τ * α / 2) * (2 / α * a - b) ^ 2 := by field_simp [hα.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ τ * α / 2) (sq_nonneg (2 / α * a - b))]

private lemma two_mul_tau_le_sq_full {τ α a b x : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) (hx : x ≤ a * b) :
    2 * τ * x ≤ (τ / α) * a ^ 2 + τ * α * b ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * τ)
  have h2 : (τ / α) * a ^ 2 + τ * α * b ^ 2 - 2 * τ * (a * b) =
      (τ * α) * ((1 / α) * a - b) ^ 2 := by field_simp [hα.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ τ * α) (sq_nonneg ((1 / α) * a - b))]

private lemma sqrt_mul_le_sq_add_half (c : ℝ) {r y : ℝ} (hc : 0 ≤ c) :
    r * (Real.sqrt c * y) ≤ (c / 2) * r ^ 2 + (1 / 2) * y ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt c * r - y), Real.sq_sqrt hc]

private lemma sqrt_mul_le_half_sq_add (c : ℝ) {r y : ℝ} (hc : 0 ≤ c) :
    r * (Real.sqrt c * y) ≤ (c / 4) * r ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt c * r - 2 * y), Real.sq_sqrt hc]

private lemma filter_zero_le {K : ℕ} (hK : 0 < K) :
    Finset.univ.filter (fun j : Fin K ↦ (⟨0, hK⟩ : Fin K) ≤ j) = Finset.univ := by
  ext j; simp [Fin.le_def]

private lemma sum_filter_ge_backward_diff {K : ℕ} (f : Fin K → ℝ) :
    ∀ (d : ℕ) (k : Fin K), K - 1 - k.val = d →
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        (if hj : j.val + 1 < K then f j - f ⟨j.val + 1, hj⟩ else f j) = f k
  | 0, k, hd => by
    have hs : Finset.univ.filter (fun j : Fin K ↦ k ≤ j) = {k} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hs, Finset.sum_singleton]; simp [show ¬ k.val + 1 < K by omega]
  | d + 1, k, hd => by
    have hk : k.val + 1 < K := by omega
    let k' : Fin K := ⟨k.val + 1, hk⟩
    have hs : Finset.univ.filter (fun j : Fin K ↦ k ≤ j) =
        insert k (Finset.univ.filter (fun j : Fin K ↦ k' ≤ j)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.le_def, k']; omega
    have hnin : k ∉ Finset.univ.filter (fun j : Fin K ↦ k' ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, k']; omega
    rw [hs, Finset.sum_insert hnin, sum_filter_ge_backward_diff f d k' (by dsimp [k']; omega)]
    simp only [hk, ↓reduceDIte]; exact sub_add_cancel _ _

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
variable (T : TimeVaryingParabolicOcp Y H H_D m K)

local notation "CtrlSeq" => Fin K → EuclideanSpace ℝ (Fin m)

private lemma tau_sum_norm_sq_le_of_sum_a (v : Fin K → Y) {B : ℝ}
    (hB : T.base.τ * ∑ k : Fin K, T.base.a (v k) (v k) ≤ B) :
    T.base.τ * ∑ k : Fin K, ‖v k‖ ^ 2 ≤ B / T.base.αLB := by
  have ha : T.base.τ * (T.base.αLB * ∑ k : Fin K, ‖v k‖ ^ 2) ≤
      T.base.τ * ∑ k : Fin K, T.base.a (v k) (v k) := mul_le_mul_of_nonneg_left
    (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ T.base.ha_coercive (v k))
    T.base.hτ_pos.le
  rw [le_div_iff₀ T.base.hαLB_pos]; linarith

private lemma sqrt_tau_sum_norm_sq_le_of_sq (v : Fin K → Y) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : T.base.τ * ∑ k : Fin K, T.base.a (v k) (v k) ≤ B ^ 2) :
    Real.sqrt (T.base.τ * ∑ k : Fin K, ‖v k‖ ^ 2) ≤ B / Real.sqrt T.base.αLB := by
  have hrt := Real.sqrt_le_sqrt (T.tau_sum_norm_sq_le_of_sum_a v hB)
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hB_nn] at hrt

private lemma norm_embed_le_adjointEnergyNorm (hK : 0 < K) (v : Fin K → Y) :
    ‖T.base.embed (v ⟨0, hK⟩)‖ ≤ T.base.adjointEnergyNorm v ⟨0, hK⟩ := by
  rw [ParabolicOcp.adjointEnergyNorm_def, T.base.adjointEnergyNormSq_zero hK,
    ← Real.sqrt_sq (norm_nonneg (T.base.embed (v ⟨0, hK⟩))), ← T.base.mass_self]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg T.base.hτ_pos.le
    (Finset.sum_nonneg fun j _ ↦ T.base.isCoercive_a.apply_self_nonneg _)))

/-! ### 1. Adjoint Residual Norm and Auxiliary Adjoint Error Bounds -/

/-- Full-horizon dual norm of the time-varying adjoint residual `R_p` (eq. (86), line 1243). -/
def tvAdjointResidualNorm (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : ℝ :=
  Real.sqrt (T.base.τ * ∑ k : Fin K, ‖T.tvAdjointResidual y_d y_N p_N k‖ ^ 2)

theorem tvAdjointResidualNorm_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    T.tvAdjointResidualNorm y_d y_N p_N =
      Real.sqrt (T.base.τ * ∑ k : Fin K, ‖T.tvAdjointResidual y_d y_N p_N k‖ ^ 2) := by rfl

theorem tvAdjointResidualNorm_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    0 ≤ T.tvAdjointResidualNorm y_d y_N p_N := Real.sqrt_nonneg _

/-- Standard spatio-temporal adjoint residual bound `\hat{Δ}_N^{p,k}(μ)`
(`eq:st-energy-norm-bound`). -/
def tvDeltaAdjoint (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (k : Fin K) : ℝ :=
  Real.sqrt ((T.base.τ / T.base.αLB) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2)

theorem tvDeltaAdjoint_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) : T.tvDeltaAdjoint y_d y_N p_N k = Real.sqrt ((T.base.τ / T.base.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2) := by rfl

theorem tvDeltaAdjoint_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) : 0 ≤ T.tvDeltaAdjoint y_d y_N p_N k := Real.sqrt_nonneg _

theorem tvDeltaAdjoint_zero (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) : T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ = Real.sqrt ((T.base.τ / T.base.αLB) *
      ∑ j : Fin K, ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2) := by
  rw [tvDeltaAdjoint_def, filter_zero_le hK]

/-- Fixed-state adjoint energy error bound: for `p` solving `T.IsTvAdjointSolution hK y_d y_N p`,
`⫼(p - p_N)^k⫼_p ≤ \hat{Δ}_N^{p,k}(μ)`. -/
theorem tvAdjointEnergyNorm_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : T.IsTvAdjointSolution hK y_d y_N p) (k : Fin K) :
    T.base.adjointEnergyNorm (p - p_N) k ≤ T.tvDeltaAdjoint y_d y_N p_N k := by
  have hstep : ∀ j : Fin K,
      (if hj : j.val + 1 < K then T.base.mass (p j - p_N j) (p j - p_N j) -
        T.base.mass (p ⟨j.val + 1, hj⟩ - p_N ⟨j.val + 1, hj⟩)
          (p ⟨j.val + 1, hj⟩ - p_N ⟨j.val + 1, hj⟩)
      else T.base.mass (p j - p_N j) (p j - p_N j)) +
        T.base.τ * T.base.a (p j - p_N j) (p j - p_N j) ≤
        (T.base.τ / T.base.αLB) * ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 := fun j ↦ by
    have hres := two_mul_tau_le_sq_full T.base.hτ_pos.le T.base.hαLB_pos
      ((le_abs_self _).trans ((T.tvAdjointResidual y_d y_N p_N j).le_opNorm (p j - p_N j)))
    have ha : T.base.τ * T.base.αLB * ‖p j - p_N j‖ ^ 2 ≤
        T.base.τ * T.base.a (p j - p_N j) (p j - p_N j) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.base.ha_coercive _) T.base.hτ_pos.le
    by_cases hj : j.val + 1 < K
    · simp only [hj, ↓reduceDIte]
      have heq := T.tvAdjointResidual_error_eq (y_N := y_N) (p_N := p_N) hp hj (p j - p_N j)
      rw [sub_self, ParabolicOcp.obsInner_def, map_zero, inner_zero_left, mul_zero, add_zero,
        T.base.mass_sub_right] at heq
      linarith [T.base.two_mul_mass_le (p j - p_N j) (p ⟨j.val + 1, hj⟩ - p_N ⟨j.val + 1, hj⟩)]
    · have hj_eq : j = ParabolicOcp.lastStep hK := by ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hj_eq; simp only [ParabolicOcp.not_lastStep_add_lt hK, ↓reduceDIte]
      have heq := T.tvAdjointResidual_final_error_eq (y_N := y_N) (p_N := p_N) hp
        (p (ParabolicOcp.lastStep hK) - p_N (ParabolicOcp.lastStep hK))
      rw [sub_self, ParabolicOcp.obsInner_def, map_zero, inner_zero_left, mul_zero, add_zero] at heq
      linarith [T.base.mass_self_nonneg
        (p (ParabolicOcp.lastStep hK) - p_N (ParabolicOcp.lastStep hK))]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j)) ↦
    hstep j
  rw [Finset.sum_add_distrib, sum_filter_ge_backward_diff
    (fun j ↦ T.base.mass (p j - p_N j) (p j - p_N j)) (K - 1 - k.val) k rfl,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [ParabolicOcp.adjointEnergyNorm_def, tvDeltaAdjoint_def, ParabolicOcp.adjointEnergyNormSq_def]
  simp only [Pi.sub_apply] at *; exact Real.sqrt_le_sqrt hsum

/-- Step-weighted squared adjoint energy error bound (`lem:Hilfslem_OptAdjErr` retaining
`T.σ₁Step j` via `(T.σ₁Step j)² ≤ T.base.σ₁ * T.σ₁Step j`). -/
theorem tvAdjointEnergyNormSq_weighted_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : T.IsTvAdjointSolution hK y_d y p) (k : Fin K) :
    T.base.adjointEnergyNormSq (p - p_N) k ≤
      (2 * T.base.τ / T.base.αLB) * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
            T.σ₁Step j * T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
        T.base.σ₂ ^ 2 * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K)) := by
  have hτ := T.base.hτ_pos.le; have hα := T.base.hαLB_pos; have hCD := T.base.hC_D_nonneg
  set ey := fun i : Fin (K + 1) ↦ y i - y_N i; set ep := fun j : Fin K ↦ p j - p_N j
  have hstep : ∀ j : Fin K,
      (if hj : j.val + 1 < K then T.base.mass (ep j) (ep j) -
        T.base.mass (ep ⟨j.val + 1, hj⟩) (ep ⟨j.val + 1, hj⟩)
      else T.base.mass (ep j) (ep j)) + T.base.τ * T.base.a (ep j) (ep j) ≤
        (2 * T.base.τ / T.base.αLB) * ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
          (2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB) *
            (T.σ₁Step j * T.base.obsInner (ey j.succ) (ey j.succ)) +
          if j.val + 1 < K then 0 else T.base.σ₂ ^ 2 *
            T.base.obsInner (ey (Fin.last K)) (ey (Fin.last K)) := fun j ↦ by
    have hσj := T.hσ₁_step_nonneg j
    have hres := two_mul_tau_le_sq hτ hα
      ((le_abs_self _).trans ((T.tvAdjointResidual y_d y_N p_N j).le_opNorm (ep j)))
    have hobs1 : -2 * T.base.τ * T.σ₁Step j * T.base.obsInner (ey j.succ) (ep j) ≤
        (2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB) *
          (T.σ₁Step j * T.base.obsInner (ey j.succ) (ey j.succ)) +
          (T.base.τ * T.base.αLB * ‖ep j‖ ^ 2) / 2 := by
      have h1 := (neg_le_abs _).trans (T.base.abs_obsInner_le (ey j.succ) (ep j))
      rw [← Real.sqrt_sq (norm_nonneg _), ← ParabolicOcp.obsInner_self] at h1
      have h2 : -T.σ₁Step j * T.base.obsInner (ey j.succ) (ep j) ≤
          (T.base.cD * T.σ₁Step j *
            Real.sqrt (T.base.obsInner (ey j.succ) (ey j.succ))) * ‖ep j‖ :=
        (by ring : -T.σ₁Step j * T.base.obsInner _ _ =
          T.σ₁Step j * (-T.base.obsInner _ _)).trans_le ((mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left (T.base.hobs_le_C_D _) (Real.sqrt_nonneg _)))
            hσj).trans_eq (by ring))
      have hy := two_mul_tau_le_sq hτ hα h2
      rw [mul_pow, mul_pow, Real.sq_sqrt (T.base.obsInner_self_nonneg _)] at hy
      have hσ_sq : T.σ₁Step j ^ 2 ≤ T.base.σ₁ * T.σ₁Step j := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (T.hσ₁_step_le j) hσj
      have hdom : (2 * T.base.τ / T.base.αLB) *
            (T.base.cD ^ 2 * T.σ₁Step j ^ 2 * T.base.obsInner (ey j.succ) (ey j.succ)) ≤
          (2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB) *
            (T.σ₁Step j * T.base.obsInner (ey j.succ) (ey j.succ)) :=
        ((mul_le_mul_of_nonneg_left hσ_sq (mul_nonneg (by positivity :
          0 ≤ 2 * T.base.cD ^ 2 * T.base.τ / T.base.αLB)
          (T.base.obsInner_self_nonneg _))).trans_eq' (by ring)).trans_eq (by ring)
      exact (by ring : -2 * T.base.τ * T.σ₁Step j * T.base.obsInner _ _ =
        2 * T.base.τ * (-T.σ₁Step j * T.base.obsInner _ _)).trans_le (by linarith)
    have ha : T.base.τ * T.base.αLB * ‖ep j‖ ^ 2 ≤ T.base.τ * T.base.a (ep j) (ep j) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.base.ha_coercive _) hτ
    by_cases hj : j.val + 1 < K
    · simp only [hj, ↓reduceDIte, ↓reduceIte, add_zero]
      have heq := T.tvAdjointResidual_error_eq (y_N := y_N) (p_N := p_N) hp hj (ep j)
      rw [T.base.mass_sub_right] at heq
      linarith [T.base.two_mul_mass_le (ep j) (ep ⟨j.val + 1, hj⟩)]
    · have hj_eq : j = ParabolicOcp.lastStep hK := by ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hj_eq
      simp only [ParabolicOcp.not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte,
        ParabolicOcp.lastStep_succ]
      have heq := T.tvAdjointResidual_final_error_eq (y_N := y_N) (p_N := p_N) hp
        (ep (ParabolicOcp.lastStep hK))
      rw [add_mul] at heq
      have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (T.base.abs_obsInner_le
        (ey (Fin.last K)) (ep (ParabolicOcp.lastStep hK))))
        (mul_nonneg zero_le_two T.base.hσ₂_nonneg)
      have h2 := (by ring : -2 * T.base.σ₂ *
          T.base.obsInner (ey (Fin.last K)) (ep (ParabolicOcp.lastStep hK)) =
        2 * T.base.σ₂ * (-T.base.obsInner _ _)).trans_le ((h1.trans_eq (by ring)).trans
          (two_mul_le_add_sq (T.base.σ₂ * ‖T.base.obs (ey (Fin.last K))‖)
            ‖T.base.obs (ep (ParabolicOcp.lastStep hK))‖))
      rw [mul_pow, ← ParabolicOcp.obsInner_self, ← ParabolicOcp.obsInner_self] at h2
      rw [ParabolicOcp.lastStep_succ] at hobs1
      linarith [T.base.obsInner_self_le_mass (ep (ParabolicOcp.lastStep hK))]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j)) ↦
    hstep j
  rw [Finset.sum_add_distrib, sum_filter_ge_backward_diff
    (fun j ↦ T.base.mass (ep j) (ep j)) (K - 1 - k.val) k rfl, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_filter_ite_last hK k] at hsum
  rw [ParabolicOcp.adjointEnergyNormSq_def]; simp only [Pi.sub_apply] at *; exact hsum

/-- Coupled squared adjoint energy error bound (`lem:Hilfslem_OptAdjErr`). -/
theorem tvAdjointEnergyNormSq_opt_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : T.IsTvAdjointSolution hK y_d y p) (k : Fin K) :
    T.base.adjointEnergyNormSq (p - p_N) k ≤
      (2 * T.base.τ / T.base.αLB) * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
            T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
        T.base.σ₂ ^ 2 * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K)) := by
  have hw := T.tvAdjointEnergyNormSq_weighted_error_le hK (y_N := y_N) (p_N := p_N) hp k
  have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        T.σ₁Step j * T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
      T.base.σ₁ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (T.hσ₁_step_le j) (T.base.obsInner_self_nonneg _)
  have hτ := T.base.hτ_pos.le; have hα := T.base.hαLB_pos.le
  have hCD := T.base.hC_D_nonneg; have hσ₁ := T.base.hσ₁_nonneg
  have hmul := (mul_le_mul_of_nonneg_left hsum_le
    (by positivity : 0 ≤ 2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB)).trans_eq
    (by ring : _ = (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ))
  linarith

/-- Time-integrated `Y`-norm adjoint error bound (`eq:AdjOptErrBound_ProofDeltaALT`). -/
theorem tvSum_norm_sq_adjoint_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hp : T.IsTvAdjointSolution hK y_d y p) :
    T.base.τ * ∑ k : Fin K, ‖p k - p_N k‖ ^ 2 ≤
      (2 * T.base.τ / T.base.αLB ^ 2) * ∑ k : Fin K, ‖T.tvAdjointResidual y_d y_N p_N k‖ ^ 2 +
        (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB ^ 2) *
          ∑ k : Fin K, T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) +
        (T.base.σ₂ ^ 2 / T.base.αLB) * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K)) := by
  have he := T.tvAdjointEnergyNormSq_opt_error_le hK (y_N := y_N) (p_N := p_N) hp ⟨0, hK⟩
  rw [filter_zero_le hK, T.base.adjointEnergyNormSq_zero hK] at he
  exact (T.tau_sum_norm_sq_le_of_sum_a (p - p_N)
    ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans he)).trans_eq (by ring)

/-! ### 2. Optimal Control Error Bound (`prop:ExpOptControlErrBound`) -/

/-- Linear coefficient `c₁(μ)` in `prop:ExpOptControlErrBound` (eq. (84), line 1231). -/
def tvControlErrC1 (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : ℝ :=
  (1 / (Real.sqrt 2 * T.base.αLB * T.base.lam)) * Real.sqrt T.base.controlDualNormSq *
    T.tvAdjointResidualNorm y_d y_N p_N

theorem tvControlErrC1_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    T.tvControlErrC1 y_d y_N p_N = (1 / (Real.sqrt 2 * T.base.αLB * T.base.lam)) *
      Real.sqrt T.base.controlDualNormSq * T.tvAdjointResidualNorm y_d y_N p_N := by rfl

theorem tvControlErrC1_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    0 ≤ T.tvControlErrC1 y_d y_N p_N := by
  rw [tvControlErrC1_def]
  exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    T.base.hαLB_pos.le) T.base.hlam_pos.le)) (Real.sqrt_nonneg _))
    (T.tvAdjointResidualNorm_nonneg _ _ _)

/-- Constant coefficient `c₂(μ)` in `prop:ExpOptControlErrBound` (eq. (85), lines 1232–1238). -/
def tvControlErrC2 (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : ℝ :=
  (1 / T.base.lam) *
    ((2 * Real.sqrt 2 / T.base.αLB * T.base.stateResidualNorm y_N u_N +
        (1 + Real.sqrt 2) / Real.sqrt T.base.αLB * T.base.initErrorNorm y₀ y_N) *
        T.tvAdjointResidualNorm y_d y_N p_N +
      (T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB + T.base.σ₂ / 2) *
        T.base.initErrorNorm y₀ y_N ^ 2 +
      (T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2 + T.base.σ₂ / (2 * T.base.αLB)) *
        T.base.stateResidualNorm y_N u_N ^ 2)

theorem tvControlErrC2_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : T.tvControlErrC2 y₀ y_d y_N p_N u_N = (1 / T.base.lam) *
      ((2 * Real.sqrt 2 / T.base.αLB * T.base.stateResidualNorm y_N u_N +
          (1 + Real.sqrt 2) / Real.sqrt T.base.αLB * T.base.initErrorNorm y₀ y_N) *
          T.tvAdjointResidualNorm y_d y_N p_N +
        (T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB + T.base.σ₂ / 2) *
          T.base.initErrorNorm y₀ y_N ^ 2 +
        (T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2 + T.base.σ₂ / (2 * T.base.αLB)) *
          T.base.stateResidualNorm y_N u_N ^ 2) := by rfl

theorem tvControlErrC2_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : 0 ≤ T.tvControlErrC2 y₀ y_d y_N p_N u_N := by
  have h1 := T.base.hlam_pos.le; have h2 := T.base.hαLB_pos.le; have h3 := T.base.hC_D_nonneg
  have h4 := T.base.hσ₁_nonneg; have h5 := T.base.hσ₂_nonneg
  have h6 := T.base.stateResidualNorm_nonneg y_N u_N
  have h7 := T.tvAdjointResidualNorm_nonneg y_d y_N p_N
  have h8 := T.base.initErrorNorm_nonneg y₀ y_N; rw [tvControlErrC2_def]; positivity

/-- Optimal control error bound `\hat{Δ}_N^{u,*}(μ) = c₁ + √(c₁² + c₂)` (eq. (83), line 1229).
-/
def tvDeltaControl (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : ℝ := T.tvControlErrC1 y_d y_N p_N +
  Real.sqrt (T.tvControlErrC1 y_d y_N p_N ^ 2 + T.tvControlErrC2 y₀ y_d y_N p_N u_N)

theorem tvDeltaControl_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : T.tvDeltaControl y₀ y_d y_N p_N u_N = T.tvControlErrC1 y_d y_N p_N +
      Real.sqrt (T.tvControlErrC1 y_d y_N p_N ^ 2 + T.tvControlErrC2 y₀ y_d y_N p_N u_N) := by rfl

theorem tvDeltaControl_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : 0 ≤ T.tvDeltaControl y₀ y_d y_N p_N u_N :=
  add_nonneg (T.tvControlErrC1_nonneg y_d y_N p_N) (Real.sqrt_nonneg _)

/-- Sharpened constant coefficient `c₂` when `R_0 = 0`, multiplying `R_y²` by `1 / 2`. -/
def tvControlErrC2ZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : ℝ := (1 / T.base.lam) *
  ((2 * Real.sqrt 2 / T.base.αLB * T.base.stateResidualNorm y_N u_N) *
      T.tvAdjointResidualNorm y_d y_N p_N +
    (1 / 2) * (T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2 + T.base.σ₂ / (2 * T.base.αLB)) *
      T.base.stateResidualNorm y_N u_N ^ 2)

theorem tvControlErrC2ZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : T.tvControlErrC2ZeroInit y_d y_N p_N u_N = (1 / T.base.lam) *
      ((2 * Real.sqrt 2 / T.base.αLB * T.base.stateResidualNorm y_N u_N) *
          T.tvAdjointResidualNorm y_d y_N p_N +
        (1 / 2) * (T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2 + T.base.σ₂ / (2 * T.base.αLB)) *
          T.base.stateResidualNorm y_N u_N ^ 2) := by rfl

theorem tvControlErrC2ZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : 0 ≤ T.tvControlErrC2ZeroInit y_d y_N p_N u_N := by
  have h1 := T.base.hlam_pos.le; have h2 := T.base.hαLB_pos.le; have h3 := T.base.hC_D_nonneg
  have h4 := T.base.hσ₁_nonneg; have h5 := T.base.hσ₂_nonneg
  have h6 := T.base.stateResidualNorm_nonneg y_N u_N
  have h7 := T.tvAdjointResidualNorm_nonneg y_d y_N p_N; rw [tvControlErrC2ZeroInit_def]; positivity

/-- Sharpened time-varying optimal control error bound when `R_0 = 0`. -/
def tvDeltaControlZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : ℝ := T.tvControlErrC1 y_d y_N p_N +
  Real.sqrt (T.tvControlErrC1 y_d y_N p_N ^ 2 + T.tvControlErrC2ZeroInit y_d y_N p_N u_N)

theorem tvDeltaControlZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : T.tvDeltaControlZeroInit y_d y_N p_N u_N = T.tvControlErrC1 y_d y_N p_N +
      Real.sqrt (T.tvControlErrC1 y_d y_N p_N ^ 2 +
        T.tvControlErrC2ZeroInit y_d y_N p_N u_N) := by rfl

theorem tvDeltaControlZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) : 0 ≤ T.tvDeltaControlZeroInit y_d y_N p_N u_N :=
  add_nonneg (T.tvControlErrC1_nonneg y_d y_N p_N) (Real.sqrt_nonneg _)

private lemma tvControlError_energy_master_ineq (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u : CtrlSeq}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) :
    T.base.lam * controlNormSq T.base.τ (u - u_N) + T.base.τ * ∑ k : Fin K,
        T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) +
      T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
        (y (Fin.last K) - y_N (Fin.last K)) ≤
      T.tvAdjointResidualNorm y_d y_N p_N *
          ((Real.sqrt 2 / T.base.αLB) * T.base.stateResidualNorm y_N u_N +
            (Real.sqrt 2 / T.base.αLB) * Real.sqrt T.base.controlDualNormSq *
              controlNorm T.base.τ (u - u_N) +
            T.base.initErrorNorm y₀ y_N / Real.sqrt T.base.αLB) +
        T.base.stateResidualNorm y_N u_N *
          ((Real.sqrt 2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N +
            Real.sqrt (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2) *
              Real.sqrt (T.base.τ * ∑ k : Fin K,
                T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ)) +
            Real.sqrt (T.base.σ₂ / T.base.αLB) * Real.sqrt (T.base.σ₂ * T.base.obsInner
              (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)))) +
        T.base.initErrorNorm y₀ y_N *
          (Real.sqrt (2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N +
            Real.sqrt (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB) *
              Real.sqrt (T.base.τ * ∑ k : Fin K,
                T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ)) +
            Real.sqrt T.base.σ₂ * Real.sqrt (T.base.σ₂ * T.base.obsInner
              (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)))) := by
  obtain ⟨hy, hp, hu⟩ := (T.isTvOptimalityTriple_iff hK U_ad y₀ y_d u_d y p u).mp ht
  have hτ := T.base.hτ_pos.le; have hα := T.base.hαLB_pos
  have hσ₁ := T.base.hσ₁_nonneg; have hσ₂ := T.base.hσ₂_nonneg
  have hCD := T.base.hC_D_nonneg; have hdn := T.base.controlDualNormSq_nonneg
  have hvi := T.tvControl_variational_error_nonpos hu hu_N
  rw [controlInner_sub_left, T.base.controlInner_controlAdjoint] at hvi
  have hlam_lb : T.base.lam * controlNormSq T.base.τ (u - u_N) ≤
      controlInner T.base.τ (T.tvLamSmul (u - u_N)) (u - u_N) := by
    rw [controlInner_def, controlNormSq_def, ← mul_assoc, mul_comm T.base.lam T.base.τ,
      mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hτ
    simp only [tvLamSmul_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (T.hlam_step_ge k) (sq_nonneg _)
  simp only [Pi.sub_apply] at hvi
  set ey := fun i : Fin (K + 1) ↦ y i - y_N i; set ep := fun j : Fin K ↦ p j - p_N j
  have hterm : ∀ k : Fin K,
      ((if hk : k.val + 1 < K then T.base.mass (ey k.succ) (ep k - ep ⟨k.val + 1, hk⟩)
      else T.base.mass (ey k.succ) (ep k)) - T.base.mass (ey k.succ - ey k.castSucc) (ep k)) +
        T.base.τ * T.base.controlForm (u k - u_N k) (ep k) +
        T.base.τ * (T.σ₁Step k * T.base.obsInner (ey k.succ) (ey k.succ)) +
        (if k.val + 1 < K then 0 else T.base.σ₂ * T.base.obsInner
          (ey (Fin.last K)) (ey (Fin.last K))) =
        T.base.τ * T.tvAdjointResidual y_d y_N p_N k (ey k.succ) -
          T.base.τ * T.base.stateResidual y_N u_N k (ep k) := fun k ↦ by
    have hs := T.base.stateResidual_error_eq (y_N := y_N) (u_N := u_N) hy k (ep k)
    by_cases hk : k.val + 1 < K
    · have ha := T.tvAdjointResidual_error_eq (y_N := y_N) (p_N := p_N) hp hk (ey k.succ)
      simp only [hk, ↓reduceDIte, ↓reduceIte, add_zero]; linarith
    · have hk_eq : k = ParabolicOcp.lastStep hK := by ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hk_eq; have ha := T.tvAdjointResidual_final_error_eq (y_N := y_N) (p_N := p_N) hp
        (ey (Fin.last K))
      rw [ParabolicOcp.lastStep_succ hK] at hs
      simp only [ParabolicOcp.not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte,
        ParabolicOcp.lastStep_succ]; linarith
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have htel : ∑ k : Fin K, ((if hk : k.val + 1 < K then T.base.mass (ey k.succ)
      (ep k - ep ⟨k.val + 1, hk⟩) else T.base.mass (ey k.succ) (ep k)) -
      T.base.mass (ey k.succ - ey k.castSucc) (ep k)) = T.base.mass (ey 0) (ep ⟨0, hK⟩) := by
    have hsbp := T.base.sum_mass_diff_eq hK (y - y_N) (p - p_N)
    simp only [Pi.sub_apply] at hsbp; rw [Finset.sum_sub_distrib]; linarith
  have hlast := sum_filter_ite_last hK ⟨0, hK⟩
    (T.base.σ₂ * T.base.obsInner (ey (Fin.last K)) (ey (Fin.last K)))
  rw [filter_zero_le hK] at hlast
  have hey0 : ey 0 = y₀ - y_N 0 := by simp [ey, hy.1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htel,
    ← Finset.mul_sum, ← Finset.mul_sum, hlast, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hey0] at hsum
  set obsW := ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (ey k.succ) (ey k.succ)
  set obsE := T.base.obsInner (ey (Fin.last K)) (ey (Fin.last K))
  have hR_y := T.base.stateResidualNorm_nonneg y_N u_N
  have hR_p := T.tvAdjointResidualNorm_nonneg y_d y_N p_N
  have hR_0 := T.base.initErrorNorm_nonneg y₀ y_N
  have hE_u := controlNorm_nonneg T.base.τ (u - u_N)
  have hcs1 : T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (ey k.succ) ≤
      T.tvAdjointResidualNorm y_d y_N p_N *
        Real.sqrt (T.base.τ * ∑ k : Fin K, ‖ey k.succ‖ ^ 2) := (le_abs_self _).trans
    (abs_tau_sum_strongDual_le hτ (T.tvAdjointResidual y_d y_N p_N) fun k ↦ ey k.succ)
  have hcs2 : -T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (ep k) ≤
      T.base.stateResidualNorm y_N u_N * Real.sqrt (T.base.τ * ∑ k : Fin K, ‖(p - p_N) k‖ ^ 2) := by
    rw [ParabolicOcp.stateResidualNorm_def, neg_mul]
    exact (neg_le_abs _).trans
      (abs_tau_sum_strongDual_le hτ (T.base.stateResidual y_N u_N) (p - p_N))
  have hcs3 : -T.base.mass (y₀ - y_N 0) (ep ⟨0, hK⟩) ≤
      T.base.initErrorNorm y₀ y_N * T.base.adjointEnergyNorm (p - p_N) ⟨0, hK⟩ := by
    rw [ParabolicOcp.initErrorNorm_def]; exact ((neg_le_abs _).trans (T.base.abs_mass_le _ _)).trans
      (mul_le_mul_of_nonneg_left (T.norm_embed_le_adjointEnergyNorm hK (p - p_N)) (norm_nonneg _))
  have hobsW_nn : 0 ≤ obsW :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hσ₁_step_nonneg k) (T.base.obsInner_self_nonneg _)
  have hobs_last_nn : 0 ≤ obsE := T.base.obsInner_self_nonneg _
  have hry_nn : 0 ≤ T.base.τ * ∑ k : Fin K, ‖T.base.stateResidual y_N u_N k‖ ^ 2 :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrp_nn : 0 ≤ T.base.τ * ∑ k : Fin K, ‖T.tvAdjointResidual y_d y_N p_N k‖ ^ 2 :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hys_nn : 0 ≤ T.base.τ * obsW := mul_nonneg hτ hobsW_nn
  have hye_nn : 0 ≤ T.base.σ₂ * obsE := mul_nonneg hσ₂ hobs_last_nn
  have hI : Real.sqrt (T.base.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2) ≤
      (Real.sqrt 2 / T.base.αLB) * T.base.stateResidualNorm y_N u_N +
        (Real.sqrt 2 / T.base.αLB) * Real.sqrt T.base.controlDualNormSq *
          controlNorm T.base.τ (u - u_N) +
        T.base.initErrorNorm y₀ y_N / Real.sqrt T.base.αLB := by
    have hs_eq :
        (2 * T.base.τ / T.base.αLB ^ 2) * ∑ k : Fin K, ‖T.base.stateResidual y_N u_N k‖ ^ 2 +
          (2 / T.base.αLB ^ 2) * T.base.controlDualNormSq * controlNormSq T.base.τ (u - u_N) +
          T.base.mass (y₀ - y_N 0) (y₀ - y_N 0) / T.base.αLB =
        (2 / T.base.αLB ^ 2) * T.base.stateResidualNorm y_N u_N ^ 2 +
          ((2 / T.base.αLB ^ 2) * T.base.controlDualNormSq) * controlNorm T.base.τ (u - u_N) ^ 2 +
          (1 / T.base.αLB) * T.base.initErrorNorm y₀ y_N ^ 2 := by
      rw [ParabolicOcp.stateResidualNorm_def, Real.sq_sqrt hry_nn, controlNorm_sq hτ,
        T.base.mass_self, ParabolicOcp.initErrorNorm_def]; ring
    exact (sqrt_le_three_scaled (by positivity) (by positivity) (by positivity) hR_y hE_u hR_0
      ((T.base.sum_norm_sq_state_error_le (y_N := y_N) (u_N := u_N) hy).trans_eq hs_eq)).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two,
        Real.sqrt_sq hα.le, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div])
  have hw0 := T.tvAdjointEnergyNormSq_weighted_error_le hK (y_N := y_N) (p_N := p_N) hp ⟨0, hK⟩
  rw [filter_zero_le hK, T.base.adjointEnergyNormSq_zero hK] at hw0
  have hw0_sq :
      (2 * T.base.τ / T.base.αLB) * ∑ j : Fin K, ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB) * obsW +
        T.base.σ₂ ^ 2 * obsE =
      (2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N ^ 2 +
        (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB) * Real.sqrt (T.base.τ * obsW) ^ 2 +
        T.base.σ₂ * Real.sqrt (T.base.σ₂ * obsE) ^ 2 := by
    rw [tvAdjointResidualNorm_def, Real.sq_sqrt hrp_nn, Real.sq_sqrt hys_nn,
      Real.sq_sqrt hye_nn]; ring
  have hII : Real.sqrt (T.base.τ * ∑ k : Fin K, ‖(p - p_N) k‖ ^ 2) ≤
      (Real.sqrt 2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N +
        Real.sqrt (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2) * Real.sqrt (T.base.τ * obsW) +
        Real.sqrt (T.base.σ₂ / T.base.αLB) * Real.sqrt (T.base.σ₂ * obsE) := by
    have hp_eq : ((2 * T.base.τ / T.base.αLB) *
          ∑ j : Fin K, ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
          (2 * T.base.cD ^ 2 * T.base.σ₁ * T.base.τ / T.base.αLB) * obsW +
          T.base.σ₂ ^ 2 * obsE) / T.base.αLB =
        (2 / T.base.αLB ^ 2) * T.tvAdjointResidualNorm y_d y_N p_N ^ 2 +
          (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2) * Real.sqrt (T.base.τ * obsW) ^ 2 +
          (T.base.σ₂ / T.base.αLB) * Real.sqrt (T.base.σ₂ * obsE) ^ 2 := by rw [hw0_sq]; ring
    exact (sqrt_le_three_scaled (by positivity) (by positivity) (by positivity) hR_p
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ((T.tau_sum_norm_sq_le_of_sum_a (p - p_N)
      ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans (by simpa only [sq] using hw0))
      ).trans_eq hp_eq)).trans_eq (by rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hα.le])
  have hIII : T.base.adjointEnergyNorm (p - p_N) ⟨0, hK⟩ ≤
      Real.sqrt (2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N +
        Real.sqrt (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB) * Real.sqrt (T.base.τ * obsW) +
        Real.sqrt T.base.σ₂ * Real.sqrt (T.base.σ₂ * obsE) := by
    rw [ParabolicOcp.adjointEnergyNorm_def, T.base.adjointEnergyNormSq_zero hK]
    exact sqrt_le_three_scaled (by positivity) (by positivity) hσ₂ hR_p (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (hw0.trans_eq hw0_sq)
  linarith [mul_le_mul_of_nonneg_left hI hR_p, mul_le_mul_of_nonneg_left hII hR_y,
    mul_le_mul_of_nonneg_left hIII hR_0]

private lemma div_lam_quad_solve (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    {x c₂ : ℝ} (h : T.base.lam * x ^ 2 ≤ (Real.sqrt 2 / T.base.αLB) *
      Real.sqrt T.base.controlDualNormSq * T.tvAdjointResidualNorm y_d y_N p_N * x +
      T.base.lam * c₂) :
    x ≤ T.tvControlErrC1 y_d y_N p_N + Real.sqrt (T.tvControlErrC1 y_d y_N p_N ^ 2 + c₂) := by
  have hlam := T.base.hlam_pos
  have hc1 : (Real.sqrt 2 / T.base.αLB) * Real.sqrt T.base.controlDualNormSq *
        T.tvAdjointResidualNorm y_d y_N p_N * x * T.base.lam⁻¹ =
      2 * T.tvControlErrC1 y_d y_N p_N * x := by
    rw [tvControlErrC1_def]
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, T.base.hαLB_pos.ne', hlam.ne']
    rw [Real.sq_sqrt zero_le_two]; ring
  have hdiv := mul_le_mul_of_nonneg_right h (inv_pos.mpr hlam).le
  have h1 : T.base.lam * x ^ 2 * T.base.lam⁻¹ = x ^ 2 := by field_simp [hlam.ne']
  have h2 : T.base.lam * c₂ * T.base.lam⁻¹ = c₂ := by field_simp [hlam.ne']
  linarith [Real.le_sqrt_of_sq_le (show (x - T.tvControlErrC1 y_d y_N p_N) ^ 2 ≤
    T.tvControlErrC1 y_d y_N p_N ^ 2 + c₂ by linarith)]

private lemma tvControlError_quad_step (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u : CtrlSeq}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) {c₂ ys ye : ℝ}
    (hobs :
      T.base.stateResidualNorm y_N u_N *
          ((Real.sqrt 2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N +
            Real.sqrt (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2) * ys +
            Real.sqrt (T.base.σ₂ / T.base.αLB) * ye) +
        T.base.initErrorNorm y₀ y_N *
          (Real.sqrt (2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N +
            Real.sqrt (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB) * ys +
            Real.sqrt T.base.σ₂ * ye) +
        (Real.sqrt 2 / T.base.αLB) * T.base.stateResidualNorm y_N u_N *
          T.tvAdjointResidualNorm y_d y_N p_N +
        T.tvAdjointResidualNorm y_d y_N p_N * (T.base.initErrorNorm y₀ y_N / Real.sqrt T.base.αLB) ≤
      T.base.lam * c₂ + ys ^ 2 + ye ^ 2)
    (hys : ys = Real.sqrt (T.base.τ * ∑ k : Fin K,
      T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ)))
    (hye : ye = Real.sqrt (T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
      (y (Fin.last K) - y_N (Fin.last K)))) :
    controlNorm T.base.τ (u - u_N) ≤
      T.tvControlErrC1 y_d y_N p_N + Real.sqrt (T.tvControlErrC1 y_d y_N p_N ^ 2 + c₂) := by
  have hτ := T.base.hτ_pos.le; have hσ₂ := T.base.hσ₂_nonneg
  have hobsW_nn : 0 ≤ ∑ k : Fin K,
      T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hσ₁_step_nonneg k) (T.base.obsInner_self_nonneg _)
  have hobs_last_nn := T.base.obsInner_self_nonneg (y (Fin.last K) - y_N (Fin.last K))
  have hm := T.tvControlError_energy_master_ineq hK y_N p_N u_N ht hu_N
  rw [← controlNorm_sq hτ (u - u_N)] at hm
  have hys2 : ys ^ 2 = T.base.τ * ∑ k : Fin K,
      T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) := by
    rw [hys, Real.sq_sqrt (mul_nonneg hτ hobsW_nn)]
  have hye2 : ye ^ 2 = T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
      (y (Fin.last K) - y_N (Fin.last K)) := by
    rw [hye, Real.sq_sqrt (mul_nonneg hσ₂ hobs_last_nn)]
  rw [← hys, ← hye, ← hys2, ← hye2] at hm
  have hrhs : T.base.lam * controlNorm T.base.τ (u - u_N) ^ 2 ≤
      (Real.sqrt 2 / T.base.αLB) * Real.sqrt T.base.controlDualNormSq *
        T.tvAdjointResidualNorm y_d y_N p_N * controlNorm T.base.τ (u - u_N) +
      T.base.lam * c₂ := by linarith
  exact T.div_lam_quad_solve y_d y_N p_N hrhs

/-- **Optimal control error bound** for `(\hat{P})` (`prop:ExpOptControlErrBound`). -/
theorem tvControlError_le_deltaControl (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) :
    controlNorm T.base.τ (u - u_N) ≤ T.tvDeltaControl y₀ y_d y_N p_N u_N := by
  have hα := T.base.hαLB_pos; have hlam := T.base.hlam_pos
  have hCD := T.base.hC_D_nonneg; have hσ₁ := T.base.hσ₁_nonneg; have hσ₂ := T.base.hσ₂_nonneg
  set ys := Real.sqrt (T.base.τ * ∑ k : Fin K,
    T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ))
  set ye := Real.sqrt (T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
    (y (Fin.last K) - y_N (Fin.last K)))
  have hy1 := sqrt_mul_le_sq_add_half (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2)
    (r := T.base.stateResidualNorm y_N u_N) (y := ys) (by positivity)
  have hy2 := sqrt_mul_le_sq_add_half (T.base.σ₂ / T.base.αLB)
    (r := T.base.stateResidualNorm y_N u_N) (y := ye) (by positivity)
  have hy3 := sqrt_mul_le_sq_add_half (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB)
    (r := T.base.initErrorNorm y₀ y_N) (y := ys) (by positivity)
  have hy4 := sqrt_mul_le_sq_add_half T.base.σ₂ (r := T.base.initErrorNorm y₀ y_N) (y := ye) hσ₂
  have hsplit : T.base.lam * T.tvControlErrC2 y₀ y_d y_N p_N u_N + ys ^ 2 + ye ^ 2 =
      T.tvAdjointResidualNorm y_d y_N p_N *
          (Real.sqrt 2 / T.base.αLB * T.base.stateResidualNorm y_N u_N) +
        T.tvAdjointResidualNorm y_d y_N p_N * (T.base.initErrorNorm y₀ y_N / Real.sqrt T.base.αLB) +
      (T.base.stateResidualNorm y_N u_N *
          (Real.sqrt 2 / T.base.αLB * T.tvAdjointResidualNorm y_d y_N p_N) +
        ((2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2 / 2 *
            T.base.stateResidualNorm y_N u_N ^ 2 + 1 / 2 * ys ^ 2) +
          (T.base.σ₂ / T.base.αLB / 2 * T.base.stateResidualNorm y_N u_N ^ 2 + 1 / 2 * ye ^ 2))) +
      (T.base.initErrorNorm y₀ y_N *
          (Real.sqrt (2 / T.base.αLB) * T.tvAdjointResidualNorm y_d y_N p_N) +
        ((2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB / 2 * T.base.initErrorNorm y₀ y_N ^ 2 +
            1 / 2 * ys ^ 2) +
          (T.base.σ₂ / 2 * T.base.initErrorNorm y₀ y_N ^ 2 + 1 / 2 * ye ^ 2))) := by
    rw [tvControlErrC2_def, Real.sqrt_div zero_le_two]; field_simp [hlam.ne']; ring
  rw [tvDeltaControl_def]
  refine T.tvControlError_quad_step hK y_N p_N u_N ht hu_N ?_ rfl rfl
  nlinarith [hy1, hy2, hy3, hy4, hsplit]

/-- Sharpened time-varying optimal control error bound when `T.base.embed (y₀ - y_N 0) = 0`. -/
theorem tvControlError_le_deltaControlZeroInit (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) (hinit : T.base.embed (y₀ - y_N 0) = 0) :
    controlNorm T.base.τ (u - u_N) ≤ T.tvDeltaControlZeroInit y_d y_N p_N u_N := by
  have hα := T.base.hαLB_pos; have hlam := T.base.hlam_pos
  have hCD := T.base.hC_D_nonneg; have hσ₁ := T.base.hσ₁_nonneg; have hσ₂ := T.base.hσ₂_nonneg
  have hR0 : T.base.initErrorNorm y₀ y_N = 0 := by
    rw [ParabolicOcp.initErrorNorm_def, hinit, norm_zero]
  set ys := Real.sqrt (T.base.τ * ∑ k : Fin K,
    T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ))
  set ye := Real.sqrt (T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
    (y (Fin.last K) - y_N (Fin.last K)))
  have hy1 := sqrt_mul_le_half_sq_add (2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2)
    (r := T.base.stateResidualNorm y_N u_N) (y := ys) (by positivity)
  have hy2 := sqrt_mul_le_half_sq_add (T.base.σ₂ / T.base.αLB)
    (r := T.base.stateResidualNorm y_N u_N) (y := ye) (by positivity)
  have hsplit : T.base.lam * T.tvControlErrC2ZeroInit y_d y_N p_N u_N + ys ^ 2 + ye ^ 2 =
      T.tvAdjointResidualNorm y_d y_N p_N *
          (Real.sqrt 2 / T.base.αLB * T.base.stateResidualNorm y_N u_N) +
      (T.base.stateResidualNorm y_N u_N *
          (Real.sqrt 2 / T.base.αLB * T.tvAdjointResidualNorm y_d y_N p_N) +
        ((2 * T.base.cD ^ 2 * T.base.σ₁ / T.base.αLB ^ 2 / 4) *
          T.base.stateResidualNorm y_N u_N ^ 2 + ys ^ 2) +
        ((T.base.σ₂ / T.base.αLB / 4) * T.base.stateResidualNorm y_N u_N ^ 2 + ye ^ 2)) := by
    rw [tvControlErrC2ZeroInit_def]; field_simp [hlam.ne']; ring
  rw [tvDeltaControlZeroInit_def]
  refine T.tvControlError_quad_step hK y_N p_N u_N ht hu_N ?_ rfl rfl
  rw [hR0, zero_mul, add_zero, zero_div, mul_zero, add_zero]; nlinarith [hy1, hy2, hsplit]

/-- Zero-initial-error optimal control bound for `(\hat{P})` when `y₀ ∈ Y_N`. -/
theorem tvControlError_le_deltaControlZeroInit_of_mem {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hy₀ : y₀ ∈ Y_N)
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    controlNorm T.base.τ (u - u_N) ≤ T.tvDeltaControlZeroInit y_d y_N p_N u_N := by
  obtain ⟨hy_N, -, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK U_ad y₀ y_d u_d y_N p_N u_N).mp ht_N
  exact T.tvControlError_le_deltaControlZeroInit hK ht hu_N (norm_eq_zero.mp
    ((T.base.initErrorNorm_def y₀ y_N).symm.trans (T.base.initErrorNorm_eq_zero_of_mem hy₀ hy_N)))

/-! ### 3. Optimal State and Repaired Optimal Adjoint Error Bounds -/

/-- Optimal state energy error bound `\hat{Δ}_N^{y,*,k}(μ)` (`lem:OptStateErrBound0`). -/
def tvDeltaOptState (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : ℝ :=
  Real.sqrt ((2 * T.base.τ / T.base.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖T.base.stateResidual y_N u_N j‖ ^ 2 +
    (2 / T.base.αLB) * T.base.controlDualNormSq * T.tvDeltaControl y₀ y_d y_N p_N u_N ^ 2 +
    T.base.initErrorNorm y₀ y_N ^ 2)

theorem tvDeltaOptState_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : T.tvDeltaOptState y₀ y_d y_N p_N u_N k = Real.sqrt
      ((2 * T.base.τ / T.base.αLB) * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k),
          ‖T.base.stateResidual y_N u_N j‖ ^ 2 +
        (2 / T.base.αLB) * T.base.controlDualNormSq * T.tvDeltaControl y₀ y_d y_N p_N u_N ^ 2 +
        T.base.initErrorNorm y₀ y_N ^ 2) := by rfl

theorem tvDeltaOptState_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : 0 ≤ T.tvDeltaOptState y₀ y_d y_N p_N u_N k := Real.sqrt_nonneg _

/-- **Optimal state energy error bound** for `(\hat{P})` (`lem:OptStateErrBound0`). -/
theorem tvStateEnergyNorm_error_le_deltaOptState (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) (k : Fin K) :
    T.base.stateEnergyNorm (y - y_N) k ≤ T.tvDeltaOptState y₀ y_d y_N p_N u_N k := by
  obtain ⟨hy, -, -⟩ := (T.isTvOptimalityTriple_iff hK U_ad y₀ y_d u_d y p u).mp ht
  have he := T.base.stateEnergyNormSq_error_le (y_N := y_N) (u_N := u_N) hy k
  have hctrl_sq : controlNormSq T.base.τ (u - u_N) ≤ T.tvDeltaControl y₀ y_d y_N p_N u_N ^ 2 := by
    rw [← controlNorm_sq T.base.hτ_pos.le (u - u_N)]
    exact pow_le_pow_left₀ (controlNorm_nonneg _ _) (T.tvControlError_le_deltaControl hK ht hu_N) 2
  have hmul := mul_le_mul_of_nonneg_left hctrl_sq
    (mul_nonneg (div_nonneg zero_le_two T.base.hαLB_pos.le) T.base.controlDualNormSq_nonneg)
  have hm : T.base.mass (y₀ - y_N 0) (y₀ - y_N 0) = T.base.initErrorNorm y₀ y_N ^ 2 := by
    rw [T.base.mass_self, ParabolicOcp.initErrorNorm_def]
  rw [ParabolicOcp.stateEnergyNorm_def, tvDeltaOptState_def]; exact Real.sqrt_le_sqrt (by linarith)

/-- Time-integrated `Y`-norm optimal state error bound for `(\hat{P})`. -/
theorem tvSqrt_sum_norm_sq_state_error_le_deltaOptState (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) :
    Real.sqrt (T.base.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2) ≤
      T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) / Real.sqrt T.base.αLB := by
  have hsq : T.base.stateEnergyNormSq (y - y_N) (ParabolicOcp.lastStep hK) ≤
      T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2 := by
    rw [← T.base.stateEnergyNorm_sq]; exact pow_le_pow_left₀ (T.base.stateEnergyNorm_nonneg _ _)
      (T.tvStateEnergyNorm_error_le_deltaOptState hK ht hu_N (ParabolicOcp.lastStep hK)) 2
  rw [T.base.stateEnergyNormSq_last hK] at hsq
  exact T.sqrt_tau_sum_norm_sq_le_of_sq (fun k : Fin K ↦ y k.succ - y_N k.succ)
    (T.tvDeltaOptState_nonneg _ _ _ _ _ _)
    ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans hsq)

/-- Repaired optimal adjoint error bound `\hat{Δ}_N^{p,*,k}(μ)` (`lem:OptAdjointErrBound`, with
terminal weight `+ T.base.σ₂ ^ 2`). -/
def tvDeltaOptAdjoint (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : ℝ :=
  let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  Real.sqrt ((2 * T.base.τ / T.base.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
    (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2 + T.base.σ₂ ^ 2) *
      T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2)

theorem tvDeltaOptAdjoint_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N k =
      let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      Real.sqrt ((2 * T.base.τ / T.base.αLB) * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2 + T.base.σ₂ ^ 2) *
          T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2) := by rfl

theorem tvDeltaOptAdjoint_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) (u_N : CtrlSeq) (k : Fin K) :
    0 ≤ T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N k := Real.sqrt_nonneg _

private lemma tvAdjointEnergyNorm_error_le_of_stateBound (hK : 0 < K)
    {y_d : Fin K → Y} {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : T.IsTvAdjointSolution hK y_d y p) {B : ℝ} (hB_nn : 0 ≤ B)
    (hstate : T.base.stateEnergyNorm (y - y_N) (ParabolicOcp.lastStep hK) ≤ B) (k : Fin K) :
    T.base.adjointEnergyNorm (p - p_N) k ≤ Real.sqrt ((2 * T.base.τ / T.base.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
      (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2 + T.base.σ₂ ^ 2) * B ^ 2) := by
  have hα := T.base.hαLB_pos; have hCD := T.base.hC_D_nonneg; have hσ₁ := T.base.hσ₁_nonneg
  have hadj := T.tvAdjointEnergyNormSq_opt_error_le hK (y_N := y_N) (p_N := p_N) hp k
  have hstate_sq : T.base.stateEnergyNormSq (y - y_N) (ParabolicOcp.lastStep hK) ≤ B ^ 2 := by
    rw [← T.base.stateEnergyNorm_sq]
    exact pow_le_pow_left₀ (T.base.stateEnergyNorm_nonneg _ _) hstate 2
  have hsqrt_y : Real.sqrt (T.base.τ * ∑ j : Fin K, ‖y j.succ - y_N j.succ‖ ^ 2) ≤
      B / Real.sqrt T.base.αLB := by
    rw [T.base.stateEnergyNormSq_last hK] at hstate_sq
    exact T.sqrt_tau_sum_norm_sq_le_of_sq (fun j : Fin K ↦ y j.succ - y_N j.succ) hB_nn
      ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans hstate_sq)
  have hobs_sum : T.base.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
      (T.base.cD ^ 2 / T.base.αLB) * B ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j : Fin K ↦ k ≤ j) Finset.univ)
      fun (j : Fin K) _ _ ↦ T.base.obsInner_self_nonneg (y j.succ - y_N j.succ)
    have hle_cd : ∑ j : Fin K, T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
        T.base.cD ^ 2 * ∑ j : Fin K, ‖y j.succ - y_N j.succ‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ T.base.obsInner_self_le_C_D_sq _
    have hsq_y := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_y 2
    rw [Real.sq_sqrt (mul_nonneg T.base.hτ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      div_pow, Real.sq_sqrt hα.le] at hsq_y
    calc T.base.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ)
        ≤ T.base.cD ^ 2 * (T.base.τ * ∑ j : Fin K, ‖y j.succ - y_N j.succ‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left (hsub.trans hle_cd) T.base.hτ_pos.le]
      _ ≤ (T.base.cD ^ 2 / T.base.αLB) * B ^ 2 :=
          (mul_le_mul_of_nonneg_left hsq_y (sq_nonneg _)).trans_eq (by ring)
  have hobs_K : T.base.obsInner (y (Fin.last K) - y_N (Fin.last K))
      (y (Fin.last K) - y_N (Fin.last K)) ≤ B ^ 2 := by
    have ha_sum : 0 ≤ T.base.τ * ∑ j : Fin K, T.base.a ((y - y_N) j.succ) ((y - y_N) j.succ) :=
      mul_nonneg T.base.hτ_pos.le
        (Finset.sum_nonneg fun j _ ↦ T.base.isCoercive_a.apply_self_nonneg _)
    rw [T.base.stateEnergyNormSq_last hK] at hstate_sq; simp only [Pi.sub_apply] at hstate_sq ha_sum
    exact (T.base.obsInner_self_le_mass _).trans (by linarith)
  have hterm1 : (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          T.base.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
      (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2) * B ^ 2 :=
    ((mul_le_mul_of_nonneg_left hobs_sum (by positivity :
      0 ≤ 2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 / T.base.αLB)).trans_eq' (by ring)).trans_eq (by ring)
  rw [ParabolicOcp.adjointEnergyNorm_def]
  exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hobs_K (sq_nonneg T.base.σ₂)])

/-- **Repaired optimal adjoint energy error bound** for `(\hat{P})` (`lem:OptAdjointErrBound`). -/
theorem tvAdjointEnergyNorm_error_le_deltaOptAdjoint (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) (k : Fin K) :
    T.base.adjointEnergyNorm (p - p_N) k ≤ T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N k := by
  obtain ⟨-, hp, -⟩ := (T.isTvOptimalityTriple_iff hK U_ad y₀ y_d u_d y p u).mp ht
  rw [tvDeltaOptAdjoint_def]
  exact T.tvAdjointEnergyNorm_error_le_of_stateBound hK hp (T.tvDeltaOptState_nonneg _ _ _ _ _ _)
    (T.tvStateEnergyNorm_error_le_deltaOptState hK ht hu_N (ParabolicOcp.lastStep hK)) k

/-- Time-integrated `Y`-norm optimal adjoint error bound for `(\hat{P})`. -/
theorem tvSqrt_sum_norm_sq_adjoint_error_le_deltaOptAdjoint (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) :
    Real.sqrt (T.base.τ * ∑ k : Fin K, ‖p k - p_N k‖ ^ 2) ≤
      T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ / Real.sqrt T.base.αLB := by
  have hsq : T.base.adjointEnergyNormSq (p - p_N) ⟨0, hK⟩ ≤
      T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ ^ 2 := by
    rw [← T.base.adjointEnergyNorm_sq]; exact pow_le_pow_left₀ (T.base.adjointEnergyNorm_nonneg _ _)
      (T.tvAdjointEnergyNorm_error_le_deltaOptAdjoint hK ht hu_N ⟨0, hK⟩) 2
  rw [T.base.adjointEnergyNormSq_zero hK] at hsq
  exact T.sqrt_tau_sum_norm_sq_le_of_sq (p - p_N) (T.tvDeltaOptAdjoint_nonneg _ _ _ _ _ _)
    ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans hsq)

/-- Sharpened optimal state error bound when `y₀ ∈ Y_N` (`R_0 = 0`). -/
def tvDeltaOptStateZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : ℝ :=
  Real.sqrt ((2 * T.base.τ / T.base.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖T.base.stateResidual y_N u_N j‖ ^ 2 +
    (2 / T.base.αLB) * T.base.controlDualNormSq * T.tvDeltaControlZeroInit y_d y_N p_N u_N ^ 2)

theorem tvDeltaOptStateZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : T.tvDeltaOptStateZeroInit y_d y_N p_N u_N k = Real.sqrt
      ((2 * T.base.τ / T.base.αLB) * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k),
          ‖T.base.stateResidual y_N u_N j‖ ^ 2 +
        (2 / T.base.αLB) * T.base.controlDualNormSq *
          T.tvDeltaControlZeroInit y_d y_N p_N u_N ^ 2) := by rfl

theorem tvDeltaOptStateZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : 0 ≤ T.tvDeltaOptStateZeroInit y_d y_N p_N u_N k :=
  Real.sqrt_nonneg _

/-- Optimal state energy error bound for `(\hat{P})` when `T.base.embed (y₀ - y_N 0) = 0`. -/
theorem tvStateEnergyNorm_error_le_deltaOptStateZeroInit (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N)
    (hinit : T.base.embed (y₀ - y_N 0) = 0) (k : Fin K) :
    T.base.stateEnergyNorm (y - y_N) k ≤ T.tvDeltaOptStateZeroInit y_d y_N p_N u_N k := by
  obtain ⟨hy, -, -⟩ := (T.isTvOptimalityTriple_iff hK U_ad y₀ y_d u_d y p u).mp ht
  have he := T.base.stateEnergyNormSq_error_le (y_N := y_N) (u_N := u_N) hy k
  have hctrl_sq : controlNormSq T.base.τ (u - u_N) ≤
      T.tvDeltaControlZeroInit y_d y_N p_N u_N ^ 2 := by
    rw [← controlNorm_sq T.base.hτ_pos.le (u - u_N)]
    exact pow_le_pow_left₀ (controlNorm_nonneg _ _)
      (T.tvControlError_le_deltaControlZeroInit hK ht hu_N hinit) 2
  have hmul := mul_le_mul_of_nonneg_left hctrl_sq
    (mul_nonneg (div_nonneg zero_le_two T.base.hαLB_pos.le) T.base.controlDualNormSq_nonneg)
  have hm : T.base.mass (y₀ - y_N 0) (y₀ - y_N 0) = 0 := by
    rw [T.base.mass_self, hinit, norm_zero, sq]; ring
  rw [ParabolicOcp.stateEnergyNorm_def, tvDeltaOptStateZeroInit_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Sharpened optimal adjoint error bound when `y₀ ∈ Y_N`. -/
def tvDeltaOptAdjointZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : ℝ :=
  let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  Real.sqrt ((2 * T.base.τ / T.base.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
    (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2 + T.base.σ₂ ^ 2) *
      T.tvDeltaOptStateZeroInit y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2)

theorem tvDeltaOptAdjointZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (k : Fin K) : T.tvDeltaOptAdjointZeroInit y_d y_N p_N u_N k =
      let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      Real.sqrt ((2 * T.base.τ / T.base.αLB) * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2 + T.base.σ₂ ^ 2) *
          T.tvDeltaOptStateZeroInit y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2) := by rfl

theorem tvDeltaOptAdjointZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) (u_N : CtrlSeq) (k : Fin K) :
    0 ≤ T.tvDeltaOptAdjointZeroInit y_d y_N p_N u_N k := Real.sqrt_nonneg _

/-- Repaired optimal adjoint energy error bound for `(\hat{P})` when
`T.base.embed (y₀ - y_N 0) = 0`. -/
theorem tvAdjointEnergyNorm_error_le_deltaOptAdjointZeroInit (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N)
    (hinit : T.base.embed (y₀ - y_N 0) = 0) (k : Fin K) :
    T.base.adjointEnergyNorm (p - p_N) k ≤ T.tvDeltaOptAdjointZeroInit y_d y_N p_N u_N k := by
  obtain ⟨-, hp, -⟩ := (T.isTvOptimalityTriple_iff hK U_ad y₀ y_d u_d y p u).mp ht
  rw [tvDeltaOptAdjointZeroInit_def]; exact T.tvAdjointEnergyNorm_error_le_of_stateBound hK hp
    (T.tvDeltaOptStateZeroInit_nonneg _ _ _ _ _)
    (T.tvStateEnergyNorm_error_le_deltaOptStateZeroInit hK ht hu_N hinit
      (ParabolicOcp.lastStep hK)) k

/-! ### 4. Dual-Weighted Residual Cost Functional Error Bounds -/

/-- Norm of the time-varying control residual vector `‖\hat{\tilde{r}}_u‖_U` (line 792). -/
def tvControlResidualNorm (u_d : CtrlSeq) (p_N : Fin K → Y) (u_N : CtrlSeq) : ℝ :=
  controlNorm T.base.τ (T.tvControlResidualCoeff u_d p_N u_N)

theorem tvControlResidualNorm_def (u_d : CtrlSeq) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    T.tvControlResidualNorm u_d p_N u_N =
      controlNorm T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) := by rfl

theorem tvControlResidualNorm_nonneg (u_d : CtrlSeq) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    0 ≤ T.tvControlResidualNorm u_d p_N u_N := controlNorm_nonneg _ _

/-- Exact algebraic DWR identity for `2 * (\hat{J}(y, u) - \hat{J}(y_N, u_N))`. -/
theorem two_mul_tvCostFunctional_sub_eq_dwr (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} (u_d : CtrlSeq)
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : CtrlSeq}
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq)
    (hy : T.base.IsStateSolution y₀ u y) (hp : T.IsTvAdjointSolution hK y_d y p) :
    2 * (T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N) =
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (u - u_N) +
        controlInner T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) (u - u_N) -
        T.base.mass (y 0 - y_N 0) ((p ⟨0, hK⟩ - p_N ⟨0, hK⟩) + (2 : ℝ) • p_N ⟨0, hK⟩) -
        T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k ((p k - p_N k) + (2 : ℝ) • p_N k) -
        T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) := by
  obtain ⟨hp_lt, hp_last⟩ := (T.isTvAdjointSolution_iff hK y_d y p).mp hp
  have hp2 : ∀ k : Fin K, (p k - p_N k) + (2 : ℝ) • p_N k = p k + p_N k := fun k ↦ by
    rw [two_smul]; abel
  simp_rw [hp2]
  have hobs_diff : ∀ a b d : Y,
      T.base.obsInner (a - d) (a - d) - T.base.obsInner (b - d) (b - d) =
        -T.base.obsInner ((d - a) + (d - b)) (a - b) := fun a b d ↦ by
    simp only [ParabolicOcp.obsInner_def, map_add, map_sub, inner_add_left, inner_sub_left,
      inner_sub_right]
    rw [real_inner_comm (T.base.obs b) (T.base.obs a),
      real_inner_comm (T.base.obs a) (T.base.obs d),
      real_inner_comm (T.base.obs b) (T.base.obs d)]; ring
  have hctrl_rhs :
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (u - u_N) +
        controlInner T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) (u - u_N) =
      T.base.τ * (∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 -
          ∑ k : Fin K, T.lamStep k * ‖u_N k - u_d k‖ ^ 2) -
        T.base.τ * ∑ k : Fin K, T.base.controlForm (u k - u_N k) (p k + p_N k) := by
    have hcd : ∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 -
          ∑ k : Fin K, T.lamStep k * ‖u_N k - u_d k‖ ^ 2 =
        ∑ k : Fin K, ⟪T.lamStep k • (u k - u_d k), u k - u_N k⟫_ℝ +
          ∑ k : Fin K, ⟪T.lamStep k • (u_N k - u_d k), u k - u_N k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_left,
        show u k - u_d k = (u k - u_N k) + (u_N k - u_d k) by abel, norm_add_sq_real,
        inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm (u_N k - u_d k)]; ring
    have hcf : ∑ k : Fin K, T.base.controlForm (u k - u_N k) (p k + p_N k) =
        ∑ k : Fin K, T.base.controlForm (u k - u_N k) (p k) +
          ∑ k : Fin K, T.base.controlForm (u k - u_N k) (p_N k) := by
      simp_rw [T.base.controlForm_add_right, Finset.sum_add_distrib]
    rw [tvControlResidualCoeff_def, controlInner_sub_left, controlInner_sub_left,
      T.base.controlInner_controlAdjoint, T.base.controlInner_controlAdjoint, hcf,
      controlInner_def, controlInner_def]
    simp only [tvLamSmul_apply, Pi.sub_apply] at hcd ⊢; rw [hcd]; ring
  set ey := fun i : Fin (K + 1) ↦ y i - y_N i
  have hterm : ∀ k : Fin K,
      ((if hk : k.val + 1 < K then T.base.mass (ey k.succ)
        ((p k + p_N k) - (p ⟨k.val + 1, hk⟩ + p_N ⟨k.val + 1, hk⟩))
      else T.base.mass (ey k.succ) (p k + p_N k)) -
        T.base.mass (ey k.succ - ey k.castSucc) (p k + p_N k)) +
        T.base.τ * T.base.controlForm (u k - u_N k) (p k + p_N k) +
        T.base.τ * T.base.stateResidual y_N u_N k (p k + p_N k) +
        T.base.τ * T.tvAdjointResidual y_d y_N p_N k (ey k.succ) =
        -(T.base.τ * (T.σ₁Step k * (T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) -
            T.base.obsInner (y_N k.succ - y_d k) (y_N k.succ - y_d k))) +
          if k.val + 1 < K then 0
          else T.base.σ₂ * (T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
              (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) -
            T.base.obsInner (y_N (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
              (y_N (Fin.last K) - y_d (ParabolicOcp.lastStep hK)))) := fun k ↦ by
    have hs := T.base.stateResidual_error_eq (y_N := y_N) (u_N := u_N) hy k (p k + p_N k)
    rw [map_add (T.base.a _)] at hs; have hτne := T.base.hτ_pos.ne'
    by_cases hk : k.val + 1 < K
    · have hp_k := hp_lt k hk (ey k.succ)
      have hτ_adj : T.base.τ * T.tvAdjointResidual y_d y_N p_N k (ey k.succ) =
          T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y_N k.succ) (ey k.succ) -
            T.base.τ * T.base.a (ey k.succ) (p_N k) -
            T.base.mass (ey k.succ) (p_N k - p_N ⟨k.val + 1, hk⟩) := by
        rw [T.tvAdjointResidual_apply_of_lt _ _ _ hk]; field_simp [hτne]
      have hps : (p k + p_N k) - (p ⟨k.val + 1, hk⟩ + p_N ⟨k.val + 1, hk⟩) =
          (p k - p ⟨k.val + 1, hk⟩) + (p_N k - p_N ⟨k.val + 1, hk⟩) := by abel
      simp only [hk, ↓reduceDIte, ↓reduceIte, add_zero]
      rw [hps, T.base.mass_add_right, hobs_diff, T.base.obsInner_add_left]; linarith
    · have hk_eq : k = ParabolicOcp.lastStep hK := by ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hk_eq; have hp_k := hp_last (ey (Fin.last K))
      have hτ_adj : T.base.τ * T.tvAdjointResidual y_d y_N p_N (ParabolicOcp.lastStep hK)
            (ey (Fin.last K)) = (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
              T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K))
                (ey (Fin.last K)) -
            T.base.τ * T.base.a (ey (Fin.last K)) (p_N (ParabolicOcp.lastStep hK)) -
            T.base.mass (ey (Fin.last K)) (p_N (ParabolicOcp.lastStep hK)) := by
        rw [T.tvAdjointResidual_apply_last hK]; field_simp [hτne]
      simp only [ParabolicOcp.not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte,
        ParabolicOcp.lastStep_succ]
      rw [T.base.mass_add_right, hobs_diff, T.base.obsInner_add_left]
      rw [ParabolicOcp.lastStep_succ hK] at hs; linarith
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have htel : ∑ k : Fin K, ((if hk : k.val + 1 < K then T.base.mass (ey k.succ)
      ((p k + p_N k) - (p ⟨k.val + 1, hk⟩ + p_N ⟨k.val + 1, hk⟩))
      else T.base.mass (ey k.succ) (p k + p_N k)) -
      T.base.mass (ey k.succ - ey k.castSucc) (p k + p_N k)) =
      T.base.mass (ey 0) (p ⟨0, hK⟩ + p_N ⟨0, hK⟩) := by
    have hsbp := T.base.sum_mass_diff_eq hK (y - y_N) (fun k ↦ p k + p_N k)
    simp only [Pi.sub_apply] at hsbp; rw [Finset.sum_sub_distrib]; linarith
  have hlast := sum_filter_ite_last hK ⟨0, hK⟩ (T.base.σ₂ *
    (T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
        (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) -
      T.base.obsInner (y_N (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
        (y_N (Fin.last K) - y_d (ParabolicOcp.lastStep hK))))
  rw [filter_zero_le hK] at hlast
  have hobs_sum_sub : ∑ k : Fin K,
        T.σ₁Step k * (T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) -
          T.base.obsInner (y_N k.succ - y_d k) (y_N k.succ - y_d k)) =
      ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) -
        ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y_N k.succ - y_d k) (y_N k.succ - y_d k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htel,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, hlast, ← Finset.mul_sum, hobs_sum_sub] at hsum
  have h2_cost : 2 * (T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N) =
      T.base.τ * (∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) -
          ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y_N k.succ - y_d k) (y_N k.succ - y_d k)) +
        T.base.σ₂ * (T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
            (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) -
          T.base.obsInner (y_N (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
            (y_N (Fin.last K) - y_d (ParabolicOcp.lastStep hK))) +
        T.base.τ * (∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 -
          ∑ k : Fin K, T.lamStep k * ‖u_N k - u_d k‖ ^ 2) := by
    rw [tvCostFunctional_def, tvCostFunctional_def]; ring
  rw [h2_cost, neg_eq_iff_eq_neg.mp hsum.symm, hctrl_rhs]; ring

/-- Galerkin orthogonality on `Y_N` eliminates `(2 : ℝ) • p_N` in
`two_mul_tvCostFunctional_sub_eq_dwr`. -/
theorem two_mul_tvCostFunctional_sub_eq_dwr_of_reduced {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} (u_d : CtrlSeq)
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} {u u_N : CtrlSeq}
    (hy : T.base.IsStateSolution y₀ u y) (hp : T.IsTvAdjointSolution hK y_d y p)
    (hy_N : T.base.IsReducedStateSolution Y_N y₀ u_N y_N) (hp_N_mem : ∀ k : Fin K, p_N k ∈ Y_N) :
    2 * (T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N) =
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (u - u_N) +
        controlInner T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) (u - u_N) -
        T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) -
        T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k) -
        T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) := by
  have hdwr := T.two_mul_tvCostFunctional_sub_eq_dwr hK u_d y_N p_N u_N hy hp
  have h0 : T.base.mass (y₀ - y_N 0) (p_N ⟨0, hK⟩) = 0 := by
    rw [T.base.mass_sub_left, hy_N.2.1 _ (hp_N_mem ⟨0, hK⟩), sub_self]
  have hm0 : T.base.mass (y 0 - y_N 0) ((p ⟨0, hK⟩ - p_N ⟨0, hK⟩) + (2 : ℝ) • p_N ⟨0, hK⟩) =
      T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) := by
    rw [hy.1, T.base.mass_add_right, T.base.mass_smul_right, h0, mul_zero, add_zero]
  have hres : ∑ k : Fin K, T.base.stateResidual y_N u_N k ((p k - p_N k) + (2 : ℝ) • p_N k) =
      ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k) := Finset.sum_congr rfl fun k _ ↦ by
    rw [map_add, T.base.stateResidual_eq_zero_of_mem hy_N k (Y_N.smul_mem 2 (hp_N_mem k)), add_zero]
  rwa [hm0, hres] at hdwr

/-- Repaired unconstrained DWR cost bound `\hat{Δ}_N^{J,*,uc}(y₀; μ)` (eq. (89), line 1274). -/
def tvDeltaOptCostUnconstrained (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) : ℝ :=
  (1 / 2) * ((T.base.initErrorNorm y₀ y_N + T.base.deltaState y_N u_N (ParabolicOcp.lastStep hK)) *
      T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
    T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
      T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK))

theorem tvDeltaOptCostUnconstrained_def (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    T.tvDeltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N = (1 / 2) *
      ((T.base.initErrorNorm y₀ y_N + T.base.deltaState y_N u_N (ParabolicOcp.lastStep hK)) *
          T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
        T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
          T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK)) := by rfl

theorem tvDeltaOptCostUnconstrained_nonneg (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    0 ≤ T.tvDeltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N := by
  rw [tvDeltaOptCostUnconstrained_def]
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (add_nonneg
    (T.base.initErrorNorm_nonneg _ _) (T.base.deltaState_nonneg _ _ _))
    (T.tvDeltaOptAdjoint_nonneg _ _ _ _ _ _))
    (mul_nonneg (T.tvDeltaAdjoint_nonneg _ _ _ _) (T.tvDeltaOptState_nonneg _ _ _ _ _ _)))

/-- Repaired control-constrained DWR cost functional bound `\hat{Δ}_N^{J,*,c}(y₀; μ)`
(eq. (88), line 1260). -/
def tvDeltaOptCostConstrained (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y) (u_d : CtrlSeq)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) : ℝ :=
  (1 / 2) * ((T.base.initErrorNorm y₀ y_N + T.base.deltaState y_N u_N (ParabolicOcp.lastStep hK)) *
      T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
    T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
      T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) +
    T.tvControlResidualNorm u_d p_N u_N * T.tvDeltaControl y₀ y_d y_N p_N u_N)

theorem tvDeltaOptCostConstrained_def (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y) (u_d : CtrlSeq)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    T.tvDeltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N = (1 / 2) *
      ((T.base.initErrorNorm y₀ y_N + T.base.deltaState y_N u_N (ParabolicOcp.lastStep hK)) *
          T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
        T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
          T.tvDeltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) +
        T.tvControlResidualNorm u_d p_N u_N * T.tvDeltaControl y₀ y_d y_N p_N u_N) := by rfl

theorem tvDeltaOptCostConstrained_eq_unconstrained_add (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (u_d : CtrlSeq) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    T.tvDeltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N =
      T.tvDeltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N +
        (1 / 2) * T.tvControlResidualNorm u_d p_N u_N * T.tvDeltaControl y₀ y_d y_N p_N u_N := by
  rw [tvDeltaOptCostConstrained_def, tvDeltaOptCostUnconstrained_def]; ring

theorem tvDeltaOptCostConstrained_nonneg (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (u_d : CtrlSeq) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    0 ≤ T.tvDeltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N := by
  rw [tvDeltaOptCostConstrained_eq_unconstrained_add]
  exact add_nonneg (T.tvDeltaOptCostUnconstrained_nonneg _ _ _ _ _ _) (mul_nonneg
    (mul_nonneg (by norm_num) (T.tvControlResidualNorm_nonneg _ _ _))
    (T.tvDeltaControl_nonneg _ _ _ _ _))

private lemma tvDwr_residual_abs_le (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u : CtrlSeq}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) :
    |T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)| +
      |T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k)| +
      |T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ)| ≤
      2 * T.tvDeltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N := by
  have h1 : |T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)| ≤
      T.base.initErrorNorm y₀ y_N * T.tvDeltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ := by
    rw [ParabolicOcp.initErrorNorm_def]; exact (T.base.abs_mass_le _ _).trans
      (mul_le_mul_of_nonneg_left ((T.norm_embed_le_adjointEnergyNorm hK (p - p_N)).trans
        (T.tvAdjointEnergyNorm_error_le_deltaOptAdjoint hK ht hu_N ⟨0, hK⟩)) (norm_nonneg _))
  have h2 := abs_tau_sum_le_delta_mul T.base.hτ_pos.le (T.base.stateResidual y_N u_N) (p - p_N)
    (T.tvSqrt_sum_norm_sq_adjoint_error_le_deltaOptAdjoint hK (y_N := y_N) ht hu_N)
  have h3 := abs_tau_sum_le_delta_mul T.base.hτ_pos.le (T.tvAdjointResidual y_d y_N p_N)
    (fun k ↦ y k.succ - y_N k.succ)
    (T.tvSqrt_sum_norm_sq_state_error_le_deltaOptState hK (y_N := y_N) ht hu_N)
  simp only [Pi.sub_apply] at h2
  rw [← T.base.deltaState_last hK] at h2; rw [← T.tvDeltaAdjoint_zero hK] at h3
  rw [tvDeltaOptCostUnconstrained_def]; linarith

private lemma tvControlInner_eq_zero_of_univ {u_d u' : CtrlSeq} {p' : Fin K → Y}
    (hu' : T.IsTvControlOptimal Set.univ u_d p' u') (v : CtrlSeq) :
    controlInner T.base.τ (T.tvLamSmul (u' - u_d) - T.base.controlAdjoint p') v = 0 := by
  obtain ⟨-, hvi⟩ := (T.isTvControlOptimal_iff Set.univ u_d p' u').mp hu'
  have h1 := hvi (v + u') (Set.mem_univ _); have h2 := hvi (-v + u') (Set.mem_univ _)
  rw [add_sub_cancel_right] at h1; rw [add_sub_cancel_right, controlInner_neg_right] at h2; linarith

private lemma tvCostFunctional_sub_le_dwr_core {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) {B : ℝ}
    (hB : controlInner T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) (u - u_N) -
        T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) -
        T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k) -
        T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) ≤
      2 * B) :
    T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N ≤ B := by
  obtain ⟨hy, hp, hu⟩ := (T.isTvOptimalityTriple_iff hK U_ad y₀ y_d u_d y p u).mp ht
  obtain ⟨hy_N, hp_N, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK U_ad y₀ y_d u_d y_N p_N u_N).mp ht_N
  obtain ⟨hp_mem, -, -⟩ := (T.isReducedTvAdjointSolution_iff Y_N hK y_d y_N p_N).mp hp_N
  obtain ⟨-, hu_vi⟩ := (T.isTvControlOptimal_iff U_ad u_d p u).mp hu
  have hdwr := T.two_mul_tvCostFunctional_sub_eq_dwr_of_reduced hK u_d hy hp hy_N hp_mem
  have hvi : controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p)
      (u - u_N) ≤ 0 := by
    have h := hu_vi u_N ((T.isTvControlOptimal_iff U_ad u_d p_N u_N).mp hu_N).1
    rw [show u_N - u = -(u - u_N) by abel, controlInner_neg_right] at h; linarith
  linarith

private lemma abs_tvCostFunctional_sub_le_dwr_core {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK Set.univ y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N) {B : ℝ}
    (hB : |T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) +
        T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k) +
        T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ)| ≤
      2 * B) :
    |T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N| ≤ B := by
  obtain ⟨hy, hp, hu⟩ := (T.isTvOptimalityTriple_iff hK Set.univ y₀ y_d u_d y p u).mp ht
  obtain ⟨hy_N, hp_N, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N).mp ht_N
  obtain ⟨hp_mem, -, -⟩ := (T.isReducedTvAdjointSolution_iff Y_N hK y_d y_N p_N).mp hp_N
  have hdwr := T.two_mul_tvCostFunctional_sub_eq_dwr_of_reduced hK u_d hy hp hy_N hp_mem
  rw [tvControlResidualCoeff_def, T.tvControlInner_eq_zero_of_univ hu (u - u_N),
    T.tvControlInner_eq_zero_of_univ hu_N (u - u_N), zero_add, zero_sub] at hdwr
  have hneg : -T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) -
      T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k) -
      T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) =
      -(T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) +
        T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k) +
        T.base.τ * ∑ k : Fin K,
          T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ)) := by ring
  have habs : |2 * (T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N)| ≤
      2 * B := by rw [hdwr, hneg, abs_neg]; exact hB
  rw [abs_mul, abs_of_pos zero_lt_two] at habs; linarith

/-- **Control-constrained cost functional error bound** for `(\hat{P})`. -/
theorem tvCostFunctional_sub_le_deltaOptCostConstrained {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N ≤
      T.tvDeltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N := by
  obtain ⟨-, -, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK U_ad y₀ y_d u_d y_N p_N u_N).mp ht_N
  have hctrl : controlInner T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) (u - u_N) ≤
      T.tvControlResidualNorm u_d p_N u_N * T.tvDeltaControl y₀ y_d y_N p_N u_N := by
    rw [tvControlResidualNorm_def]
    exact (controlInner_le_mul_controlNorm T.base.hτ_pos.le _ _).trans
      (mul_le_mul_of_nonneg_left (T.tvControlError_le_deltaControl hK ht hu_N)
        (controlNorm_nonneg _ _))
  have hres := T.tvDwr_residual_abs_le hK y_N p_N u_N ht hu_N
  refine T.tvCostFunctional_sub_le_dwr_core hK ht ht_N ?_
  rw [tvDeltaOptCostConstrained_eq_unconstrained_add]
  linarith [neg_le_abs (T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)),
    neg_le_abs (T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k)),
    neg_le_abs (T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]

/-- **Unconstrained cost functional error bound** for `(\hat{P})` (`U_ad = Set.univ`). -/
theorem abs_tvCostFunctional_sub_le_deltaOptCostUnconstrained {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (ht : T.IsTvOptimalityTriple hK Set.univ y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N) :
    |T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N| ≤
      T.tvDeltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N := by
  obtain ⟨-, -, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N).mp ht_N
  have hres := T.tvDwr_residual_abs_le hK y_N p_N u_N ht hu_N
  exact T.abs_tvCostFunctional_sub_le_dwr_core hK ht ht_N
    (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans hres)

/-- Specialization of `tvCostFunctional_sub_le_deltaOptCostConstrained` to `tvOptimalValue` and
`reducedTvOptimalValue`. -/
theorem tvOptimalValue_sub_reducedTvOptimalValue_le (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (hK : 0 < K)
    {U_ad : Set CtrlSeq} (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : Convex ℝ U_ad) (y₀ : Y) (y_d : Fin K → Y) (u_d : CtrlSeq) :
    let t_N := T.reducedTvOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    T.tvOptimalValue hK hne hclosed hconv y₀ y_d u_d -
        T.reducedTvOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d ≤
      T.tvDeltaOptCostConstrained hK y₀ y_d u_d t_N.1 t_N.2.1 t_N.2.2 := by
  rw [tvOptimalValue_def, reducedTvOptimalValue_def]
  exact T.tvCostFunctional_sub_le_deltaOptCostConstrained hK
    (T.tvOptimalTriple_spec hK hne hclosed hconv y₀ y_d u_d)
    (T.reducedTvOptimalTriple_spec Y_N hm hK hne hclosed hconv y₀ y_d u_d)

/-- Specialization of `abs_tvCostFunctional_sub_le_deltaOptCostUnconstrained` to `tvOptimalValue`
and `reducedTvOptimalValue` over `U_ad = Set.univ`. -/
theorem abs_tvOptimalValue_sub_reducedTvOptimalValue_le (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (hK : 0 < K)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : CtrlSeq) :
    let t_N := T.reducedTvOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
      y₀ y_d u_d
    |T.tvOptimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
        T.reducedTvOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d| ≤
      T.tvDeltaOptCostUnconstrained hK y₀ y_d t_N.1 t_N.2.1 t_N.2.2 := by
  rw [tvOptimalValue_def, reducedTvOptimalValue_def]
  exact T.abs_tvCostFunctional_sub_le_deltaOptCostUnconstrained hK
    (T.tvOptimalTriple_spec hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d)
    (T.reducedTvOptimalTriple_spec Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d)

/-! ### 5. Zero-Initial-Error Cost Sharpenings (`y₀ ∈ Y_N`) -/

/-- Sharpened unconstrained DWR cost bound when `y₀ ∈ Y_N`. -/
def tvDeltaOptCostUnconstrainedZeroInit (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) : ℝ :=
  (1 / 2) * (T.base.deltaState y_N u_N (ParabolicOcp.lastStep hK) *
      T.tvDeltaOptAdjointZeroInit y_d y_N p_N u_N ⟨0, hK⟩ +
    T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
      T.tvDeltaOptStateZeroInit y_d y_N p_N u_N (ParabolicOcp.lastStep hK))

theorem tvDeltaOptCostUnconstrainedZeroInit_def (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    T.tvDeltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N = (1 / 2) *
      (T.base.deltaState y_N u_N (ParabolicOcp.lastStep hK) *
          T.tvDeltaOptAdjointZeroInit y_d y_N p_N u_N ⟨0, hK⟩ +
        T.tvDeltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
          T.tvDeltaOptStateZeroInit y_d y_N p_N u_N (ParabolicOcp.lastStep hK)) := by rfl

theorem tvDeltaOptCostUnconstrainedZeroInit_nonneg (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    0 ≤ T.tvDeltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N := by
  rw [tvDeltaOptCostUnconstrainedZeroInit_def]
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (T.base.deltaState_nonneg _ _ _)
    (T.tvDeltaOptAdjointZeroInit_nonneg _ _ _ _ _))
    (mul_nonneg (T.tvDeltaAdjoint_nonneg _ _ _ _) (T.tvDeltaOptStateZeroInit_nonneg _ _ _ _ _)))

/-- Sharpened constrained DWR cost bound when `y₀ ∈ Y_N`. -/
def tvDeltaOptCostConstrainedZeroInit (hK : 0 < K) (y_d : Fin K → Y) (u_d : CtrlSeq)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) : ℝ :=
  T.tvDeltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N +
    (1 / 2) * T.tvControlResidualNorm u_d p_N u_N * T.tvDeltaControlZeroInit y_d y_N p_N u_N

theorem tvDeltaOptCostConstrainedZeroInit_def (hK : 0 < K) (y_d : Fin K → Y) (u_d : CtrlSeq)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    T.tvDeltaOptCostConstrainedZeroInit hK y_d u_d y_N p_N u_N =
      T.tvDeltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N +
        (1 / 2) * T.tvControlResidualNorm u_d p_N u_N *
          T.tvDeltaControlZeroInit y_d y_N p_N u_N := by rfl

theorem tvDeltaOptCostConstrainedZeroInit_nonneg (hK : 0 < K) (y_d : Fin K → Y)
    (u_d : CtrlSeq) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : CtrlSeq) :
    0 ≤ T.tvDeltaOptCostConstrainedZeroInit hK y_d u_d y_N p_N u_N := by
  rw [tvDeltaOptCostConstrainedZeroInit_def]
  exact add_nonneg (T.tvDeltaOptCostUnconstrainedZeroInit_nonneg _ _ _ _ _) (mul_nonneg
    (mul_nonneg (by norm_num) (T.tvControlResidualNorm_nonneg _ _ _))
    (T.tvDeltaControlZeroInit_nonneg _ _ _ _))

private lemma tvInit_eq_zero_of_mem {Y_N : Submodule ℝ Y} (hK : 0 < K) {y₀ : Y} {u_N : CtrlSeq}
    {y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hy₀ : y₀ ∈ Y_N)
    (hy_N : T.base.IsReducedStateSolution Y_N y₀ u_N y_N) :
    T.base.embed (y₀ - y_N 0) = 0 ∧
      T.base.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) = 0 := by
  have hinit : T.base.embed (y₀ - y_N 0) = 0 := norm_eq_zero.mp
    ((T.base.initErrorNorm_def y₀ y_N).symm.trans (T.base.initErrorNorm_eq_zero_of_mem hy₀ hy_N))
  exact ⟨hinit, by rw [ParabolicOcp.mass_def, hinit, inner_zero_left]⟩

private lemma tvDwr_residual_abs_le_zeroInit (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u : CtrlSeq}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : CtrlSeq) (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) (hinit : T.base.embed (y₀ - y_N 0) = 0) :
    |T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k)| +
      |T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ)| ≤
      2 * T.tvDeltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N := by
  have hsq_p : T.base.adjointEnergyNormSq (p - p_N) ⟨0, hK⟩ ≤
      T.tvDeltaOptAdjointZeroInit y_d y_N p_N u_N ⟨0, hK⟩ ^ 2 := by
    rw [← T.base.adjointEnergyNorm_sq]; exact pow_le_pow_left₀ (T.base.adjointEnergyNorm_nonneg _ _)
      (T.tvAdjointEnergyNorm_error_le_deltaOptAdjointZeroInit hK ht hu_N hinit ⟨0, hK⟩) 2
  rw [T.base.adjointEnergyNormSq_zero hK] at hsq_p
  have hsq_y : T.base.stateEnergyNormSq (y - y_N) (ParabolicOcp.lastStep hK) ≤
      T.tvDeltaOptStateZeroInit y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2 := by
    rw [← T.base.stateEnergyNorm_sq]; exact pow_le_pow_left₀ (T.base.stateEnergyNorm_nonneg _ _)
      (T.tvStateEnergyNorm_error_le_deltaOptStateZeroInit hK ht hu_N hinit
        (ParabolicOcp.lastStep hK)) 2
  rw [T.base.stateEnergyNormSq_last hK] at hsq_y
  have h2 := abs_tau_sum_le_delta_mul T.base.hτ_pos.le (T.base.stateResidual y_N u_N) (p - p_N)
    (T.sqrt_tau_sum_norm_sq_le_of_sq (p - p_N) (T.tvDeltaOptAdjointZeroInit_nonneg _ _ _ _ _)
      ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans hsq_p))
  have h3 := abs_tau_sum_le_delta_mul T.base.hτ_pos.le (T.tvAdjointResidual y_d y_N p_N)
    (fun k ↦ y k.succ - y_N k.succ) (T.sqrt_tau_sum_norm_sq_le_of_sq
      (fun k ↦ y k.succ - y_N k.succ) (T.tvDeltaOptStateZeroInit_nonneg _ _ _ _ _)
      ((le_add_of_nonneg_left (T.base.mass_self_nonneg _)).trans hsq_y))
  simp only [Pi.sub_apply] at h2; rw [← T.base.deltaState_last hK] at h2
  rw [← T.tvDeltaAdjoint_zero hK] at h3; rw [tvDeltaOptCostUnconstrainedZeroInit_def]; linarith

/-- Sharpened constrained cost error bound for `(\hat{P})` when `y₀ ∈ Y_N`. -/
theorem tvCostFunctional_sub_le_deltaOptCostConstrainedZeroInit {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set CtrlSeq} {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hy₀ : y₀ ∈ Y_N)
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N ≤
      T.tvDeltaOptCostConstrainedZeroInit hK y_d u_d y_N p_N u_N := by
  obtain ⟨hy_N, -, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK U_ad y₀ y_d u_d y_N p_N u_N).mp ht_N
  obtain ⟨hinit, hm0⟩ := T.tvInit_eq_zero_of_mem hK (p := p) (p_N := p_N) hy₀ hy_N
  have hctrl : controlInner T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) (u - u_N) ≤
      T.tvControlResidualNorm u_d p_N u_N * T.tvDeltaControlZeroInit y_d y_N p_N u_N := by
    rw [tvControlResidualNorm_def]
    exact (controlInner_le_mul_controlNorm T.base.hτ_pos.le _ _).trans
      (mul_le_mul_of_nonneg_left (T.tvControlError_le_deltaControlZeroInit_of_mem hK hy₀ ht ht_N)
        (controlNorm_nonneg _ _))
  have hres := T.tvDwr_residual_abs_le_zeroInit hK y_N p_N u_N ht hu_N hinit
  refine T.tvCostFunctional_sub_le_dwr_core hK ht ht_N ?_
  rw [tvDeltaOptCostConstrainedZeroInit_def, hm0, sub_zero]
  linarith [neg_le_abs (T.base.τ * ∑ k : Fin K, T.base.stateResidual y_N u_N k (p k - p_N k)),
    neg_le_abs (T.base.τ * ∑ k : Fin K, T.tvAdjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]

/-- Sharpened unconstrained cost error bound for `(\hat{P})` when `y₀ ∈ Y_N`. -/
theorem abs_tvCostFunctional_sub_le_deltaOptCostUnconstrainedZeroInit {Y_N : Submodule ℝ Y}
    (hK : 0 < K) {y₀ : Y} {y_d : Fin K → Y} {u_d u u_N : CtrlSeq}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hy₀ : y₀ ∈ Y_N) (ht : T.IsTvOptimalityTriple hK Set.univ y₀ y_d u_d y p u)
    (ht_N : T.IsReducedTvOptimalityTriple Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N) :
    |T.tvCostFunctional hK y_d u_d y u - T.tvCostFunctional hK y_d u_d y_N u_N| ≤
      T.tvDeltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N := by
  obtain ⟨hy_N, -, hu_N⟩ :=
    (T.isReducedTvOptimalityTriple_iff Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N).mp ht_N
  obtain ⟨hinit, hm0⟩ := T.tvInit_eq_zero_of_mem hK (p := p) (p_N := p_N) hy₀ hy_N
  have hres := T.tvDwr_residual_abs_le_zeroInit hK y_N p_N u_N ht hu_N hinit
  refine T.abs_tvCostFunctional_sub_le_dwr_core hK ht ht_N ?_
  rw [hm0, zero_add]; exact (abs_add_le _ _).trans hres

end TimeVaryingParabolicOcp

end Papers.arxiv_2111_00597
