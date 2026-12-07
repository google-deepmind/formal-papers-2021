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

public import Papers.arxiv_2111_00597.Residuals
public import Papers.arxiv_2111_00597.ReducedWellPosedness

/-!
# A Posteriori Error Bounds for State, Adjoint, and Optimal Control

Formalizes Section 2.2.1 (`sec:APosterioriErrorBounds`, lines 655–750 of `rb_mpc_arxiv.tex`) of
Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for Parametrized
Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`), under
standard Lean axioms:

- Auxiliary state and adjoint error bounds (`lem:Hilfslem_OptStateErr`, `lem:Hilfslem_OptAdjErr`).
- Optimal control error bound (`prop:OptControlErrBound`) and zero-initial-error sharpening
  (`deltaControlZeroInit`, Remark 2.8 at lines 811–813).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

namespace ParabolicOcp

/-! ### 1. Algebraic and Cauchy–Schwarz Helpers -/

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
  have h1 : 2 * τ * x ≤ 2 * τ * (a * b) := mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 : (2 * τ / α) * a ^ 2 + (τ * α * b ^ 2) / 2 - 2 * τ * (a * b) =
      (τ * α / 2) * (2 / α * a - b) ^ 2 := by field_simp [hα.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ τ * α / 2) (sq_nonneg (2 / α * a - b))]

private lemma sqrt_mul_le_sq_add_half {c r y : ℝ} (hc : 0 ≤ c) :
    r * (Real.sqrt c * y) ≤ (c / 2) * r ^ 2 + (1 / 2) * y ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt c * r - y), Real.sq_sqrt hc]

private lemma sqrt_mul_le_half_sq_add {c r y : ℝ} (hc : 0 ≤ c) :
    r * (Real.sqrt c * y) ≤ (c / 4) * r ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt c * r - 2 * y), Real.sq_sqrt hc]

private lemma filter_le_lastStep {K : ℕ} (hK : 0 < K) :
    Finset.univ.filter (fun j : Fin K ↦ j ≤ lastStep hK) = Finset.univ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def,
    lastStep_val]; exact Nat.le_sub_one_of_lt j.isLt

private lemma filter_zero_le {K : ℕ} (hK : 0 < K) :
    Finset.univ.filter (fun j : Fin K ↦ (⟨0, hK⟩ : Fin K) ≤ j) = Finset.univ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  exact Nat.zero_le _

private lemma sum_filter_le_succ_sub_castSucc {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∀ (n : ℕ) (hn : n < K),
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ ⟨n, hn⟩), (f j.succ - f j.castSucc) =
        f ⟨n + 1, Nat.succ_lt_succ hn⟩ - f 0
  | 0, hn => by
    have hs : Finset.univ.filter (fun j : Fin K ↦ j ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hs, Finset.sum_singleton]; rfl
  | n + 1, hn => by
    have hn' : n < K := Nat.lt_of_succ_lt hn
    have hs : Finset.univ.filter (fun j : Fin K ↦ j ≤ ⟨n + 1, hn⟩) =
        insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun j : Fin K ↦ j ≤ ⟨n, hn'⟩)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.le_def]; omega
    have hnin : ⟨n + 1, hn⟩ ∉ Finset.univ.filter (fun j : Fin K ↦ j ≤ ⟨n, hn'⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hs, Finset.sum_insert hnin, sum_filter_le_succ_sub_castSucc f n hn']
    change (f ⟨n + 2, _⟩ - f ⟨n + 1, _⟩) + (f ⟨n + 1, _⟩ - f 0) = f ⟨n + 2, _⟩ - f 0; ring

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
variable (S : ParabolicOcp Y H H_D m)

private lemma tau_sum_norm_sq_le_of_sum_a (v : Fin K → Y) {B : ℝ}
    (hB : S.τ * ∑ k : Fin K, S.a (v k) (v k) ≤ B) : S.τ * ∑ k : Fin K, ‖v k‖ ^ 2 ≤ B / S.αLB := by
  have ha : S.τ * (S.αLB * ∑ k : Fin K, ‖v k‖ ^ 2) ≤ S.τ * ∑ k : Fin K, S.a (v k) (v k) :=
    mul_le_mul_of_nonneg_left
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ S.ha_coercive (v k)) S.hτ_pos.le
  rw [le_div_iff₀ S.hαLB_pos]; linarith

private lemma norm_embed_le_adjointEnergyNorm (hK : 0 < K) (v : Fin K → Y) :
    ‖S.embed (v ⟨0, hK⟩)‖ ≤ S.adjointEnergyNorm v ⟨0, hK⟩ := by
  rw [adjointEnergyNorm_def, S.adjointEnergyNormSq_zero hK,
    ← Real.sqrt_sq (norm_nonneg (S.embed (v ⟨0, hK⟩))), ← S.mass_self]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (mul_nonneg S.hτ_pos.le (Finset.sum_nonneg fun j _ ↦ S.isCoercive_a.apply_self_nonneg _)))

/-! ### 2. Auxiliary State and Adjoint Error Bounds (`lem:Hilfslem_OptStateErr/OptAdjErr`) -/

/-- Auxiliary squared state energy error bound (`lem:Hilfslem_OptStateErr`) at `k : Fin K`. -/
theorem stateEnergyNormSq_error_le {y₀ : Y} {u u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    {y y_N : Fin (K + 1) → Y} (hy : S.IsStateSolution y₀ u y) (k : Fin K) :
    S.stateEnergyNormSq (y - y_N) k ≤
      (2 * S.τ / S.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2 +
        (2 / S.αLB) * S.controlDualNormSq * controlNormSq S.τ (u - u_N) +
        S.mass (y₀ - y_N 0) (y₀ - y_N 0) := by
  have hstep : ∀ j : Fin K,
      S.mass (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) -
        S.mass (y j.castSucc - y_N j.castSucc) (y j.castSucc - y_N j.castSucc) +
        S.τ * S.a (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
        (2 * S.τ / S.αLB) * ‖S.stateResidual y_N u_N j‖ ^ 2 +
          (2 * S.τ / S.αLB) * S.controlDualNormSq * ‖u j - u_N j‖ ^ 2 := by
    intro j
    have heq := S.stateResidual_error_eq (y_N := y_N) (u_N := u_N) hy j (y j.succ - y_N j.succ)
    rw [S.mass_sub_left] at heq
    have hm2 := S.two_mul_mass_le (y j.castSucc - y_N j.castSucc) (y j.succ - y_N j.succ)
    have hctrl := two_mul_tau_le_sq S.hτ_pos.le S.hαLB_pos
      ((le_abs_self _).trans (S.abs_controlForm_le (u j - u_N j) (y j.succ - y_N j.succ)))
    rw [mul_pow, Real.sq_sqrt S.controlDualNormSq_nonneg, ← mul_assoc] at hctrl
    have hres := two_mul_tau_le_sq S.hτ_pos.le S.hαLB_pos
      ((le_abs_self _).trans ((S.stateResidual y_N u_N j).le_opNorm (y j.succ - y_N j.succ)))
    have ha : S.τ * S.αLB * ‖y j.succ - y_N j.succ‖ ^ 2 ≤
        S.τ * S.a (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (S.ha_coercive _) S.hτ_pos.le
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k)) ↦
    hstep j
  have htel : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k),
      (S.mass (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) -
        S.mass (y j.castSucc - y_N j.castSucc) (y j.castSucc - y_N j.castSucc)) =
      S.mass (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) -
        S.mass (y₀ - y_N 0) (y₀ - y_N 0) := by
    have h' := sum_filter_le_succ_sub_castSucc (fun i ↦ S.mass (y i - y_N i) (y i - y_N i)) k.val
      k.isLt
    rwa [Fin.eta k k.isLt, show (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (K + 1)) = k.succ from
      rfl, show y 0 - y_N 0 = y₀ - y_N 0 by rw [hy.1]] at h'
  have hu_le : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k),
      (2 * S.τ / S.αLB) * S.controlDualNormSq * ‖u j - u_N j‖ ^ 2 ≤
      (2 / S.αLB) * S.controlDualNormSq * controlNormSq S.τ (u - u_N) := by
    rw [← Finset.mul_sum]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j : Fin K ↦ j ≤ k) Finset.univ)
      fun (j : Fin K) _ _ ↦ sq_nonneg ‖u j - u_N j‖
    have := S.hτ_pos.le; have := S.hαLB_pos.le; have := S.controlDualNormSq_nonneg
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq
      (by rw [controlNormSq_def]; simp; ring)
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    at hsum
  rw [stateEnergyNormSq_def]; simp only [Pi.sub_apply] at *; linarith

/-- Full-horizon squared state energy error bound at `lastStep hK` (`lem:Hilfslem_OptStateErr`). -/
theorem stateEnergyNormSq_error_last_le (hK : 0 < K) {y₀ : Y}
    {u u_N : Fin K → EuclideanSpace ℝ (Fin m)} {y y_N : Fin (K + 1) → Y}
    (hy : S.IsStateSolution y₀ u y) :
    S.stateEnergyNormSq (y - y_N) (lastStep hK) ≤
      (2 * S.τ / S.αLB) * ∑ j : Fin K, ‖S.stateResidual y_N u_N j‖ ^ 2 +
        (2 / S.αLB) * S.controlDualNormSq * controlNormSq S.τ (u - u_N) +
        S.mass (y₀ - y_N 0) (y₀ - y_N 0) := by
  simpa only [filter_le_lastStep hK] using
    S.stateEnergyNormSq_error_le (y_N := y_N) (u_N := u_N) hy (lastStep hK)

/-- Auxiliary unsquared state energy error bound (`lem:Hilfslem_OptStateErr`) at `k : Fin K`. -/
theorem stateEnergyNorm_error_le {y₀ : Y} {u u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    {y y_N : Fin (K + 1) → Y} (hy : S.IsStateSolution y₀ u y) (k : Fin K) :
    S.stateEnergyNorm (y - y_N) k ≤ Real.sqrt ((2 * S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2 +
      (2 / S.αLB) * S.controlDualNormSq * controlNormSq S.τ (u - u_N) +
      S.mass (y₀ - y_N 0) (y₀ - y_N 0)) := by
  rw [stateEnergyNorm_def]; exact Real.sqrt_le_sqrt (S.stateEnergyNormSq_error_le hy k)

/-- Auxiliary time-integrated `Y`-norm state error bound (`eq:StateOptErrBound_ProofDeltaALT`). -/
theorem sum_norm_sq_state_error_le {y₀ : Y} {u u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    {y y_N : Fin (K + 1) → Y} (hy : S.IsStateSolution y₀ u y) :
    S.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2 ≤
      (2 * S.τ / S.αLB ^ 2) * ∑ k : Fin K, ‖S.stateResidual y_N u_N k‖ ^ 2 +
        (2 / S.αLB ^ 2) * S.controlDualNormSq * controlNormSq S.τ (u - u_N) +
        S.mass (y₀ - y_N 0) (y₀ - y_N 0) / S.αLB := by
  by_cases hK : 0 < K
  · have he := S.stateEnergyNormSq_error_last_le hK (y_N := y_N) (u_N := u_N) hy
    rw [S.stateEnergyNormSq_last hK] at he
    exact (S.tau_sum_norm_sq_le_of_sum_a (fun k : Fin K ↦ y k.succ - y_N k.succ)
      ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans he)).trans_eq (by ring)
  · obtain rfl := Nat.eq_zero_of_not_pos hK
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, controlNormSq_def, zero_add]
    exact div_nonneg (S.mass_self_nonneg _) S.hαLB_pos.le

/-- Auxiliary squared adjoint energy error bound (`eq:AdjOptErrBound_ProofDeltaALT_Enorm`) at any
step `k : Fin K`. -/
theorem adjointEnergyNormSq_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hp : S.IsAdjointSolution hK y_d y p)
    (k : Fin K) :
    S.adjointEnergyNormSq (p - p_N) k ≤
      (2 * S.τ / S.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
            S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
        S.σ₂ ^ 2 * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K)) := by
  have hstep : ∀ j : Fin K,
      (if hj : j.val + 1 < K then
          S.mass (p j - p_N j) (p j - p_N j) - S.mass (p ⟨j.val + 1, hj⟩ - p_N ⟨j.val + 1, hj⟩)
            (p ⟨j.val + 1, hj⟩ - p_N ⟨j.val + 1, hj⟩)
        else S.mass (p j - p_N j) (p j - p_N j)) + S.τ * S.a (p j - p_N j) (p j - p_N j) ≤
        (2 * S.τ / S.αLB) * ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
          (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
            S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
          if j.val + 1 < K then 0
          else S.σ₂ ^ 2 * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
            (y (Fin.last K) - y_N (Fin.last K)) := by
    intro j
    have hres := two_mul_tau_le_sq S.hτ_pos.le S.hαLB_pos
      ((le_abs_self _).trans ((S.adjointResidual y_d y_N p_N j).le_opNorm (p j - p_N j)))
    have hobs1 : -2 * S.τ * S.σ₁ * S.obsInner (y j.succ - y_N j.succ) (p j - p_N j) ≤
        (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
            S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
          (S.τ * S.αLB * ‖p j - p_N j‖ ^ 2) / 2 := by
      have h1 := (neg_le_abs _).trans (S.abs_obsInner_le (y j.succ - y_N j.succ) (p j - p_N j))
      rw [← Real.sqrt_sq (norm_nonneg _), ← obsInner_self] at h1
      have h2 : -S.σ₁ * S.obsInner (y j.succ - y_N j.succ) (p j - p_N j) ≤
          (S.cD * S.σ₁ * Real.sqrt (S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ))) *
            ‖p j - p_N j‖ :=
        (by ring : -S.σ₁ * S.obsInner _ _ = S.σ₁ * (-S.obsInner _ _)).trans_le
          ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (S.hobs_le_C_D _) (Real.sqrt_nonneg _))) S.hσ₁_nonneg).trans_eq (by ring))
      have hy := two_mul_tau_le_sq S.hτ_pos.le S.hαLB_pos h2
      rw [mul_pow, mul_pow, Real.sq_sqrt (S.obsInner_self_nonneg _)] at hy
      exact (by ring : -2 * S.τ * S.σ₁ * S.obsInner _ _ =
        2 * S.τ * (-S.σ₁ * S.obsInner _ _)).trans_le (hy.trans_eq (by ring))
    have ha : S.τ * S.αLB * ‖p j - p_N j‖ ^ 2 ≤ S.τ * S.a (p j - p_N j) (p j - p_N j) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (S.ha_coercive _) S.hτ_pos.le
    by_cases hj : j.val + 1 < K
    · simp only [hj, ↓reduceDIte, ↓reduceIte, add_zero]
      have heq := S.adjointResidual_error_eq (y_N := y_N) (p_N := p_N) hp hj (p j - p_N j)
      rw [S.mass_sub_right] at heq
      have hm2 := S.two_mul_mass_le (p j - p_N j) (p ⟨j.val + 1, hj⟩ - p_N ⟨j.val + 1, hj⟩)
      linarith
    · have hj_eq : j = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hj_eq; simp only [not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte, lastStep_succ]
      have heq := S.adjointResidual_final_error_eq (y_N := y_N) (p_N := p_N) hp
        (p (lastStep hK) - p_N (lastStep hK))
      have hobs2 : -2 * S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
            (p (lastStep hK) - p_N (lastStep hK)) ≤
          S.σ₂ ^ 2 * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
              (y (Fin.last K) - y_N (Fin.last K)) +
            S.mass (p (lastStep hK) - p_N (lastStep hK)) (p (lastStep hK) - p_N (lastStep hK)) := by
        have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
          (S.abs_obsInner_le (y (Fin.last K) - y_N (Fin.last K))
            (p (lastStep hK) - p_N (lastStep hK)))) (mul_nonneg zero_le_two S.hσ₂_nonneg)
        have h2 := (by ring : -2 * S.σ₂ * S.obsInner _ _ = 2 * S.σ₂ * (-S.obsInner _ _)).trans_le
          ((h1.trans_eq (by ring)).trans (two_mul_le_add_sq
            (S.σ₂ * ‖S.obs (y (Fin.last K) - y_N (Fin.last K))‖)
            ‖S.obs (p (lastStep hK) - p_N (lastStep hK))‖))
        rw [mul_pow, ← obsInner_self, ← obsInner_self] at h2
        linarith [S.obsInner_self_le_mass (p (lastStep hK) - p_N (lastStep hK))]
      rw [lastStep_succ] at hobs1; linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j)) ↦
    hstep j
  have htel := sum_filter_ge_backward_diff
    (fun j ↦ S.mass (p j - p_N j) (p j - p_N j)) (K - 1 - k.val) k rfl
  have hlast := sum_filter_ite_last hK k
    (S.σ₂ ^ 2 * S.obsInner (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)))
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlast] at hsum
  rw [adjointEnergyNormSq_def]; simp only [Pi.sub_apply] at *; exact hsum

/-- Full-horizon squared adjoint energy error bound at `k = ⟨0, hK⟩`. -/
theorem adjointEnergyNormSq_error_zero_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hp : S.IsAdjointSolution hK y_d y p) :
    S.adjointEnergyNormSq (p - p_N) ⟨0, hK⟩ ≤
      (2 * S.τ / S.αLB) * ∑ j : Fin K, ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
          ∑ j : Fin K, S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
        S.σ₂ ^ 2 * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K)) := by
  simpa only [filter_zero_le hK] using
    S.adjointEnergyNormSq_error_le hK (y_N := y_N) (p_N := p_N) hp ⟨0, hK⟩

/-- Auxiliary unsquared adjoint energy error bound (`lem:Hilfslem_OptAdjErr`) at `k : Fin K`. -/
theorem adjointEnergyNorm_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hp : S.IsAdjointSolution hK y_d y p)
    (k : Fin K) :
    S.adjointEnergyNorm (p - p_N) k ≤ Real.sqrt ((2 * S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
      (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) +
      S.σ₂ ^ 2 * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
        (y (Fin.last K) - y_N (Fin.last K))) := by
  rw [adjointEnergyNorm_def]; exact Real.sqrt_le_sqrt (S.adjointEnergyNormSq_error_le hK hp k)

/-- Auxiliary time-integrated `Y`-norm adjoint error bound (`eq:AdjOptErrBound_ProofDeltaALT`). -/
theorem sum_norm_sq_adjoint_error_le (hK : 0 < K) {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y} (hp : S.IsAdjointSolution hK y_d y p) :
    S.τ * ∑ k : Fin K, ‖p k - p_N k‖ ^ 2 ≤
      (2 * S.τ / S.αLB ^ 2) * ∑ k : Fin K, ‖S.adjointResidual y_d y_N p_N k‖ ^ 2 +
        (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB ^ 2) *
          ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) +
        (S.σ₂ ^ 2 / S.αLB) * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K)) := by
  have he := S.adjointEnergyNormSq_error_zero_le hK (y_N := y_N) (p_N := p_N) hp
  rw [S.adjointEnergyNormSq_zero hK] at he
  exact (S.tau_sum_norm_sq_le_of_sum_a (p - p_N)
    ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans he)).trans_eq (by ring)

/-! ### 3. Optimal Control Error Bound (`prop:OptControlErrBound`) -/

/-- Dual norm of the full-horizon state residual `R_y = √(τ ∑_{k=1}^K ‖r_y^k‖_{Y'}^2)`. -/
def stateResidualNorm (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (S.τ * ∑ k : Fin K, ‖S.stateResidual y_N u_N k‖ ^ 2)

theorem stateResidualNorm_def (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateResidualNorm y_N u_N =
      Real.sqrt (S.τ * ∑ k : Fin K, ‖S.stateResidual y_N u_N k‖ ^ 2) := by rfl

theorem stateResidualNorm_nonneg (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.stateResidualNorm y_N u_N := Real.sqrt_nonneg _

/-- Dual norm of the full-horizon adjoint residual `R_p = √(τ ∑_{k=1}^K ‖r_p^k‖_{Y'}^2)`. -/
def adjointResidualNorm (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : ℝ :=
  Real.sqrt (S.τ * ∑ k : Fin K, ‖S.adjointResidual y_d y_N p_N k‖ ^ 2)

theorem adjointResidualNorm_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    S.adjointResidualNorm y_d y_N p_N =
      Real.sqrt (S.τ * ∑ k : Fin K, ‖S.adjointResidual y_d y_N p_N k‖ ^ 2) := by rfl

theorem adjointResidualNorm_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    0 ≤ S.adjointResidualNorm y_d y_N p_N := Real.sqrt_nonneg _

/-- Initial-condition $L^2(\Omega)$ error norm `R_0 = ‖ι (y₀ - y_N 0)‖_H`. -/
def initErrorNorm (y₀ : Y) (y_N : Fin (K + 1) → Y) : ℝ := ‖S.embed (y₀ - y_N 0)‖

theorem initErrorNorm_def (y₀ : Y) (y_N : Fin (K + 1) → Y) :
    S.initErrorNorm y₀ y_N = ‖S.embed (y₀ - y_N 0)‖ := by rfl

theorem initErrorNorm_nonneg (y₀ : Y) (y_N : Fin (K + 1) → Y) : 0 ≤ S.initErrorNorm y₀ y_N :=
  norm_nonneg _

theorem initErrorNorm_eq_zero_of_mem {Y_N : Submodule ℝ Y} {y₀ : Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} (hy₀ : y₀ ∈ Y_N)
    (hy_N : S.IsReducedStateSolution Y_N y₀ u_N y_N) : S.initErrorNorm y₀ y_N = 0 := by
  have hm : S.mass (y₀ - y_N 0) (y₀ - y_N 0) = 0 := by
    rw [S.mass_sub_left, hy_N.2.1 _ (Y_N.sub_mem hy₀ (hy_N.1 0)), sub_self]
  rw [S.mass_self] at hm; exact sq_eq_zero_iff.mp hm

/-- Linear coefficient `c₁(μ)` in `prop:OptControlErrBound`. -/
def controlErrC1 (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : ℝ :=
  (1 / (Real.sqrt 2 * S.αLB * S.lam)) * Real.sqrt S.controlDualNormSq *
    S.adjointResidualNorm y_d y_N p_N

theorem controlErrC1_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    S.controlErrC1 y_d y_N p_N = (1 / (Real.sqrt 2 * S.αLB * S.lam)) *
      Real.sqrt S.controlDualNormSq * S.adjointResidualNorm y_d y_N p_N := by rfl

theorem controlErrC1_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    0 ≤ S.controlErrC1 y_d y_N p_N := by
  have := S.hαLB_pos.le; have := S.hlam_pos.le
  have := S.adjointResidualNorm_nonneg y_d y_N p_N; rw [controlErrC1_def]; positivity

/-- Constant coefficient `c₂(μ)` in `prop:OptControlErrBound` (`eq:c_2`). -/
def controlErrC2 (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / S.lam) *
    ((2 * Real.sqrt 2 / S.αLB * S.stateResidualNorm y_N u_N +
        (1 + Real.sqrt 2) / Real.sqrt S.αLB * S.initErrorNorm y₀ y_N) *
        S.adjointResidualNorm y_d y_N p_N +
      (S.cD ^ 2 * S.σ₁ / S.αLB + S.σ₂ / 2) * S.initErrorNorm y₀ y_N ^ 2 +
      (S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 + S.σ₂ / (2 * S.αLB)) * S.stateResidualNorm y_N u_N ^ 2)

theorem controlErrC2_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.controlErrC2 y₀ y_d y_N p_N u_N = (1 / S.lam) *
      ((2 * Real.sqrt 2 / S.αLB * S.stateResidualNorm y_N u_N +
          (1 + Real.sqrt 2) / Real.sqrt S.αLB * S.initErrorNorm y₀ y_N) *
          S.adjointResidualNorm y_d y_N p_N +
        (S.cD ^ 2 * S.σ₁ / S.αLB + S.σ₂ / 2) * S.initErrorNorm y₀ y_N ^ 2 +
        (S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 + S.σ₂ / (2 * S.αLB)) *
          S.stateResidualNorm y_N u_N ^ 2) := by rfl

theorem controlErrC2_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : 0 ≤ S.controlErrC2 y₀ y_d y_N p_N u_N := by
  have := S.hlam_pos.le; have := S.hαLB_pos.le; have := S.hC_D_nonneg; have := S.hσ₁_nonneg
  have := S.hσ₂_nonneg; have := S.stateResidualNorm_nonneg y_N u_N
  have := S.adjointResidualNorm_nonneg y_d y_N p_N; have := S.initErrorNorm_nonneg y₀ y_N
  rw [controlErrC2_def]; positivity

/-- A posteriori optimal control error bound `Δ_N^{u,*}(μ) = c₁ + √(c₁² + c₂)`. -/
def deltaControl (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.controlErrC1 y_d y_N p_N +
    Real.sqrt (S.controlErrC1 y_d y_N p_N ^ 2 + S.controlErrC2 y₀ y_d y_N p_N u_N)

theorem deltaControl_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaControl y₀ y_d y_N p_N u_N = S.controlErrC1 y_d y_N p_N +
      Real.sqrt (S.controlErrC1 y_d y_N p_N ^ 2 + S.controlErrC2 y₀ y_d y_N p_N u_N) := by rfl

theorem deltaControl_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : 0 ≤ S.deltaControl y₀ y_d y_N p_N u_N :=
  add_nonneg (S.controlErrC1_nonneg y_d y_N p_N) (Real.sqrt_nonneg _)

/-- Sharpened constant coefficient `c₂` when `R_0 = 0`, multiplying `R_y^2` by `1 / 2`. -/
def controlErrC2ZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / S.lam) *
    ((2 * Real.sqrt 2 / S.αLB * S.stateResidualNorm y_N u_N) * S.adjointResidualNorm y_d y_N p_N +
      (1 / 2) * (S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 + S.σ₂ / (2 * S.αLB)) *
        S.stateResidualNorm y_N u_N ^ 2)

theorem controlErrC2ZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.controlErrC2ZeroInit y_d y_N p_N u_N = (1 / S.lam) *
      ((2 * Real.sqrt 2 / S.αLB * S.stateResidualNorm y_N u_N) * S.adjointResidualNorm y_d y_N p_N +
        (1 / 2) * (S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 + S.σ₂ / (2 * S.αLB)) *
          S.stateResidualNorm y_N u_N ^ 2) := by rfl

theorem controlErrC2ZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : 0 ≤ S.controlErrC2ZeroInit y_d y_N p_N u_N := by
  have := S.hlam_pos.le; have := S.hαLB_pos.le; have := S.hC_D_nonneg; have := S.hσ₁_nonneg
  have := S.hσ₂_nonneg; have := S.stateResidualNorm_nonneg y_N u_N
  have := S.adjointResidualNorm_nonneg y_d y_N p_N; rw [controlErrC2ZeroInit_def]; positivity

/-- Sharpened optimal control error bound when `R_0 = 0`. -/
def deltaControlZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.controlErrC1 y_d y_N p_N +
    Real.sqrt (S.controlErrC1 y_d y_N p_N ^ 2 + S.controlErrC2ZeroInit y_d y_N p_N u_N)

theorem deltaControlZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaControlZeroInit y_d y_N p_N u_N = S.controlErrC1 y_d y_N p_N +
      Real.sqrt (S.controlErrC1 y_d y_N p_N ^ 2 + S.controlErrC2ZeroInit y_d y_N p_N u_N) := by rfl

theorem deltaControlZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : 0 ≤ S.deltaControlZeroInit y_d y_N p_N u_N :=
  add_nonneg (S.controlErrC1_nonneg y_d y_N p_N) (Real.sqrt_nonneg _)

private lemma controlError_energy_master_ineq (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) :
    S.lam * controlNormSq S.τ (u - u_N) +
      S.τ * S.σ₁ * ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) +
      S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)) ≤
      S.adjointResidualNorm y_d y_N p_N *
          ((Real.sqrt 2 / S.αLB) * S.stateResidualNorm y_N u_N +
            (Real.sqrt 2 / S.αLB) * Real.sqrt S.controlDualNormSq * controlNorm S.τ (u - u_N) +
            S.initErrorNorm y₀ y_N / Real.sqrt S.αLB) +
        S.stateResidualNorm y_N u_N *
          ((Real.sqrt 2 / S.αLB) * S.adjointResidualNorm y_d y_N p_N +
            Real.sqrt (2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2) * Real.sqrt (S.σ₁ * S.τ *
              ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ)) +
            Real.sqrt (S.σ₂ / S.αLB) * Real.sqrt (S.σ₂ * S.obsInner
              (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)))) +
        S.initErrorNorm y₀ y_N *
          (Real.sqrt (2 / S.αLB) * S.adjointResidualNorm y_d y_N p_N +
            Real.sqrt (2 * S.cD ^ 2 * S.σ₁ / S.αLB) * Real.sqrt (S.σ₁ * S.τ *
              ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ)) +
            Real.sqrt S.σ₂ * Real.sqrt (S.σ₂ * S.obsInner
              (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)))) := by
  have hτ := S.hτ_pos.le; have hα := S.hαLB_pos; have hσ₁ := S.hσ₁_nonneg; have hσ₂ := S.hσ₂_nonneg
  have hCD := S.hC_D_nonneg; have hdn := S.controlDualNormSq_nonneg
  have hvi := S.control_variational_error_nonpos ht.2.2 hu_N
  rw [controlInner_sub_left, controlInner_smul_left, controlInner_self,
    S.controlInner_controlAdjoint] at hvi
  simp only [Pi.sub_apply] at hvi
  have hterm : ∀ k : Fin K,
      ((if hk : k.val + 1 < K then
          S.mass (y k.succ - y_N k.succ) ((p k - p_N k) - (p ⟨k.val + 1, hk⟩ - p_N ⟨k.val + 1, hk⟩))
        else S.mass (y k.succ - y_N k.succ) (p k - p_N k)) -
          S.mass ((y k.succ - y_N k.succ) - (y k.castSucc - y_N k.castSucc)) (p k - p_N k)) +
        S.τ * S.controlForm (u k - u_N k) (p k - p_N k) +
        S.τ * S.σ₁ * S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) +
        (if k.val + 1 < K then 0 else S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
          (y (Fin.last K) - y_N (Fin.last K))) =
        S.τ * S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) -
          S.τ * S.stateResidual y_N u_N k (p k - p_N k) := by
    intro k
    have hs := S.stateResidual_error_eq (y_N := y_N) (u_N := u_N) ht.1 k (p k - p_N k)
    by_cases hk : k.val + 1 < K
    · have ha := S.adjointResidual_error_eq (y_N := y_N) (p_N := p_N) ht.2.1 hk
        (y k.succ - y_N k.succ)
      simp only [hk, ↓reduceDIte, ↓reduceIte, add_zero]; linarith
    · have hk_eq : k = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hk_eq
      have ha := S.adjointResidual_final_error_eq (y_N := y_N) (p_N := p_N) ht.2.1
        (y (Fin.last K) - y_N (Fin.last K))
      rw [lastStep_succ hK] at hs
      simp only [not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte, lastStep_succ]; linarith
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have htel : ∑ k : Fin K, ((if hk : k.val + 1 < K then
      S.mass (y k.succ - y_N k.succ) ((p k - p_N k) - (p ⟨k.val + 1, hk⟩ - p_N ⟨k.val + 1, hk⟩))
      else S.mass (y k.succ - y_N k.succ) (p k - p_N k)) -
      S.mass ((y k.succ - y_N k.succ) - (y k.castSucc - y_N k.castSucc)) (p k - p_N k)) =
      S.mass (y 0 - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) := by
    have hsbp := S.sum_mass_diff_eq hK (y - y_N) (p - p_N)
    simp only [Pi.sub_apply] at hsbp; rw [Finset.sum_sub_distrib]; linarith
  have hlast := sum_filter_ite_last hK ⟨0, hK⟩
    (S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K)))
  rw [filter_zero_le hK] at hlast
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htel,
    ← Finset.mul_sum, ← Finset.mul_sum, hlast, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ht.1.1] at hsum
  set obsS := ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ)
  set obsE := S.obsInner (y (Fin.last K) - y_N (Fin.last K)) (y (Fin.last K) - y_N (Fin.last K))
  have hR_y := S.stateResidualNorm_nonneg y_N u_N
  have hR_p := S.adjointResidualNorm_nonneg y_d y_N p_N
  have hR_0 := S.initErrorNorm_nonneg y₀ y_N; have hE_u := controlNorm_nonneg S.τ (u - u_N)
  have hcs1 : S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) ≤
      S.adjointResidualNorm y_d y_N p_N *
        Real.sqrt (S.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2) :=
    (le_abs_self _).trans
      (abs_tau_sum_strongDual_le hτ (S.adjointResidual y_d y_N p_N) fun k ↦ y k.succ - y_N k.succ)
  have hcs2 : -S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k) ≤
      S.stateResidualNorm y_N u_N * Real.sqrt (S.τ * ∑ k : Fin K, ‖(p - p_N) k‖ ^ 2) := by
    rw [stateResidualNorm_def, neg_mul]
    exact (neg_le_abs _).trans (abs_tau_sum_strongDual_le hτ (S.stateResidual y_N u_N) (p - p_N))
  have hcs3 : -S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) ≤
      S.initErrorNorm y₀ y_N * S.adjointEnergyNorm (p - p_N) ⟨0, hK⟩ :=
    ((neg_le_abs _).trans (S.abs_mass_le _ _)).trans
      (mul_le_mul_of_nonneg_left (S.norm_embed_le_adjointEnergyNorm hK (p - p_N)) (norm_nonneg _))
  have hobs_sum_nn : 0 ≤ obsS := Finset.sum_nonneg fun _ _ ↦ S.obsInner_self_nonneg _
  have hobs_last_nn : 0 ≤ obsE := S.obsInner_self_nonneg _
  have hry_nn : 0 ≤ S.τ * ∑ k : Fin K, ‖S.stateResidual y_N u_N k‖ ^ 2 :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrp_nn : 0 ≤ S.τ * ∑ k : Fin K, ‖S.adjointResidual y_d y_N p_N k‖ ^ 2 :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hys_nn : 0 ≤ S.σ₁ * S.τ * obsS := mul_nonneg (mul_nonneg hσ₁ hτ) hobs_sum_nn
  have hye_nn : 0 ≤ S.σ₂ * obsE := mul_nonneg hσ₂ hobs_last_nn
  have hI : Real.sqrt (S.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2) ≤
      (Real.sqrt 2 / S.αLB) * S.stateResidualNorm y_N u_N +
        (Real.sqrt 2 / S.αLB) * Real.sqrt S.controlDualNormSq * controlNorm S.τ (u - u_N) +
        S.initErrorNorm y₀ y_N / Real.sqrt S.αLB := by
    have hs : S.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2 ≤
        (2 / S.αLB ^ 2) * S.stateResidualNorm y_N u_N ^ 2 +
          (2 / S.αLB ^ 2 * S.controlDualNormSq) * controlNorm S.τ (u - u_N) ^ 2 +
          (1 / S.αLB) * S.initErrorNorm y₀ y_N ^ 2 :=
      (S.sum_norm_sq_state_error_le (y_N := y_N) (u_N := u_N) ht.1).trans_eq <| by
        rw [stateResidualNorm_def, Real.sq_sqrt hry_nn, controlNorm_sq hτ,
          S.mass_self, initErrorNorm_def]; ring
    exact (sqrt_le_three_scaled (by positivity) (by positivity) (by positivity) hR_y hE_u hR_0 hs
      ).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two,
        Real.sqrt_sq hα.le, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div])
  have hII : Real.sqrt (S.τ * ∑ k : Fin K, ‖(p - p_N) k‖ ^ 2) ≤
      (Real.sqrt 2 / S.αLB) * S.adjointResidualNorm y_d y_N p_N +
        Real.sqrt (2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2) * Real.sqrt (S.σ₁ * S.τ * obsS) +
        Real.sqrt (S.σ₂ / S.αLB) * Real.sqrt (S.σ₂ * obsE) := by
    have hs : S.τ * ∑ k : Fin K, ‖(p - p_N) k‖ ^ 2 ≤
        (2 / S.αLB ^ 2) * S.adjointResidualNorm y_d y_N p_N ^ 2 +
          (2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2) * Real.sqrt (S.σ₁ * S.τ * obsS) ^ 2 +
          (S.σ₂ / S.αLB) * Real.sqrt (S.σ₂ * obsE) ^ 2 := by
      simp only [Pi.sub_apply]
      exact (S.sum_norm_sq_adjoint_error_le hK (y_N := y_N) (p_N := p_N) ht.2.1).trans_eq <| by
        rw [adjointResidualNorm_def, Real.sq_sqrt hrp_nn, Real.sq_sqrt hys_nn,
          Real.sq_sqrt hye_nn]; ring
    exact (sqrt_le_three_scaled (by positivity) (by positivity) (by positivity) hR_p
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs).trans_eq
      (by rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hα.le])
  have hIII : S.adjointEnergyNorm (p - p_N) ⟨0, hK⟩ ≤
      Real.sqrt (2 / S.αLB) * S.adjointResidualNorm y_d y_N p_N +
        Real.sqrt (2 * S.cD ^ 2 * S.σ₁ / S.αLB) * Real.sqrt (S.σ₁ * S.τ * obsS) +
        Real.sqrt S.σ₂ * Real.sqrt (S.σ₂ * obsE) := by
    rw [adjointEnergyNorm_def]
    have hs : S.adjointEnergyNormSq (p - p_N) ⟨0, hK⟩ ≤
        (2 / S.αLB) * S.adjointResidualNorm y_d y_N p_N ^ 2 +
          (2 * S.cD ^ 2 * S.σ₁ / S.αLB) * Real.sqrt (S.σ₁ * S.τ * obsS) ^ 2 +
          S.σ₂ * Real.sqrt (S.σ₂ * obsE) ^ 2 :=
      (S.adjointEnergyNormSq_error_zero_le hK (y_N := y_N) (p_N := p_N) ht.2.1).trans_eq <| by
        rw [adjointResidualNorm_def, Real.sq_sqrt hrp_nn, Real.sq_sqrt hys_nn,
          Real.sq_sqrt hye_nn]; ring
    exact sqrt_le_three_scaled (by positivity) (by positivity) hσ₂ hR_p (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hs
  linarith [mul_le_mul_of_nonneg_left hI hR_p, mul_le_mul_of_nonneg_left hII hR_y,
    mul_le_mul_of_nonneg_left hIII hR_0]

private lemma div_lam_quad_solve (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    {x c₂ : ℝ} (h : S.lam * x ^ 2 ≤ (Real.sqrt 2 / S.αLB) * Real.sqrt S.controlDualNormSq *
      S.adjointResidualNorm y_d y_N p_N * x + S.lam * c₂) :
    x ≤ S.controlErrC1 y_d y_N p_N + Real.sqrt (S.controlErrC1 y_d y_N p_N ^ 2 + c₂) := by
  have hlam := S.hlam_pos
  have hc1 : (Real.sqrt 2 / S.αLB) * Real.sqrt S.controlDualNormSq *
        S.adjointResidualNorm y_d y_N p_N * x * S.lam⁻¹ = 2 * S.controlErrC1 y_d y_N p_N * x := by
    rw [controlErrC1_def]
    have hs2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hαne := S.hαLB_pos.ne'
    have hlne := hlam.ne'
    field_simp [hs2ne, hαne, hlne]
    rw [Real.sq_sqrt zero_le_two]; ring
  have hdiv := mul_le_mul_of_nonneg_right h (inv_pos.mpr hlam).le
  have h1 : S.lam * x ^ 2 * S.lam⁻¹ = x ^ 2 := by field_simp [hlam.ne']
  have h2 : S.lam * c₂ * S.lam⁻¹ = c₂ := by field_simp [hlam.ne']
  linarith [Real.le_sqrt_of_sq_le (show (x - S.controlErrC1 y_d y_N p_N) ^ 2 ≤
    S.controlErrC1 y_d y_N p_N ^ 2 + c₂ by linarith)]

/-- **Optimal control a posteriori error bound** (`prop:OptControlErrBound`):
`‖u* - u_N*‖_U ≤ Δ_N^{u,*}(μ)`. -/
theorem controlError_le_deltaControl (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) :
    controlNorm S.τ (u - u_N) ≤ S.deltaControl y₀ y_d y_N p_N u_N := by
  have hτ := S.hτ_pos.le; have hα := S.hαLB_pos; have hlam := S.hlam_pos
  have hCD := S.hC_D_nonneg; have hσ₁ := S.hσ₁_nonneg; have hσ₂ := S.hσ₂_nonneg
  have hobs_sum_nn : 0 ≤ ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) :=
    Finset.sum_nonneg fun _ _ ↦ S.obsInner_self_nonneg _
  have hobs_last_nn := S.obsInner_self_nonneg (y (Fin.last K) - y_N (Fin.last K))
  have hm := S.controlError_energy_master_ineq hK y_N p_N u_N ht hu_N
  rw [← controlNorm_sq hτ (u - u_N)] at hm; simp only [mul_add] at hm
  set Y_sum := Real.sqrt (S.σ₁ * S.τ *
    ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ))
  set Y_end := Real.sqrt (S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
    (y (Fin.last K) - y_N (Fin.last K)))
  have hy1 := sqrt_mul_le_sq_add_half (c := 2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2)
    (r := S.stateResidualNorm y_N u_N) (y := Y_sum) (by positivity)
  have hy2 := sqrt_mul_le_sq_add_half (c := S.σ₂ / S.αLB)
    (r := S.stateResidualNorm y_N u_N) (y := Y_end) (by positivity)
  have hy3 := sqrt_mul_le_sq_add_half (c := 2 * S.cD ^ 2 * S.σ₁ / S.αLB)
    (r := S.initErrorNorm y₀ y_N) (y := Y_sum) (by positivity)
  have hy4 := sqrt_mul_le_sq_add_half (c := S.σ₂) (r := S.initErrorNorm y₀ y_N) (y := Y_end) hσ₂
  have hys : Y_sum ^ 2 = S.τ * S.σ₁ *
      ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hye : Y_end ^ 2 = S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
      (y (Fin.last K) - y_N (Fin.last K)) := Real.sq_sqrt (by positivity)
  have hsplit : (Real.sqrt 2 / S.αLB) * Real.sqrt S.controlDualNormSq *
        S.adjointResidualNorm y_d y_N p_N * controlNorm S.τ (u - u_N) +
      S.lam * S.controlErrC2 y₀ y_d y_N p_N u_N + Y_sum ^ 2 + Y_end ^ 2 =
      S.adjointResidualNorm y_d y_N p_N * (Real.sqrt 2 / S.αLB * S.stateResidualNorm y_N u_N) +
        S.adjointResidualNorm y_d y_N p_N *
          (Real.sqrt 2 / S.αLB * Real.sqrt S.controlDualNormSq * controlNorm S.τ (u - u_N)) +
        S.adjointResidualNorm y_d y_N p_N * (S.initErrorNorm y₀ y_N / Real.sqrt S.αLB) +
      (S.stateResidualNorm y_N u_N * (Real.sqrt 2 / S.αLB * S.adjointResidualNorm y_d y_N p_N) +
        ((2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 / 2 * S.stateResidualNorm y_N u_N ^ 2 +
            1 / 2 * Y_sum ^ 2) +
          (S.σ₂ / S.αLB / 2 * S.stateResidualNorm y_N u_N ^ 2 + 1 / 2 * Y_end ^ 2))) +
      (S.initErrorNorm y₀ y_N * (Real.sqrt (2 / S.αLB) * S.adjointResidualNorm y_d y_N p_N) +
        ((2 * S.cD ^ 2 * S.σ₁ / S.αLB / 2 * S.initErrorNorm y₀ y_N ^ 2 + 1 / 2 * Y_sum ^ 2) +
          (S.σ₂ / 2 * S.initErrorNorm y₀ y_N ^ 2 + 1 / 2 * Y_end ^ 2))) := by
    rw [controlErrC2_def, Real.sqrt_div zero_le_two]; field_simp [hlam.ne']; ring
  rw [deltaControl_def]
  exact S.div_lam_quad_solve y_d y_N p_N (by linarith [hm, hy1, hy2, hy3, hy4, hsplit, hys, hye])

/-- Sharpened optimal control error bound when `S.embed (y₀ - y_N 0) = 0`. -/
theorem controlError_le_deltaControlZeroInit (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) (hinit : S.embed (y₀ - y_N 0) = 0) :
    controlNorm S.τ (u - u_N) ≤ S.deltaControlZeroInit y_d y_N p_N u_N := by
  have hτ := S.hτ_pos.le; have hα := S.hαLB_pos; have hlam := S.hlam_pos
  have hCD := S.hC_D_nonneg; have hσ₁ := S.hσ₁_nonneg; have hσ₂ := S.hσ₂_nonneg
  have hR0 : S.initErrorNorm y₀ y_N = 0 := by rw [initErrorNorm_def, hinit, norm_zero]
  have hobs_sum_nn : 0 ≤ ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) :=
    Finset.sum_nonneg fun _ _ ↦ S.obsInner_self_nonneg _
  have hobs_last_nn := S.obsInner_self_nonneg (y (Fin.last K) - y_N (Fin.last K))
  have hm := S.controlError_energy_master_ineq hK y_N p_N u_N ht hu_N
  rw [← controlNorm_sq hτ (u - u_N), hR0] at hm
  simp only [mul_add, zero_div, add_zero, zero_mul] at hm
  set Y_sum := Real.sqrt (S.σ₁ * S.τ *
    ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ))
  set Y_end := Real.sqrt (S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
    (y (Fin.last K) - y_N (Fin.last K)))
  have hy1 := sqrt_mul_le_half_sq_add (c := 2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2)
    (r := S.stateResidualNorm y_N u_N) (y := Y_sum) (by positivity)
  have hy2 := sqrt_mul_le_half_sq_add (c := S.σ₂ / S.αLB)
    (r := S.stateResidualNorm y_N u_N) (y := Y_end) (by positivity)
  have hys : Y_sum ^ 2 = S.τ * S.σ₁ *
      ∑ k : Fin K, S.obsInner (y k.succ - y_N k.succ) (y k.succ - y_N k.succ) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hye : Y_end ^ 2 = S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K))
      (y (Fin.last K) - y_N (Fin.last K)) := Real.sq_sqrt (by positivity)
  have hsplit : (Real.sqrt 2 / S.αLB) * Real.sqrt S.controlDualNormSq *
        S.adjointResidualNorm y_d y_N p_N * controlNorm S.τ (u - u_N) +
      S.lam * S.controlErrC2ZeroInit y_d y_N p_N u_N + Y_sum ^ 2 + Y_end ^ 2 =
      S.adjointResidualNorm y_d y_N p_N * (Real.sqrt 2 / S.αLB * S.stateResidualNorm y_N u_N) +
        S.adjointResidualNorm y_d y_N p_N *
          (Real.sqrt 2 / S.αLB * Real.sqrt S.controlDualNormSq * controlNorm S.τ (u - u_N)) +
      (S.stateResidualNorm y_N u_N * (Real.sqrt 2 / S.αLB * S.adjointResidualNorm y_d y_N p_N) +
        ((2 * S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 / 4) * S.stateResidualNorm y_N u_N ^ 2 + Y_sum ^ 2) +
        ((S.σ₂ / S.αLB / 4) * S.stateResidualNorm y_N u_N ^ 2 + Y_end ^ 2)) := by
    rw [controlErrC2ZeroInit_def]; field_simp [hlam.ne']; ring
  rw [deltaControlZeroInit_def]
  exact S.div_lam_quad_solve y_d y_N p_N (by linarith [hm, hy1, hy2, hsplit, hys, hye])

/-- Zero-initial-error control bound when `y₀ ∈ Y_N`. -/
theorem controlError_le_deltaControlZeroInit_of_mem {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y_N)
    (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    controlNorm S.τ (u - u_N) ≤ S.deltaControlZeroInit y_d y_N p_N u_N :=
  S.controlError_le_deltaControlZeroInit hK ht ht_N.2.2
    (norm_eq_zero.mp (S.initErrorNorm_eq_zero_of_mem hy₀ ht_N.1))


end ParabolicOcp

end Papers.arxiv_2111_00597
