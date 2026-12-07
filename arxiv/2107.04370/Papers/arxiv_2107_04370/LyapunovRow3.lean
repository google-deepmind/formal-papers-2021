module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.LyapunovStep

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional Step Inequality for Lyapunov Row 2 (Lemma 9, `\label{mainl}`)

Formalizes the third row-wise conditional expectation bound in Appendix A (`\label{ap1}`, `(40)`,
`(42)`, `\label{c3}`) of Chen, Huang, He, Dey, and Shi (`arXiv:2107.04370v2`):

* `Papers.«arxiv-2107.04370».sdLyap_row2_cond`: third inequality (`(40)`, `(42)`) bounding
  `𝔼[‖ỹ_{k+1} - v ȳ_{k+1}‖_{C'}² | ℱ_k]` over the two consecutive noise draws `(ξ_k, ξ_{k+1})`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370
private lemma integrable_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]


/-! ### 3. Row 2 Conditional Step Inequality (`(40)`, `(42)`, `\label{c3}`) -/

section Row2

private lemma inducedMatNorm_neg_smul {ι : Type*} {p : ℕ} {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) {c : ℝ} (hc : 0 ≤ c) (Z : ι → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν (-(c • Z)) = c * inducedMatNorm ν Z := by
  rw [inducedMatNorm_def, inducedMatNorm_def]
  have hcol (r : Fin p) :
      ν (fun i ↦ ((-(c • Z)) i).ofLp r) = c * ν (fun i ↦ (Z i).ofLp r) := by
    have hvec : (fun i ↦ ((-(c • Z)) i).ofLp r) = -(c • fun i ↦ (Z i).ofLp r) := by
      ext i; simp
    rw [hvec, hν.neg, hν.smul, abs_of_nonneg hc]
  simp_rw [hcol, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma sdLyap_row2_pair_pointwise {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    (u : Fin n → ℝ) {v : Fin n ⊕ Fin n → ℝ}
    (hvC : ∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a)
    (hvSum : ∑ a : Fin n ⊕ Fin n, v a = n)
    (η : ℝ) (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (normR' : (Fin n → ℝ) → ℝ)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    {σ_C δ_C2 : ℝ} (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1) (hδC2 : 1 ≤ δ_C2)
    (hcontrC : ∀ y : Fin n ⊕ Fin n → ℝ,
      normC' ((stateDecompMatrix Ctilde α β -
        (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * normC' y)
    (hC2_up : ∀ y : Fin n ⊕ Fin n → ℝ, normC' y ≤ δ_C2 * l2VecNorm y)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) (w₀ w₁ : StepVec n p) :
    let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
      (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))
    let κ_C : ℝ := 2 * δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 / (1 - σ_C ^ 2)
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
    let ξ₁ := Function.update ξ_past k w₀
    let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1
    sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update ξ₁ (k + 1) w₁) (k + 1) 2 ≤
      ((1 + σ_C ^ 2) / 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₁ k 2 +
      κ_C * ((∑ i : Fin n, ‖w₁ i - w₀ i‖ ^ 2) +
        (∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2)) := by
  dsimp only
  have hσC_sq_lt1 : σ_C ^ 2 < 1 := by nlinarith
  have h1mσC : 0 < 1 - σ_C ^ 2 := sub_pos.mpr hσC_sq_lt1
  let P_C := stateDecompMatrix Ctilde α β -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))
  have hop_PC : inducedOpNorm normC' P_C ≤ σ_C :=
    inducedOpNorm₂_le hnormC' hnormC' P_C fun y hy ↦
      (hcontrC y).trans (mul_le_of_le_one_right hσC0 hy)
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  let κ_C : ℝ := 2 * δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 / (1 - σ_C ^ 2)
  let ξ₁ := Function.update ξ_past k w₀
  let ξ₂ := Function.update ξ₁ (k + 1) w₁
  have hxk_eq : (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₂ k).1 = xk :=
    congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      fun t ht ↦ by
        have ht1 : t ≠ k + 1 := by omega
        have ht0 : t ≠ k := by omega
        simp [ξ₂, ξ₁, ht1, ht0])
  have hxk1_eq : (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₂ (k + 1)).1 =
      (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1 :=
    congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      fun t ht ↦ by dsimp only [ξ₂]; exact Function.update_of_ne ht.ne w₁ ξ₁)
  have hyt_eq : gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₂ k =
      gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ k :=
    gradDiffTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      fun t ht ↦ by
        dsimp only [ξ₂]
        exact Function.update_of_ne (by omega : t ≠ k + 1) w₁ ξ₁
  have hξ2_k : ξ₂ k = w₀ := by simp [ξ₂, ξ₁]
  have hξ2_k1 : ξ₂ (k + 1) = w₁ := Function.update_self (k + 1) w₁ ξ₁
  have hrec := gradTrackErrorY_step_eq (R := R) hC hvC hvSum g η x₀ y₀α y₀β ξ₂ k
  simp only [sdLyapVec_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hrec, hyt_eq, hxk_eq, hxk1_eq, hξ2_k, hξ2_k1]
  set yt₁ := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ k
  set xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1
  set ΔF := stackedPerturbedGrad g xk1 w₁ - stackedPerturbedGrad g xk w₀
  have hΔF_sq : (inducedMatNorm l2VecNorm ΔF) ^ 2 =
      (∑ i : Fin n, ‖w₁ i - w₀ i‖ ^ 2) + (∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2) := by
    rw [inducedMatNorm_sq]
    simp_rw [l2VecNorm_sq, Fintype.sum_sum_type]
    rw [Finset.sum_add_distrib]
    simp only [ΔF, Pi.sub_apply, stackedPerturbedGrad_def, Sum.elim_inl, Sum.elim_inr,
      WithLp.ofLp_sub, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    congr 1 <;> rw [Finset.sum_comm]
  have hQ_bd : (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 ≤
      δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 * (inducedMatNorm l2VecNorm ΔF) ^ 2 := by
    have h1 := (norm_eqv_le_const_mul_l2 hnormC' (zero_le_one.trans hδC2) hC2_up
        (matAct Q_C ΔF)).trans
      (mul_le_mul_of_nonneg_left (inducedMatNorm_matAct_le IsVectorNorm.l2VecNorm Q_C ΔF)
        (zero_le_one.trans hδC2))
    have h2 : (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 ≤
        (δ_C2 * (inducedOpNorm l2VecNorm Q_C * inducedMatNorm l2VecNorm ΔF)) ^ 2 := by
      have : 0 ≤ δ_C2 * (inducedOpNorm l2VecNorm Q_C * inducedMatNorm l2VecNorm ΔF) := by
        have := inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm Q_C
        have := inducedMatNorm_nonneg l2VecNorm ΔF
        positivity
      nlinarith [inducedMatNorm_nonneg normC' (matAct Q_C ΔF)]
    calc
      (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 ≤
          (δ_C2 * (inducedOpNorm l2VecNorm Q_C * inducedMatNorm l2VecNorm ΔF)) ^ 2 := h2
      _ = δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 * (inducedMatNorm l2VecNorm ΔF) ^ 2 := by
          ring
  by_cases hσ0 : σ_C = 0
  · have hop0 : inducedOpNorm normC' P_C = 0 :=
      le_antisymm (hσ0 ▸ hop_PC) (inducedOpNorm₂_nonneg hnormC' hnormC' P_C)
    have hP0 : inducedMatNorm normC'
        (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) = 0 := by
      have hle := inducedMatNorm_matAct_le hnormC' P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)
      rw [hop0, zero_mul] at hle
      exact le_antisymm hle (inducedMatNorm_nonneg _ _)
    have htri : (inducedMatNorm normC'
        (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁) + matAct Q_C ΔF)) ^ 2 ≤
        2 * (inducedMatNorm normC' (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 +
        2 * (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 := by
      have h := inducedMatNorm_add_sq_le hnormC'
        (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) (matAct Q_C ΔF)
        (by norm_num : (1 : ℝ) < 2)
      norm_num at h; exact h
    rw [hP0, zero_pow two_ne_zero, mul_zero, zero_add] at htri
    have hcoef0 : 2 ≤ 2 / (1 - σ_C ^ 2) := by simp [hσ0]
    have hnonneg_y : 0 ≤ ((1 + σ_C ^ 2) / 2) *
        (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 := by positivity
    calc
      (inducedMatNorm normC'
          (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁) + matAct Q_C ΔF)) ^ 2 ≤
        2 * (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 := htri
      _ ≤ 2 * (δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 *
            (inducedMatNorm l2VecNorm ΔF) ^ 2) := by gcongr
      _ = (2 * δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 / (1 - σ_C ^ 2)) *
            (inducedMatNorm l2VecNorm ΔF) ^ 2 := by simp [hσ0]; ring
      _ ≤ ((1 + σ_C ^ 2) / 2) *
            (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 +
          κ_C * ((∑ i : Fin n, ‖w₁ i - w₀ i‖ ^ 2) +
            (∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2)) := by
          rw [← hΔF_sq]; dsimp [κ_C]; linarith
  · have hσC_pos : 0 < σ_C := lt_of_le_of_ne hσC0 (Ne.symm hσ0)
    have hτ3 : 1 < (1 + σ_C ^ 2) / (2 * σ_C ^ 2) := by
      rw [one_lt_div (by positivity)]; linarith
    have htri := inducedMatNorm_add_sq_le hnormC'
      (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) (matAct Q_C ΔF) hτ3
    have hterm1 : ((1 + σ_C ^ 2) / (2 * σ_C ^ 2)) *
        (inducedMatNorm normC' (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 ≤
        ((1 + σ_C ^ 2) / 2) *
          (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 := by
      have h1 := (inducedMatNorm_matAct_le hnormC' P_C
        (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)).trans
        (mul_le_mul_of_nonneg_right hop_PC (inducedMatNorm_nonneg _ _))
      have hsq : (inducedMatNorm normC'
          (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 ≤
          σ_C ^ 2 * (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 := by
        nlinarith [inducedMatNorm_nonneg normC'
            (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)),
          inducedMatNorm_nonneg normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)]
      calc
        ((1 + σ_C ^ 2) / (2 * σ_C ^ 2)) *
            (inducedMatNorm normC' (matAct P_C (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 ≤
          ((1 + σ_C ^ 2) / (2 * σ_C ^ 2)) *
            (σ_C ^ 2 * (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2) := by
          gcongr
        _ = ((1 + σ_C ^ 2) / 2) *
              (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 := by
            field_simp [hσC_pos.ne']
    have hratio : ((1 + σ_C ^ 2) / (2 * σ_C ^ 2)) / ((1 + σ_C ^ 2) / (2 * σ_C ^ 2) - 1) =
        (1 + σ_C ^ 2) / (1 - σ_C ^ 2) := by
      have hsub : (1 + σ_C ^ 2) / (2 * σ_C ^ 2) - 1 = (1 - σ_C ^ 2) / (2 * σ_C ^ 2) := by
        field_simp [hσC_pos.ne']; ring
      rw [hsub, div_div_div_cancel_right₀ (by positivity : 2 * σ_C ^ 2 ≠ 0)]
    have hratio_le : (1 + σ_C ^ 2) / (1 - σ_C ^ 2) ≤ 2 / (1 - σ_C ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) h1mσC.le
    rw [hratio] at htri
    have hterm2 : (2 / (1 - σ_C ^ 2)) * (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 ≤
        κ_C * (inducedMatNorm l2VecNorm ΔF) ^ 2 := by
      calc
        (2 / (1 - σ_C ^ 2)) * (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 ≤
          (2 / (1 - σ_C ^ 2)) * (δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 *
            (inducedMatNorm l2VecNorm ΔF) ^ 2) := by gcongr
        _ = κ_C * (inducedMatNorm l2VecNorm ΔF) ^ 2 := by dsimp [κ_C]; ring
    have hstep_r : ((1 + σ_C ^ 2) / (1 - σ_C ^ 2)) *
        (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 ≤
        (2 / (1 - σ_C ^ 2)) * (inducedMatNorm normC' (matAct Q_C ΔF)) ^ 2 := by gcongr
    rw [← hΔF_sq]
    linarith

private lemma sdLyap_row2_grad_diff_bd {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hR : R ∈ Matrix.rowStochastic ℝ (Fin n))
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {η : ℝ} (hη0 : 0 < η)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hC'_low : ∀ y, l2VecNorm y ≤ normC' y)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) (w₀ : StepVec n p) :
    let RT := R * stateProjMatrix n
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
    let ξ₁ := Function.update ξ_past k w₀
    let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1
    let yt₁ := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ k
    ∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2 ≤
      3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      3 * L ^ 2 * η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₁ k 2 +
      3 * L ^ 2 * η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 *
        ‖avgGradTrack yt₁‖ ^ 2 := by
  dsimp only
  let RT := R * stateProjMatrix n
  let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  let xbar := weightedAvgX u xk
  let ξ₁ := Function.update ξ_past k w₀
  let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1
  let yt₁ := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ k
  have hxk_ξ1 : (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ k).1 = xk :=
    congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      fun t ht ↦ Function.update_of_ne ht.ne w₀ ξ_past)
  have hlip : ∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2 ≤
      L ^ 2 * (inducedMatNorm l2VecNorm (fun i ↦ xk1 i - xk i)) ^ 2 := by
    rw [inducedMatNorm_l2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hCost.norm_grad_sub_le i (xk1 i) (xk i)
    nlinarith [norm_nonneg (g i (xk1 i) - g i (xk i)), hCost.2.1, norm_nonneg (xk1 i - xk i)]
  let U₁ := matAct (R - 1) (fun i ↦ xk i - xbar)
  let U₂ := -(η • matAct RT (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))
  let U₃ := -(η • matAct RT (fun a ↦ v a • avgGradTrack yt₁))
  have hsplit_dx : (fun i : Fin n ↦ xk1 i - xk i) = U₁ + U₂ + U₃ := by
    have hstep := trajX_succ_gradDiff (R := R) (Ctilde := Ctilde) (α := α) (β := β)
      g η x₀ y₀α y₀β ξ₁ k
    have hstep' : xk1 = matAct R (xk - η • matAct (stateProjMatrix n) yt₁) := by
      simpa only [xk1, yt₁, hxk_ξ1] using hstep
    have hR_const : matAct R (fun _ : Fin n ↦ xbar) = fun _ : Fin n ↦ xbar := by
      ext i; simp only [matAct_apply, ← Finset.sum_smul,
        Matrix.sum_row_of_mem_rowStochastic hR i, one_smul]
    have hU1_eq : U₁ = matAct R xk - xk := by
      dsimp only [U₁]
      rw [sub_matAct, matAct_one]
      change matAct R (xk - fun _ : Fin n ↦ xbar) - (xk - fun _ : Fin n ↦ xbar) =
        matAct R xk - xk
      rw [matAct_sub, hR_const]
      ext i; simp only [Pi.sub_apply]; abel
    have hU23_eq : U₂ + U₃ = -(η • matAct R (matAct (stateProjMatrix n) yt₁)) := by
      dsimp only [U₂, U₃, RT]
      rw [← neg_add, ← smul_add, ← matAct_add, ← matAct_mul]
      rw [show (fun a ↦ yt₁ a - v a • avgGradTrack yt₁) + (fun a ↦ v a • avgGradTrack yt₁) =
        yt₁ from funext fun a ↦ sub_add_cancel _ _]
    have hdx_eq : (fun i : Fin n ↦ xk1 i - xk i) =
        (matAct R xk - xk) + -(η • matAct R (matAct (stateProjMatrix n) yt₁)) := by
      rw [hstep', matAct_sub, matAct_smul]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; abel
    rw [hdx_eq, add_assoc, hU1_eq, hU23_eq]
  have h3norm := inducedMatNorm_add₃_sq_le_three IsVectorNorm.l2VecNorm U₁ U₂ U₃
  rw [← hsplit_dx] at h3norm
  have hU1_bd : (inducedMatNorm l2VecNorm U₁) ^ 2 ≤
      (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
        (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
    have h1 := (inducedMatNorm_matAct_le IsVectorNorm.l2VecNorm (R - 1)
        (fun i ↦ xk i - xbar)).trans
      (mul_le_mul_of_nonneg_left (norm_l2Vec_le_of_eqv hR'_low (fun i ↦ xk i - xbar))
        (inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm (R - 1)))
    have hsq : (inducedMatNorm l2VecNorm U₁) ^ 2 ≤
        (inducedOpNorm l2VecNorm (R - 1) * inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
      nlinarith [inducedMatNorm_nonneg l2VecNorm U₁,
        inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm (R - 1),
        inducedMatNorm_nonneg normR' (fun i ↦ xk i - xbar)]
    calc
      (inducedMatNorm l2VecNorm U₁) ^ 2 ≤
          (inducedOpNorm l2VecNorm (R - 1) *
            inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := hsq
      _ = (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
            (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by ring
  have hU2_bd : (inducedMatNorm l2VecNorm U₂) ^ 2 ≤
      η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
        (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 := by
    have hsm : inducedMatNorm l2VecNorm U₂ =
        η * inducedMatNorm l2VecNorm (matAct RT (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) :=
      inducedMatNorm_neg_smul IsVectorNorm.l2VecNorm hη0.le _
    have h1 := (inducedMatNorm_matAct_le₂ IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm RT
      (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)).trans
      (mul_le_mul_of_nonneg_left
        (norm_l2Vec_le_of_eqv hC'_low (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))
        (inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm RT))
    rw [hsm]
    have hsq : (η * inducedMatNorm l2VecNorm
          (matAct RT (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 ≤
        (η * (inducedOpNorm₂ l2VecNorm l2VecNorm RT *
          inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη0.le (inducedMatNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_left h1 hη0.le) 2
    calc
      (η * inducedMatNorm l2VecNorm (matAct RT (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 ≤
          (η * (inducedOpNorm₂ l2VecNorm l2VecNorm RT *
            inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁))) ^ 2 := hsq
      _ = η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
            (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2 := by ring
  have hU3_bd : (inducedMatNorm l2VecNorm U₃) ^ 2 ≤
      η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 *
        ‖avgGradTrack yt₁‖ ^ 2 := by
    have hsm : inducedMatNorm l2VecNorm U₃ =
        η * inducedMatNorm l2VecNorm (matAct RT (fun a ↦ v a • avgGradTrack yt₁)) :=
      inducedMatNorm_neg_smul IsVectorNorm.l2VecNorm hη0.le _
    have h1 := inducedMatNorm_matAct_le₂ IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm RT
      (fun a ↦ v a • avgGradTrack yt₁)
    rw [inducedMatNorm_rankOne_eq IsVectorNorm.l2VecNorm] at h1
    rw [hsm]
    have hsq : (η * inducedMatNorm l2VecNorm (matAct RT (fun a ↦ v a • avgGradTrack yt₁))) ^ 2 ≤
        (η * (inducedOpNorm₂ l2VecNorm l2VecNorm RT *
          (l2VecNorm v * ‖avgGradTrack yt₁‖))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη0.le (inducedMatNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_left h1 hη0.le) 2
    calc
      (η * inducedMatNorm l2VecNorm (matAct RT (fun a ↦ v a • avgGradTrack yt₁))) ^ 2 ≤
          (η * (inducedOpNorm₂ l2VecNorm l2VecNorm RT *
            (l2VecNorm v * ‖avgGradTrack yt₁‖))) ^ 2 := hsq
      _ = η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 *
            ‖avgGradTrack yt₁‖ ^ 2 := by ring
  have h3sum : (inducedMatNorm l2VecNorm (fun i ↦ xk1 i - xk i)) ^ 2 ≤
      3 * ((inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
        (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) +
      3 * (η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
        (inducedMatNorm normC' (fun a ↦ yt₁ a - v a • avgGradTrack yt₁)) ^ 2) +
      3 * (η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 *
        ‖avgGradTrack yt₁‖ ^ 2) :=
    h3norm.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hU1_bd (by norm_num))
      (mul_le_mul_of_nonneg_left hU2_bd (by norm_num)))
      (mul_le_mul_of_nonneg_left hU3_bd (by norm_num)))
  have hmul_L := hlip.trans (mul_le_mul_of_nonneg_left h3sum (sq_nonneg L))
  simp only [sdLyapVec_def, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  dsimp only [xk, ξ₁, yt₁, xbar] at hmul_L ⊢
  exact hmul_L.trans_eq (by ring)

private lemma sdLyap_row2_integrable_lhs {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) :
    let S := noiseStepMeasure (p := p) θ
    Integrable (fun w₀ : StepVec n p ↦
      ∫ w₁ : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (Function.update ξ_past k w₀) (k + 1) w₁) (k + 1) 2 ∂S) S := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  obtain ⟨hm, A_m, B_m, _, hBm, hbd⟩ := sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η
    x₀ y₀α y₀β hnormR' hnormC' u v (k + 1) 2
  let dom (w₀ : StepVec n p) : ℝ :=
    A_m + B_m * (2 * (p : ℝ) * θbar ^ 2 * (n : ℝ) +
      ∑ t ∈ Finset.range (k + 3), ∑ j : Fin n,
        ‖Function.update ξ_past k w₀ t j‖ ^ 2)
  have hdom_int : Integrable dom S := by
    refine (integrable_const A_m).add (((integrable_const _).add
      (integrable_finsetSum fun t _ ↦ integrable_finsetSum fun j _ ↦ ?_)).const_mul B_m)
    by_cases htk : t = k
    · subst htk; simpa using integrable_noiseStep_norm_sq hθ j
    · simp only [Function.update_of_ne htk]; exact integrable_const _
  have hmeas_int : Measurable (fun w₀ : StepVec n p ↦
      ∫ w₁ : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (Function.update ξ_past k w₀) (k + 1) w₁) (k + 1) 2 ∂S) := by
    have hpair_meas : Measurable (fun q : StepVec n p × StepVec n p ↦
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (Function.update ξ_past k q.1) (k + 1) q.2) (k + 1) 2) := by
      refine hm.comp (measurable_pi_iff.mpr fun t ↦ ?_)
      by_cases ht1 : t = k + 1
      · subst ht1; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne ht1]
        by_cases ht0 : t = k
        · subst ht0; simp only [Function.update_self]; exact measurable_fst
        · simp only [Function.update_of_ne ht0]; exact measurable_const
    exact hpair_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine hdom_int.mono' hmeas_int.aestronglyMeasurable (ae_of_all _ fun w₀ ↦ ?_)
  have hnn : 0 ≤ ∫ w₁ : StepVec n p,
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update (Function.update ξ_past k w₀) (k + 1) w₁) (k + 1) 2 ∂S :=
    integral_nonneg fun w₁ ↦ by
      rw [sdLyapVec_def]
      change 0 ≤ (inducedMatNorm normC' _) ^ 2
      positivity
  rw [Real.norm_of_nonneg hnn]
  let ξ₁ := Function.update ξ_past k w₀
  have hint_upd1 := integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
    u v hθ ξ₁ (k + 1) (k + 1) 2
  have hint_coord_w1 (t : ℕ) (j : Fin n) :
      Integrable (fun w₁ : StepVec n p ↦ ‖Function.update ξ₁ (k + 1) w₁ t j‖ ^ 2) S := by
    by_cases ht1 : t = k + 1
    · subst ht1; simpa using integrable_noiseStep_norm_sq hθ j
    · simp only [Function.update_of_ne ht1]; exact integrable_const _
  have hint_sum_w1 : Integrable (fun w₁ : StepVec n p ↦
      ∑ t ∈ Finset.range (k + 3), ∑ j : Fin n, ‖Function.update ξ₁ (k + 1) w₁ t j‖ ^ 2) S :=
    integrable_finsetSum fun t _ ↦ integrable_finsetSum fun j _ ↦ hint_coord_w1 t j
  refine (integral_mono hint_upd1 ((integrable_const A_m).add (hint_sum_w1.const_mul B_m))
    fun w₁ ↦ hbd _).trans ?_
  have hint_a := integral_add (integrable_const A_m) (hint_sum_w1.const_mul B_m)
  simp only [Pi.add_apply]
  rw [hint_a, integral_const_mul,
    integral_finsetSum fun t _ ↦ integrable_finsetSum fun j _ ↦ hint_coord_w1 t j]
  simp only [integral_const, probReal_univ, one_smul]
  have hsum_le : ∑ t ∈ Finset.range (k + 3), ∫ w₁ : StepVec n p,
      ∑ j : Fin n, ‖Function.update ξ₁ (k + 1) w₁ t j‖ ^ 2 ∂S ≤
      2 * (p : ℝ) * θbar ^ 2 * (n : ℝ) +
        ∑ t ∈ Finset.range (k + 3), ∑ j : Fin n, ‖ξ₁ t j‖ ^ 2 := by
    have hk1_mem : k + 1 ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hk1_mem,
      ← Finset.add_sum_erase (Finset.range (k + 3))
        (fun t ↦ ∑ j : Fin n, ‖ξ₁ t j‖ ^ 2) hk1_mem]
    have hterm_k1 : ∫ w₁ : StepVec n p,
        ∑ j : Fin n, ‖Function.update ξ₁ (k + 1) w₁ (k + 1) j‖ ^ 2 ∂S ≤
        2 * (p : ℝ) * θbar ^ 2 * (n : ℝ) + ∑ j : Fin n, ‖ξ₁ (k + 1) j‖ ^ 2 := by
      simp_rw [Function.update_self]
      rw [integral_finsetSum fun j _ ↦ integrable_noiseStep_norm_sq hθ j]
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        integral_noiseStep_norm_sq_le (p := p) hθ j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hnn_k1 : 0 ≤ ∑ j : Fin n, ‖ξ₁ (k + 1) j‖ ^ 2 := by positivity
      have heq_n : (n : ℝ) * (2 * (p : ℝ) * θbar ^ 2) = 2 * (p : ℝ) * θbar ^ 2 * (n : ℝ) := by
        ring
      linarith only [h1, hnn_k1, heq_n]
    have hrest : ∑ t ∈ (Finset.range (k + 3)).erase (k + 1),
        ∫ w₁ : StepVec n p, ∑ j : Fin n, ‖Function.update ξ₁ (k + 1) w₁ t j‖ ^ 2 ∂S =
        ∑ t ∈ (Finset.range (k + 3)).erase (k + 1), ∑ j : Fin n, ‖ξ₁ t j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ k + 1 := Finset.ne_of_mem_erase ht
      simp only [Function.update_of_ne hne, integral_const, probReal_univ, one_smul]
    linarith only [hterm_k1, hrest]
  dsimp [dom]
  nlinarith only [hsum_le, hBm]

/-- Double-step conditional bound for row 2 (`𝔼[‖ỹ_{k+1} - v ȳ_{k+1}‖_{C'}² | ℱ_k]`) in Lemma 9
(`\label{mainl}`, Appendix A `(40)`, `(42)`, `\label{bary}`, `\label{c3}`). -/
lemma sdLyap_row2_cond {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hR : R ∈ Matrix.rowStochastic ℝ (Fin n))
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    {u : Fin n → ℝ} {v : Fin n ⊕ Fin n → ℝ}
    (hvC : ∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a)
    (hvSum : ∑ a : Fin n ⊕ Fin n, v a = n)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / L)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (hC'_low : ∀ y, l2VecNorm y ≤ normC' y)
    {σ_C δ_C2 : ℝ} (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1) (hδC2 : 1 ≤ δ_C2)
    (hcontrC : ∀ y : Fin n ⊕ Fin n → ℝ,
      normC' ((stateDecompMatrix Ctilde α β -
        (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * normC' y)
    (hC2_up : ∀ y : Fin n ⊕ Fin n → ℝ, normC' y ≤ δ_C2 * l2VecNorm y)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    let S := noiseStepMeasure (p := p) θ
    ∫ w₀ : StepVec n p, (∫ w₁ : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (Function.update ξ_past k w₀) (k + 1) w₁) (k + 1) 2 ∂S) ∂S ≤
      sdConst8 L σ_C δ_C2 R v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 +
      sdConst9 L σ_C δ_C2 R v *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
      ((1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2) * ∫ w₀ : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w₀) k 2 ∂S +
      sdConst11 n p σ_C δ_C2 R v * θbar ^ 2 := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσC_sq_lt1 : σ_C ^ 2 < 1 := by nlinarith
  have h1mσC : 0 < 1 - σ_C ^ 2 := sub_pos.mpr hσC_sq_lt1
  have hηL_sq : η ^ 2 * L ^ 2 ≤ 1 := by
    have h1 : η * L ≤ 1 := ((lt_div_iff₀ hCost.2.1).mp hηL).le
    have h2 : 0 ≤ η * L := mul_nonneg hη0.le hCost.2.1.le
    calc
      η ^ 2 * L ^ 2 = (η * L) ^ 2 := by ring
      _ ≤ 1 ^ 2 := by nlinarith
      _ = 1 := one_pow 2
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))
  let RT := R * stateProjMatrix n
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  set xbar := weightedAvgX u xk
  let κ_C : ℝ := 2 * δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 / (1 - σ_C ^ 2)
  have hκC_nn : 0 ≤ κ_C := by
    have : 0 ≤ inducedOpNorm l2VecNorm Q_C :=
      inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm Q_C
    positivity
  have hpt_pair (w₀ w₁ : StepVec n p) :=
    sdLyap_row2_pair_pointwise (R := R) hCost hC u hvC hvSum η x₀ y₀α y₀β normR' hnormC'
      hσC0 hσC1 hδC2 hcontrC hC2_up ξ_past k w₀ w₁
  -- Step B: Integrate over `w₁ ~ S` for fixed `w₀`
  have hint_w1 (i : Fin n) : Integrable (fun w₁ : StepVec n p ↦ w₁ i) S := by
    let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun m ↦
      InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ m)
    have _ : ∀ m, IsProbabilityMeasure (μ m) :=
      fun m ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ m) 0
    exact integrable_eval (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i))
  have hmean_w1 (i : Fin n) : ∫ w₁ : StepVec n p, w₁ i ∂S = 0 := by
    let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun m ↦
      InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ m)
    have _ : ∀ m, IsProbabilityMeasure (μ m) :=
      fun m ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ m) 0
    change ∫ w₁ : StepVec n p, w₁ i ∂(Measure.pi μ) = 0
    rw [integral_eval, InformationTheory.integral_id_laplaceEuclideanMeasure (hθ i) 0]
  have hint_diff_w1 (w₀ : StepVec n p) (i : Fin n) :
      Integrable (fun w₁ : StepVec n p ↦ ‖w₁ i - w₀ i‖ ^ 2) S := by
    have hrew (w₁ : StepVec n p) : ‖w₁ i - w₀ i‖ ^ 2 =
        ‖w₁ i‖ ^ 2 - 2 * ⟪w₁ i, w₀ i⟫_ℝ + ‖w₀ i‖ ^ 2 := norm_sub_sq_real _ _
    simp_rw [hrew]
    have hc : Continuous (fun w₁ : StepVec n p ↦ ⟪w₀ i, w₁ i⟫_ℝ) :=
      (innerSL ℝ (w₀ i)).continuous.comp (continuous_apply i)
    have hin : Integrable (fun w₁ : StepVec n p ↦ ⟪w₁ i, w₀ i⟫_ℝ) S :=
      ((hint_w1 i).norm.const_mul ‖w₀ i‖).mono'
        (hc.aestronglyMeasurable.congr (ae_of_all _ fun w₁ ↦ real_inner_comm (w₁ i) (w₀ i)))
        (ae_of_all _ fun w₁ ↦ by
          rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm (w₁ i) (w₀ i))
    exact ((integrable_noiseStep_norm_sq hθ i).sub (hin.const_mul 2)).add (integrable_const _)
  have hint_diff_w1_le (w₀ : StepVec n p) :
      ∫ w₁ : StepVec n p, (∑ i : Fin n, ‖w₁ i - w₀ i‖ ^ 2) ∂S ≤
        2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2 := by
    rw [integral_finsetSum fun i _ ↦ hint_diff_w1 w₀ i]
    have hterm (i : Fin n) : ∫ w₁ : StepVec n p, ‖w₁ i - w₀ i‖ ^ 2 ∂S ≤
        2 * (p : ℝ) * θbar ^ 2 + ‖w₀ i‖ ^ 2 := by
      have hrew (w₁ : StepVec n p) : ‖w₁ i - w₀ i‖ ^ 2 =
          ‖w₁ i‖ ^ 2 - 2 * ⟪w₁ i, w₀ i⟫_ℝ + ‖w₀ i‖ ^ 2 := norm_sub_sq_real _ _
      simp_rw [hrew]
      have hc : Continuous (fun w₁ : StepVec n p ↦ ⟪w₀ i, w₁ i⟫_ℝ) :=
        (innerSL ℝ (w₀ i)).continuous.comp (continuous_apply i)
      have hin : Integrable (fun w₁ : StepVec n p ↦ ⟪w₁ i, w₀ i⟫_ℝ) S :=
        ((hint_w1 i).norm.const_mul ‖w₀ i‖).mono'
          (hc.aestronglyMeasurable.congr (ae_of_all _ fun w₁ ↦ real_inner_comm (w₁ i) (w₀ i)))
          (ae_of_all _ fun w₁ ↦ by
            rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm (w₁ i) (w₀ i))
      have hint_a := integral_add ((integrable_noiseStep_norm_sq hθ i).sub (hin.const_mul 2))
        (integrable_const (‖w₀ i‖ ^ 2))
      have hint_s := integral_sub (integrable_noiseStep_norm_sq hθ i) (hin.const_mul 2)
      simp only [Pi.sub_apply] at hint_a hint_s
      rw [hint_a, hint_s, integral_const_mul 2]
      simp only [integral_const, probReal_univ, one_smul]
      have hin0 : ∫ w₁ : StepVec n p, ⟪w₁ i, w₀ i⟫_ℝ ∂S = 0 := by
        have hcomm := (innerSL ℝ (w₀ i)).integral_comp_comm (hint_w1 i)
        calc
          ∫ w₁ : StepVec n p, ⟪w₁ i, w₀ i⟫_ℝ ∂S
              = ∫ w₁ : StepVec n p, ⟪w₀ i, w₁ i⟫_ℝ ∂S :=
                integral_congr_ae (ae_of_all _ fun w₁ ↦ real_inner_comm (w₀ i) (w₁ i))
          _ = ⟪w₀ i, ∫ w₁ : StepVec n p, w₁ i ∂S⟫_ℝ := hcomm
          _ = 0 := by rw [hmean_w1 i, inner_zero_right]
      rw [hin0, mul_zero, sub_zero]
      linarith [integral_noiseStep_norm_sq_le (p := p) hθ i]
    calc
      ∑ i : Fin n, ∫ w₁ : StepVec n p, ‖w₁ i - w₀ i‖ ^ 2 ∂S
          ≤ ∑ i : Fin n, (2 * (p : ℝ) * θbar ^ 2 + ‖w₀ i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
  have hinner_w1_le (w₀ : StepVec n p) :
      let ξ₁ := Function.update ξ_past k w₀
      let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1
      ∫ w₁ : StepVec n p,
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (Function.update ξ₁ (k + 1) w₁) (k + 1) 2 ∂S ≤
        ((1 + σ_C ^ 2) / 2) *
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₁ k 2 +
        κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2) +
        κ_C * ∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2 := by
    dsimp only
    let ξ₁ := Function.update ξ_past k w₀
    let xk1 := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ (k + 1)).1
    have hint1 := integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
      u v hθ ξ₁ (k + 1) (k + 1) 2
    have hint_diff_sum :
        Integrable (fun w₁ : StepVec n p ↦ ∑ i : Fin n, ‖w₁ i - w₀ i‖ ^ 2) S :=
      integrable_finsetSum fun i _ ↦ hint_diff_w1 w₀ i
    have hint2 : Integrable (fun w₁ : StepVec n p ↦
        ((1 + σ_C ^ 2) / 2) *
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₁ k 2 +
        κ_C * ((∑ i : Fin n, ‖w₁ i - w₀ i‖ ^ 2) +
          (∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2))) S :=
      (integrable_const _).add ((hint_diff_sum.add (integrable_const _)).const_mul κ_C)
    refine (integral_mono hint1 hint2 (hpt_pair w₀)).trans ?_
    have hint_a1 := integral_add
      (integrable_const (((1 + σ_C ^ 2) / 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₁ k 2))
      ((hint_diff_sum.add
        (integrable_const (∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2))).const_mul κ_C)
    have hint_a2 := integral_add hint_diff_sum
      (integrable_const (∑ i : Fin n, ‖g i (xk1 i) - g i (xk i)‖ ^ 2))
    simp only [Pi.add_apply] at hint_a1 hint_a2
    rw [hint_a1, integral_const_mul, integral_const_mul, hint_a2, mul_add]
    simp only [integral_const, probReal_univ, one_smul]
    have hmul := mul_le_mul_of_nonneg_left (hint_diff_w1_le w₀) hκC_nn
    dsimp only [ξ₁, xk1] at hmul ⊢
    linarith only [hmul]
  have hgrad_diff_bd (w₀ : StepVec n p) :=
    sdLyap_row2_grad_diff_bd (Ctilde := Ctilde) (α := α) (β := β)
      hCost hR u v hη0 x₀ y₀α y₀β hR'_low hC'_low ξ_past k w₀
  -- Step D: Combine Steps B & C and integrate over `w₀ ~ S`
  have hint_w0_lhs :=
    sdLyap_row2_integrable_lhs hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v hθ ξ_past k
  have hint_y2 := integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
    u v hθ ξ_past k k 2
  have hint_ybar : Integrable (fun w₀ : StepVec n p ↦
      ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w₀) k)‖ ^ 2) S := by
    have hdom : Integrable (fun w₀ : StepVec n p ↦
        2 * ‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)‖ ^ 2 +
        2 * (1 / (n : ℝ)) ^ 2 * (n : ℝ) * ∑ i : Fin n, ‖w₀ i‖ ^ 2) S :=
      (integrable_const _).add ((integrable_finsetSum fun i _ ↦
        integrable_noiseStep_norm_sq hθ i).const_mul _)
    refine hdom.mono' (by
      have hm1 := measurable_sdPushPullTraj_aux R Ctilde α β hCost.measurable_grad η x₀ y₀α y₀β
        (k + 1)
      have hm0 := measurable_sdPushPullTraj_aux R Ctilde α β hCost.measurable_grad η x₀ y₀α y₀β k
      have hmyt : Measurable (fun w₀ : StepVec n p ↦
          gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w₀) k) := by
        have hmyt0 : Measurable (fun ξ : ℕ → StepVec n p ↦
            gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k) :=
          Measurable.of_eval fun a ↦ match a with
            | Sum.inl j =>
              ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hm1))).sub
                ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hm0)))
            | Sum.inr j =>
              ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hm1))).sub
                ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hm0)))
        exact hmyt0.comp (measurable_update ξ_past)
      exact (((Finset.measurable_sum Finset.univ fun a _ ↦
        (measurable_pi_apply a).comp hmyt).const_smul
        (1 / (n : ℝ))).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun w₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxk_eq : (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w₀) k).1 = xk :=
      congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        fun t ht ↦ Function.update_of_ne ht.ne w₀ ξ_past)
    rw [avgGradTrack_def,
      avgGradTrack_eq (R := R) hC g η x₀ y₀α y₀β (Function.update ξ_past k w₀) k,
      hxk_eq, Function.update_self]
    have htri := norm_add_le ((1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i))
      ((1 / (n : ℝ)) • ∑ i : Fin n, w₀ i)
    have hsum : ‖(1 / (n : ℝ)) • ∑ i : Fin n, w₀ i‖ ^ 2 ≤
        (1 / (n : ℝ)) ^ 2 * (n : ℝ) * ∑ i : Fin n, ‖w₀ i‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hraw := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w₀ i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hraw
      have hsq2 : (∑ i : Fin n, ‖w₀ i‖) ^ 2 ≤
          (Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖w₀ i‖ ^ 2)) ^ 2 := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ norm_nonneg (w₀ i)),
          Real.sqrt_nonneg n, Real.sqrt_nonneg (∑ i : Fin n, ‖w₀ i‖ ^ 2)]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hsq2
      nlinarith [norm_sum_le (Finset.univ : Finset (Fin n)) w₀,
        norm_nonneg (∑ i : Fin n, w₀ i)]
    have hsq : ‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i) + (1 / (n : ℝ)) • ∑ i : Fin n, w₀ i‖ ^ 2 ≤
        (‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)‖ + ‖(1 / (n : ℝ)) • ∑ i : Fin n, w₀ i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsq, sq_nonneg (‖(1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)‖ -
      ‖(1 / (n : ℝ)) • ∑ i : Fin n, w₀ i‖)]
  let C_v : ℝ := κ_C * (3 * L ^ 2 * η ^ 2 *
    (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2)
  have hCv_nn : 0 ≤ C_v := by dsimp [C_v]; positivity
  have hpt_w0 (w₀ : StepVec n p) :
      (∫ w₁ : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (Function.update ξ_past k w₀) (k + 1) w₁) (k + 1) 2 ∂S) ≤
        ((1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2) *
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (Function.update ξ_past k w₀) k 2 +
        κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2) +
        κ_C * (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1) +
        C_v * ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
          (Function.update ξ_past k w₀) k)‖ ^ 2 := by
    have h1 := hinner_w1_le w₀
    have h2 := mul_le_mul_of_nonneg_left (hgrad_diff_bd w₀) hκC_nn
    have hc10 : κ_C * (3 * L ^ 2 * η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2) =
        sdConst10 L σ_C δ_C2 R v * η ^ 2 := by
      rw [sdConst10_def]; dsimp only [κ_C, RT, Q_C]; ring
    dsimp only at h1 h2 ⊢
    dsimp only [C_v]
    calc
      (∫ w₁ : StepVec n p,
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (Function.update (Function.update ξ_past k w₀) (k + 1) w₁) (k + 1) 2 ∂S)
          ≤ ((1 + σ_C ^ 2) / 2) *
              sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
                (Function.update ξ_past k w₀) k 2 +
            κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2) +
            κ_C * ∑ i : Fin n, ‖g i ((sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β
              (Function.update ξ_past k w₀) (k + 1)).1 i) - g i (xk i)‖ ^ 2 := h1
      _ ≤ ((1 + σ_C ^ 2) / 2) *
              sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
                (Function.update ξ_past k w₀) k 2 +
            κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2) +
            κ_C * (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
                sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 +
              3 * L ^ 2 * η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
                sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
                  (Function.update ξ_past k w₀) k 2 +
              3 * L ^ 2 * η ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
                (l2VecNorm v) ^ 2 *
                ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
                  (Function.update ξ_past k w₀) k)‖ ^ 2) :=
          add_le_add le_rfl h2
      _ = _ := by rw [← hc10]; ring
  have hint_w0_noise :
      Integrable (fun w₀ : StepVec n p ↦ ∑ i : Fin n, ‖w₀ i‖ ^ 2) S :=
    integrable_finsetSum fun i _ ↦ integrable_noiseStep_norm_sq hθ i
  have hint_w0_c : Integrable (fun w₀ : StepVec n p ↦
      κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2)) S :=
    ((integrable_const (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2)).add hint_w0_noise).const_mul κ_C
  have hint_w0_k1 : Integrable (fun _ : StepVec n p ↦
      κ_C * (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1)) S :=
    integrable_const _
  have hint_w0_y2 : Integrable (fun w₀ : StepVec n p ↦
      ((1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w₀) k 2) S :=
    hint_y2.const_mul _
  have hint_w0_rhs : Integrable (fun w₀ : StepVec n p ↦
      ((1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update ξ_past k w₀) k 2 +
      κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ‖w₀ i‖ ^ 2) +
      κ_C * (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1) +
      C_v * ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w₀) k)‖ ^ 2) S :=
    ((hint_w0_y2.add hint_w0_c).add hint_w0_k1).add (hint_ybar.const_mul C_v)
  have hint_a1 := integral_add ((hint_w0_y2.add hint_w0_c).add hint_w0_k1) (hint_ybar.const_mul C_v)
  have hint_a2 := integral_add (hint_w0_y2.add hint_w0_c) hint_w0_k1
  have hint_a3 := integral_add hint_w0_y2 hint_w0_c
  have hint_a4 := integral_add (integrable_const (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2)) hint_w0_noise
  simp only [Pi.add_apply] at hint_a1 hint_a2 hint_a3 hint_a4
  refine (integral_mono hint_w0_lhs hint_w0_rhs hpt_w0).trans ?_
  rw [hint_a1, hint_a2, hint_a3]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hint_a4,
    integral_finsetSum fun i _ ↦ integrable_noiseStep_norm_sq hθ i]
  simp only [integral_const, probReal_univ, one_smul]
  have hw0_sum_le : ∑ i : Fin n, ∫ w₀ : StepVec n p, ‖w₀ i‖ ^ 2 ∂S ≤
      2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      integral_noiseStep_norm_sq_le (p := p) hθ i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith only [h1,
      show (n : ℝ) * (2 * (p : ℝ) * θbar ^ 2) = 2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 by ring]
  have hybar_le := integral_avgGradTrack_sq_le hCost (R := R) hC u η x₀ y₀α y₀β hθ ξ_past k
  have hmul_ybar := mul_le_mul_of_nonneg_left hybar_le hCv_nn
  have hmul_ybar' : C_v * ∫ w₀ : StepVec n p,
      ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
        (Function.update ξ_past k w₀) k)‖ ^ 2 ∂S ≤
      C_v * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) +
      C_v * ((2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) +
      C_v * (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2) := by
    exact hmul_ybar.trans_eq (by ring)
  have hR_le := norm_l2Vec_le_of_eqv hR'_low (fun i ↦ xk i - xbar)
  have hR_sq : (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 ≤
      (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 :=
    pow_le_pow_left₀ (inducedMatNorm_nonneg _ _) hR_le 2
  -- Bound each coefficient using `η² L² ≤ 1`
  have hc8_le : C_v * (2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2) =
      sdConst8 L σ_C δ_C2 R v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 0 := by
    simp only [sdLyapVec_def, Matrix.cons_val_zero]
    rw [sdConst8_def]; dsimp only [C_v, κ_C, RT, Q_C, xbar, xk]
    ring
  have hc9_le : κ_C * (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1) +
      C_v * ((2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) ≤
      sdConst9 L σ_C δ_C2 R v *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ_past k 1 := by
    simp only [sdLyapVec_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : C_v * ((2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) ≤
        κ_C * (6 * L ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
          (l2VecNorm v) ^ 2 / (n : ℝ)) * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
      have hsq_step : C_v * ((2 * L ^ 2 / (n : ℝ)) *
            (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2) ≤
          C_v * ((2 * L ^ 2 / (n : ℝ)) *
            (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_sq (by positivity)) hCv_nn
      have hηL_step : C_v * ((2 * L ^ 2 / (n : ℝ)) *
            (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) ≤
          κ_C * (6 * L ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
            (l2VecNorm v) ^ 2 / (n : ℝ)) * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
        have heq_fac : C_v * ((2 * L ^ 2 / (n : ℝ)) *
              (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) =
            (η ^ 2 * L ^ 2) * (κ_C * (6 * L ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
              (l2VecNorm v) ^ 2 / (n : ℝ)) *
              (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) := by
          dsimp [C_v]; ring
        rw [heq_fac]
        exact mul_le_of_le_one_left (by positivity) hηL_sq
      exact hsq_step.trans hηL_step
    have heq9 : κ_C * (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 *
          (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2) +
        κ_C * (6 * L ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
          (l2VecNorm v) ^ 2 / (n : ℝ)) * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 =
        sdConst9 L σ_C δ_C2 R v * (inducedMatNorm normR' (fun i ↦ xk i - xbar)) ^ 2 := by
      rw [sdConst9_def]; dsimp only [κ_C, RT, Q_C]; ring
    dsimp only [xbar, xk] at h1 heq9 ⊢
    linarith only [h1, heq9]
  have hc11_le : κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 +
        ∑ i : Fin n, ∫ w₀ : StepVec n p, ‖w₀ i‖ ^ 2 ∂S) +
      C_v * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) ≤
      sdConst11 n p σ_C δ_C2 R v * θbar ^ 2 := by
    have hnoise1 : κ_C * (2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 +
          ∑ i : Fin n, ∫ w₀ : StepVec n p, ‖w₀ i‖ ^ 2 ∂S) ≤
        κ_C * (4 * (p : ℝ) * (n : ℝ) * θbar ^ 2) := by
      have : 2 * (p : ℝ) * (n : ℝ) * θbar ^ 2 + ∑ i : Fin n, ∫ w₀ : StepVec n p, ‖w₀ i‖ ^ 2 ∂S ≤
          4 * (p : ℝ) * (n : ℝ) * θbar ^ 2 := by linarith only [hw0_sum_le]
      exact (mul_le_mul_of_nonneg_left this hκC_nn).trans_eq (by ring)
    have hnoise2 : C_v * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) ≤
        κ_C * (6 * (p : ℝ) * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
          (l2VecNorm v) ^ 2 / (n : ℝ)) * θbar ^ 2 := by
      have heq_fac : C_v * (2 * (p : ℝ) * θbar ^ 2 / (n : ℝ)) =
          (η ^ 2 * L ^ 2) * (κ_C * (6 * (p : ℝ) * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
            (l2VecNorm v) ^ 2 / (n : ℝ)) * θbar ^ 2) := by
        dsimp [C_v]; ring
      rw [heq_fac]
      exact mul_le_of_le_one_left (by positivity) hηL_sq
    have heq11 : κ_C * (4 * (p : ℝ) * (n : ℝ) * θbar ^ 2) +
        κ_C * (6 * (p : ℝ) * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 *
          (l2VecNorm v) ^ 2 / (n : ℝ)) * θbar ^ 2 =
        sdConst11 n p σ_C δ_C2 R v * θbar ^ 2 := by
      rw [sdConst11_def, sdConst11Paper_def]; dsimp only [κ_C, RT, Q_C]
      have hdiv :
          (2 * δ_C2 ^ 2 * inducedOpNorm l2VecNorm Q_C ^ 2 / (1 - σ_C ^ 2)) *
            (6 * (p : ℝ) * inducedOpNorm₂ l2VecNorm l2VecNorm RT ^ 2 *
              l2VecNorm v ^ 2 / (n : ℝ)) * θbar ^ 2 =
          12 * δ_C2 ^ 2 * (p : ℝ) * inducedOpNorm l2VecNorm Q_C ^ 2 *
            inducedOpNorm₂ l2VecNorm l2VecNorm RT ^ 2 * l2VecNorm v ^ 2 /
            ((1 - σ_C ^ 2) * (n : ℝ)) * θbar ^ 2 := by
        rw [div_mul_div_comm]; ring
      dsimp only [RT, Q_C] at hdiv
      rw [hdiv]
      ring
    linarith only [hnoise1, hnoise2, heq11]
  dsimp only [S] at hmul_ybar' hc11_le ⊢
  linarith only [hmul_ybar', hc8_le, hc9_le, hc11_le]

end Row2

end Papers.arxiv_2107_04370
