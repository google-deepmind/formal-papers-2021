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

public import Papers.arxiv_2107_04370.LyapunovSystem

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Linear Convergence and Steady-State Error Bounds of SD-Push-Pull (Theorem 1)

Formalizes Theorem 1 (`\label{th1}`, `\label{eqf}`, `\label{eqi}`, `\label{det}`, `\label{eqd}`,
`\label{eqr}`, `\label{eqeta}`, `\label{ds}`, `\label{eqeta2}`, `\label{bound1}`, `\label{bound2}`,
`(16)`–`(26)`) of Chen, Huang, He, Dey, and Shi (`arXiv:2107.04370v2`), proving:

* `Papers.arxiv_2107_04370.sdStepBoundD1`, `sdStepBoundD2`, `sdStepBoundD3`, `sdStepBound465`,
  `sdStepBound`, `sdStepBound_implies_poly_lt`, `sdStepBound_implies_poly_le`,
  `sdPushPull_spectralRadius_lt_one`: step-size threshold (Theorem 1 / `(24)`), derived
  `η < 1 / L` bound, and spectral contraction `A.realSpectralRadius < 1`.
* `Papers.arxiv_2107_04370.sdPushPull_linear_convergence`: Theorem 1, exponential
  linear convergence at the exact Perron-root rate `A.realSpectralRadius ^ k`
  (`0 < A.realSpectralRadius < 1`) to the neighborhood `(I - A)⁻¹ b`.
* `Papers.arxiv_2107_04370.sdPushPull_steadyState_bound1`,
  `sdPushPull_steadyState_bound2`: closed-form steady-state optimality and consensus upper
  bounds `(25)`–`(26)`.
* `Papers.arxiv_2107_04370.sdPushPull_convergence_of_assumptions`: end-to-end synthesis from
  Assumptions 1–3 (`IsStrongConvexSmoothCost`, `IsValidWeightMatrices`, `CommonSpanningRoot`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370

/-! ### 1. Step-Size Conditions (`\label{th1}`, `(18)`–`(24)`, `\label{ds}`) and `det(I - A) > 0` -/

section StepSizeThreshold

/-- Auxiliary polynomial coefficient `d₁ = c₁ c₆ c₈` from `(23)` (`\label{ds}`). -/
@[expose] noncomputable def sdStepBoundD1 {n : ℕ} (μ L σ_R σ_C δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  sdConst1 μ L u v * sdConst6 σ_R δ_RC normR' normC' * sdConst8 L σ_C δ_C2 R v

theorem sdStepBoundD1_def {n : ℕ} (μ L σ_R σ_C δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v =
      sdConst1 μ L u v * sdConst6 σ_R δ_RC normR' normC' * sdConst8 L σ_C δ_C2 R v := rfl

/-- Auxiliary polynomial coefficient
`d₂ = c₂ c₄ c₉ + ((1 - σ_R²)/2) c₂ c₈ + ((1 - σ_C²)/2) c₁ c₄ + (uᵀ T v μ c₆ c₉) / n`
from `(23)` (`\label{ds}`). -/
@[expose] noncomputable def sdStepBoundD2 {n : ℕ} (μ L σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  sdConst2 μ u v * sdConst4 L σ_R δ_R2 normR' v * sdConst9 L σ_C δ_C2 R v +
  ((1 - σ_R ^ 2) / 2) * sdConst2 μ u v * sdConst8 L σ_C δ_C2 R v +
  ((1 - σ_C ^ 2) / 2) * sdConst1 μ L u v * sdConst4 L σ_R δ_R2 normR' v +
  (∑ i : Fin n, u i * v (Sum.inl i)) * μ *
    sdConst6 σ_R δ_RC normR' normC' * sdConst9 L σ_C δ_C2 R v / (n : ℝ)

theorem sdStepBoundD2_def {n : ℕ} (μ L σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v =
      sdConst2 μ u v * sdConst4 L σ_R δ_R2 normR' v * sdConst9 L σ_C δ_C2 R v +
      ((1 - σ_R ^ 2) / 2) * sdConst2 μ u v * sdConst8 L σ_C δ_C2 R v +
      ((1 - σ_C ^ 2) / 2) * sdConst1 μ L u v * sdConst4 L σ_R δ_R2 normR' v +
      (∑ i : Fin n, u i * v (Sum.inl i)) * μ *
        sdConst6 σ_R δ_RC normR' normC' * sdConst9 L σ_C δ_C2 R v / (n : ℝ) := rfl

/-- Auxiliary polynomial coefficient `d₃ = (uᵀ T v μ / (18 n)) (1 - σ_R²)(1 - σ_C²)`
from `(23)` (`\label{ds}`). -/
@[expose] noncomputable def sdStepBoundD3 {n : ℕ} (μ σ_R σ_C : ℝ) (u : Fin n → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, u i * v (Sum.inl i)) * μ / (18 * (n : ℝ)) *
    (1 - σ_R ^ 2) * (1 - σ_C ^ 2)

theorem sdStepBoundD3_def {n : ℕ} (μ σ_R σ_C : ℝ) (u : Fin n → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdStepBoundD3 μ σ_R σ_C u v =
      (∑ i : Fin n, u i * v (Sum.inl i)) * μ / (18 * (n : ℝ)) *
        (1 - σ_R ^ 2) * (1 - σ_C ^ 2) := rfl

/-- Three-branch step-size bound printed in Theorem 1 (`\label{th1}`,
`private_pushpull_new.tex:465`):
`min { √((1 - σ_R²)/(6 c₅)), √((1 - σ_C²)/(6 c₁₀)), √(2 d₃ / (d₂ + √(d₂² + 4 d₁ d₃))) }`. -/
@[expose] noncomputable def sdStepBound465 {n : ℕ} (μ L σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let d₁ := sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v
  let d₂ := sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  let d₃ := sdStepBoundD3 μ σ_R σ_C u v
  min (Real.sqrt ((1 - σ_R ^ 2) / (6 * sdConst5 L σ_R δ_R2 normR' v)))
    (min (Real.sqrt ((1 - σ_C ^ 2) / (6 * sdConst10 L σ_C δ_C2 R v)))
      (Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃)))))

theorem sdStepBound465_def {n : ℕ} (μ L σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdStepBound465 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v =
      let d₁ := sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v
      let d₂ := sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
      let d₃ := sdStepBoundD3 μ σ_R σ_C u v
      min (Real.sqrt ((1 - σ_R ^ 2) / (6 * sdConst5 L σ_R δ_R2 normR' v)))
        (min (Real.sqrt ((1 - σ_C ^ 2) / (6 * sdConst10 L σ_C δ_C2 R v)))
          (Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))))) := rfl

/-- Combined step-size threshold intersecting `effStepSize η u v < 1 / (μ + L)` with
`sdStepBound465`:
`min { n / ((uᵀ T v)(μ + L)), √((1 - σ_R²)/(6 c₅)), √((1 - σ_C²)/(6 c₁₀)),
       √(2 d₃ / (d₂ + √(d₂² + 4 d₁ d₃))) }`. -/
@[expose] noncomputable def sdStepBound {n : ℕ} (μ L σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let d₁ := sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v
  let d₂ := sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  let d₃ := sdStepBoundD3 μ σ_R σ_C u v
  min ((n : ℝ) / ((∑ i : Fin n, u i * v (Sum.inl i)) * (μ + L)))
    (min (Real.sqrt ((1 - σ_R ^ 2) / (6 * sdConst5 L σ_R δ_R2 normR' v)))
      (min (Real.sqrt ((1 - σ_C ^ 2) / (6 * sdConst10 L σ_C δ_C2 R v)))
        (Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))))))

theorem sdStepBound_def {n : ℕ} (μ L σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdStepBound μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v =
      let d₁ := sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v
      let d₂ := sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
      let d₃ := sdStepBoundD3 μ σ_R σ_C u v
      min ((n : ℝ) / ((∑ i : Fin n, u i * v (Sum.inl i)) * (μ + L)))
        (min (Real.sqrt ((1 - σ_R ^ 2) / (6 * sdConst5 L σ_R δ_R2 normR' v)))
          (min (Real.sqrt ((1 - σ_C ^ 2) / (6 * sdConst10 L σ_C δ_C2 R v)))
            (Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃)))))) := rfl

private lemma sdStepBound_implies_poly_root {d₁ d₂ d₃ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd₃ : 0 < d₃) (hd12 : 0 < d₁ + d₂) :
    let r := 2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))
    0 < r ∧ d₁ * r ^ 2 + d₂ * r = d₃ := by
  set S_rt := Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃)
  have hS_pos : 0 < S_rt := by
    refine Real.sqrt_pos.mpr ?_
    by_cases h2 : 0 < d₂
    · have : 0 ≤ 4 * d₁ * d₃ := by positivity
      nlinarith
    · have h20 : d₂ = 0 := le_antisymm (le_of_not_gt h2) hd₂
      have h1_pos : 0 < d₁ := by linarith
      positivity
  have hden_pos : 0 < d₂ + S_rt := by linarith
  set r := 2 * d₃ / (d₂ + S_rt)
  have hr_pos : 0 < r := div_pos (by linarith) hden_pos
  have hS_sq : S_rt ^ 2 = d₂ ^ 2 + 4 * d₁ * d₃ := Real.sq_sqrt (by positivity)
  refine ⟨hr_pos, ?_⟩
  have hden_ne : d₂ + S_rt ≠ 0 := hden_pos.ne'
  dsimp [r]
  field_simp [hden_ne]
  nlinarith [hS_sq]

/-- The non-strict quadratic-formula threshold `(24)` (`\label{eqeta2}`) implies
`d₁ η⁴ + d₂ η² ≤ d₃`. -/
theorem sdStepBound_implies_poly_le {d₁ d₂ d₃ η : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd₃ : 0 < d₃) (hd12 : 0 < d₁ + d₂) (hη0 : 0 ≤ η)
    (hη_le : η ≤ Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃)))) :
    d₁ * η ^ 4 + d₂ * η ^ 2 ≤ d₃ := by
  obtain ⟨hr_pos, hquad_r⟩ := sdStepBound_implies_poly_root hd₁ hd₂ hd₃ hd12
  set r := 2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))
  have hη_sq_le : η ^ 2 ≤ r := by
    have h1 := mul_self_le_mul_self hη0 hη_le
    rwa [← sq, Real.mul_self_sqrt hr_pos.le] at h1
  have hη4_le : η ^ 4 ≤ r ^ 2 := by
    have h1 := mul_self_le_mul_self (sq_nonneg η) hη_sq_le
    nlinarith [show η ^ 4 = η ^ 2 * η ^ 2 by ring, show r ^ 2 = r * r by ring]
  have hterm1 : d₁ * η ^ 4 ≤ d₁ * r ^ 2 := mul_le_mul_of_nonneg_left hη4_le hd₁
  have hterm2 : d₂ * η ^ 2 ≤ d₂ * r := mul_le_mul_of_nonneg_left hη_sq_le hd₂
  linarith

/-- The strict quadratic-formula step-size threshold `(24)` (`\label{eqeta2}`) implies
`d₁ η⁴ + d₂ η² < d₃`. -/
theorem sdStepBound_implies_poly_lt {d₁ d₂ d₃ η : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd₃ : 0 < d₃) (hd12 : 0 < d₁ + d₂) (hη0 : 0 < η)
    (hη_lt : η < Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃)))) :
    d₁ * η ^ 4 + d₂ * η ^ 2 < d₃ := by
  obtain ⟨hr_pos, hquad_r⟩ := sdStepBound_implies_poly_root hd₁ hd₂ hd₃ hd12
  set r := 2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))
  have hη_sq_lt : η ^ 2 < r := by
    have h1 := mul_self_lt_mul_self hη0.le hη_lt
    rwa [← sq, Real.mul_self_sqrt hr_pos.le] at h1
  have hη4_lt : η ^ 4 < r ^ 2 := by
    have h1 := mul_self_lt_mul_self (sq_nonneg η) hη_sq_lt
    nlinarith [show η ^ 4 = η ^ 2 * η ^ 2 by ring, show r ^ 2 = r * r by ring]
  have hterm1 : d₁ * η ^ 4 ≤ d₁ * r ^ 2 := mul_le_mul_of_nonneg_left hη4_lt.le hd₁
  have hterm2 : d₂ * η ^ 2 ≤ d₂ * r := mul_le_mul_of_nonneg_left hη_sq_lt.le hd₂
  by_cases h2 : 0 < d₂
  · have := mul_lt_mul_of_pos_left hη_sq_lt h2
    linarith
  · have h20 : d₂ = 0 := le_antisymm (le_of_not_gt h2) hd₂
    have h1_pos : 0 < d₁ := by linarith
    have := mul_lt_mul_of_pos_left hη4_lt h1_pos
    linarith

private lemma one_le_inducedOpNorm_Q_C {n : ℕ} [NeZero n] (v : Fin n ⊕ Fin n → ℝ) :
    1 ≤ inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
      (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) := by
  let Q_C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    1 - (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  let e₂ : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  have he₂_pos : 0 < l2VecNorm e₂ := IsVectorNorm.l2VecNorm.pos_of_ne_zero fun h0 ↦ by
    have hval := congrFun h0 (Sum.inl 0); simp [e₂] at hval
  have hQe₂ : Q_C.mulVec e₂ = e₂ := by
    have hdot : ∑ b : Fin n ⊕ Fin n, e₂ b = 0 := by simp [e₂, Fintype.sum_sum_type]
    have hmul0 : (Matrix.vecMulVec v (fun _ : Fin n ⊕ Fin n ↦ (1 : ℝ))).mulVec e₂ = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply, mul_one,
        ← Finset.mul_sum, hdot, mul_zero]
    dsimp only [Q_C]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmul0, smul_zero, sub_zero]
  have hle : l2VecNorm e₂ ≤
      inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
        (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) * l2VecNorm e₂ := by
    simpa only [Q_C, hQe₂] using
      inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm Q_C e₂
  exact (mul_le_mul_iff_of_pos_right he₂_pos).mp (by simpa [one_mul] using hle)

private lemma one_le_inducedOpNorm_RT {n : ℕ} [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.rowStochastic ℝ (Fin n)) :
    1 ≤ inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n) := by
  let e₁ : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
  have hmul : (R * stateProjMatrix n).mulVec e₁ = fun _ : Fin n ↦ (1 : ℝ) := by
    rw [← Matrix.mulVec_mulVec]
    have hT : (stateProjMatrix n).mulVec e₁ = fun _ : Fin n ↦ (1 : ℝ) := by
      ext j; simp [Matrix.mulVec, dotProduct, e₁, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hT]; ext i
    simpa [Matrix.mulVec, dotProduct] using Matrix.sum_row_of_mem_rowStochastic hR i
  have he₁_norm : l2VecNorm e₁ = Real.sqrt n := by
    simp [l2VecNorm_def, e₁, Fintype.sum_sum_type]
  have h1_norm : l2VecNorm (fun _ : Fin n ↦ (1 : ℝ)) = Real.sqrt n := by
    simp [l2VecNorm_def]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
    (R * stateProjMatrix n) e₁
  rw [hmul, he₁_norm, h1_norm] at hle
  exact (mul_le_mul_iff_of_pos_right hsqrt_pos).mp (by simpa [one_mul] using hle)

private lemma eta_lt_inv_L_of_le_sqrt_c10 {n : ℕ} [NeZero n] {L η σ_C δ_C2 : ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.rowStochastic ℝ (Fin n)) (hL : 0 < L)
    (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1) (hδC2 : 1 ≤ δ_C2) (v : Fin n ⊕ Fin n → ℝ)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2) :
    η ≤ 1 / (6 * L) ∧ η < 1 / L := by
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have h1mC_le1 : 1 - σ_C ^ 2 ≤ 1 := by nlinarith [sq_nonneg σ_C]
  have hQC := one_le_inducedOpNorm_Q_C (n := n) v
  have hRT := one_le_inducedOpNorm_RT hR
  have hc10_lb : 6 * L ^ 2 / (1 - σ_C ^ 2) ≤ sdConst10 L σ_C δ_C2 R v := by
    rw [sdConst10_def]
    have h1 : 1 ≤ δ_C2 ^ 2 := one_le_pow₀ hδC2
    have h2 : 1 ≤ (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
      (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 := one_le_pow₀ hQC
    have h3 : 1 ≤ (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n)) ^ 2 :=
      one_le_pow₀ hRT
    have hnum : 6 * L ^ 2 ≤ 6 * δ_C2 ^ 2 * L ^ 2 *
        (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n)) ^ 2 := by
      have : 6 * L ^ 2 = 6 * 1 * L ^ 2 * 1 * 1 := by ring
      calc
        6 * L ^ 2 = 6 * 1 * L ^ 2 * 1 * 1 := this
        _ ≤ 6 * δ_C2 ^ 2 * L ^ 2 * _ * _ := by gcongr
    exact div_le_div_of_nonneg_right hnum h1mC.le
  have h36 : 36 * L ^ 2 * η ^ 2 / (1 - σ_C ^ 2) ≤ 1 - σ_C ^ 2 := by
    calc
      36 * L ^ 2 * η ^ 2 / (1 - σ_C ^ 2) = 6 * (6 * L ^ 2 / (1 - σ_C ^ 2)) * η ^ 2 := by ring
      _ ≤ 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 := by gcongr
      _ ≤ 1 - σ_C ^ 2 := hηC
  have hsq : (6 * L * η) ^ 2 ≤ 1 ^ 2 := by
    have h1 := (div_le_iff₀ h1mC).mp h36
    nlinarith [sq_nonneg (1 - σ_C ^ 2), show (6 * L * η) ^ 2 = 36 * L ^ 2 * η ^ 2 by ring]
  have h6Lη : 6 * L * η ≤ 1 := by nlinarith
  have hη_le : η ≤ 1 / (6 * L) := (le_div_iff₀' (by positivity)).mpr h6Lη
  have hlt : 1 / (6 * L) < 1 / L := div_lt_div_of_pos_left zero_lt_one hL (by linarith)
  exact ⟨hη_le, lt_of_le_of_lt hη_le hlt⟩

private lemma sdTransitionMatrix_entries {n : ℕ} (μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    A 0 0 = 1 - effStepSize η u v * μ ∧
    A 0 1 = sdConst1 μ L u v * η ∧
    A 0 2 = sdConst2 μ u v * η ∧
    A 1 0 = sdConst4 L σ_R δ_R2 normR' v * η ^ 2 ∧
    A 1 1 = (1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ∧
    A 1 2 = sdConst6 σ_R δ_RC normR' normC' * η ^ 2 ∧
    A 2 0 = sdConst8 L σ_C δ_C2 R v * η ^ 2 ∧
    A 2 1 = sdConst9 L σ_C δ_C2 R v ∧
    A 2 2 = (1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2 := by
  simp [sdTransitionMatrix_def]

private lemma sdNoiseVec_entries (n p : ℕ) (η σ_R σ_C δ_R2 δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) (θ : Fin n → ℝ) [NeZero n] :
    let b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    b 0 = sdConst3Rep n p u v * η ^ 2 * θbar ^ 2 ∧
    b 1 = sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * θbar ^ 2 ∧
    b 2 = sdConst11 n p σ_C δ_C2 R v * θbar ^ 2 := by
  simp [sdNoiseVec_def]

private lemma det_one_sub_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det =
      (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) - A 0 1 * A 1 2 * A 2 0 -
      A 0 2 * A 1 0 * A 2 1 - (1 - A 1 1) * A 0 2 * A 2 0 -
      (1 - A 0 0) * A 1 2 * A 2 1 - (1 - A 2 2) * A 0 1 * A 1 0 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue]
  norm_num; ring

private lemma inv_mulVec_one_sub_fin3_0 (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 0 =
      (((1 - A 1 1) * (1 - A 2 2) - A 1 2 * A 2 1) * b 0 +
        (A 0 1 * (1 - A 2 2) + A 0 2 * A 2 1) * b 1 +
        (A 0 1 * A 1 2 + A 0 2 * (1 - A 1 1)) * b 2) /
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.one_apply, Fin.isValue]
  norm_num; field_simp

private lemma inv_mulVec_one_sub_fin3_1 (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 1 =
      ((A 1 2 * A 2 0 + A 1 0 * (1 - A 2 2)) * b 0 +
        ((1 - A 0 0) * (1 - A 2 2) - A 0 2 * A 2 0) * b 1 +
        (A 0 2 * A 1 0 + A 1 2 * (1 - A 0 0)) * b 2) /
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.one_apply, Fin.isValue]
  norm_num; field_simp; ring

private lemma one_sub_transitionMatrix_11_le {n : ℕ} {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hδR2 : 0 ≤ δ_R2) {R : Matrix (Fin n) (Fin n) ℝ}
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {v : Fin n ⊕ Fin n → ℝ}
    (h1mR : 0 < 1 - σ_R ^ 2) :
    1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 1 1 ≤
      (1 - σ_R ^ 2) / 2 := by
  obtain ⟨_, _, _, _, hA11, _⟩ := sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2
    R normR' normC' u v
  rw [hA11]
  have hnn : 0 ≤ sdConst5 L σ_R δ_R2 normR' v * η ^ 2 := by
    rw [sdConst5_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  linarith

private lemma one_sub_transitionMatrix_22_le {n : ℕ} {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {normR' : (Fin n → ℝ) → ℝ}
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {v : Fin n ⊕ Fin n → ℝ}
    (h1mC : 0 < 1 - σ_C ^ 2) :
    1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 2 2 ≤
      (1 - σ_C ^ 2) / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hA22⟩ := sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2
    R normR' normC' u v
  rw [hA22]
  have hnn : 0 ≤ sdConst10 L σ_C δ_C2 R v * η ^ 2 := by
    rw [sdConst10_def]; exact mul_nonneg (div_nonneg (by positivity) h1mC.le) (sq_nonneg _)
  linarith

private lemma diag_prod_lower_bound {n : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    {R : Matrix (Fin n) (Fin n) ℝ} {normR' : (Fin n → ℝ) → ℝ}
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {v : Fin n ⊕ Fin n → ℝ}
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i)) (hη0 : 0 < η)
    (h1mA11_ge : (1 - σ_R ^ 2) / 3 ≤
      1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 1 1)
    (h1mA22_ge : (1 - σ_C ^ 2) / 3 ≤
      1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 2 2) :
    η * sdStepBoundD3 μ σ_R σ_C u v ≤
      (1 / 2) *
        (1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 0 0) *
        (1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 1 1) *
        (1 - sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v 2 2) := by
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set η' := effStepSize η u v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have hη'_pos : 0 < η' := by simp only [η', effStepSize_def]; positivity
  obtain ⟨hA00, _⟩ := sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  have h1mA00 : 1 - A 0 0 = η' * μ := by dsimp only [A]; rw [hA00]; ring
  have h1mA11_nn : 0 ≤ 1 - A 1 1 := le_trans (by positivity) h1mA11_ge
  have h1mA22_nn : 0 ≤ 1 - A 2 2 := le_trans (by positivity) h1mA22_ge
  have h1 : (1 / 2) * (η' * μ) * ((1 - σ_R ^ 2) / 3) * ((1 - σ_C ^ 2) / 3) ≤
      (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) := by
    rw [h1mA00]
    have ha : 0 ≤ (1 / 2) * (η' * μ) := by positivity
    have hb := mul_le_mul_of_nonneg_left h1mA11_ge ha
    have hc : 0 ≤ (1 / 2) * (η' * μ) * (1 - A 1 1) := by positivity
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans
      (mul_le_mul_of_nonneg_left h1mA22_ge hc)
  have heq : η * sdStepBoundD3 μ σ_R σ_C u v =
      (1 / 2) * (η' * μ) * ((1 - σ_R ^ 2) / 3) * ((1 - σ_C ^ 2) / 3) := by
    rw [sdStepBoundD3_def]; simp only [η', effStepSize_def]; field_simp [hn_pos.ne']; ring
  linarith

private lemma sdPushPull_ht5_le {n : ℕ} {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (h1mR : 0 < 1 - σ_R ^ 2) (h1mC : 0 < 1 - σ_C ^ 2) (hδR2 : 0 ≤ δ_R2)
    {R : Matrix (Fin n) (Fin n) ℝ} {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {v : Fin n ⊕ Fin n → ℝ}
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i)) (hη0 : 0 ≤ η) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    (1 - A 2 2) * A 0 1 * A 1 0 ≤
      ((1 - σ_C ^ 2) / 2) * sdConst1 μ L u v * sdConst4 L σ_R δ_R2 normR' v * η ^ 3 := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  obtain ⟨_, hA01, _, hA10, _⟩ := sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2
    R normR' normC' u v
  have h1mA22_le := one_sub_transitionMatrix_22_le (μ := μ) (L := L) (η := η) (σ_R := σ_R)
    (δ_R2 := δ_R2) (δ_RC := δ_RC) (δ_C2 := δ_C2) (R := R) (normR' := normR')
    (normC' := normC') (u := u) (v := v) h1mC
  have h1 : 0 ≤ sdConst1 μ L u v := by simp only [sdConst1_def]; positivity
  have h4 : 0 ≤ sdConst4 L σ_R δ_R2 normR' v := by
    simp only [sdConst4_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  have hmul : 0 ≤ sdConst1 μ L u v * η * (sdConst4 L σ_R δ_R2 normR' v * η ^ 2) := by positivity
  dsimp only [A]
  rw [hA01, hA10]
  calc
    (1 - A 2 2) * (sdConst1 μ L u v * η) * (sdConst4 L σ_R δ_R2 normR' v * η ^ 2) =
        (1 - A 2 2) * (sdConst1 μ L u v * η * (sdConst4 L σ_R δ_R2 normR' v * η ^ 2)) := by ring
    _ ≤ ((1 - σ_C ^ 2) / 2) *
        (sdConst1 μ L u v * η * (sdConst4 L σ_R δ_R2 normR' v * η ^ 2)) :=
        mul_le_mul_of_nonneg_right h1mA22_le hmul
    _ = ((1 - σ_C ^ 2) / 2) * sdConst1 μ L u v * sdConst4 L σ_R δ_R2 normR' v * η ^ 3 := by ring

private lemma sdPushPull_spectral_base {n : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (R : Matrix (Fin n) (Fin n) ℝ)
    (normR' : (Fin n → ℝ) → ℝ) (hnormR' : IsVectorNorm normR')
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    (∀ i j : Fin 3, 0 ≤ A i j) ∧ (∀ i : Fin 3, A i i < 1) ∧
    (1 - σ_R ^ 2) / 3 ≤ 1 - A 1 1 ∧ (1 - σ_C ^ 2) / 3 ≤ 1 - A 2 2 ∧
    0 < (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) ∧
    η * sdStepBoundD3 μ σ_R σ_C u v ≤
      (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) ∧
    A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 +
      (1 - A 1 1) * A 0 2 * A 2 0 + (1 - A 0 0) * A 1 2 * A 2 1 +
      ((1 - σ_C ^ 2) / 2) * sdConst1 μ L u v * sdConst4 L σ_R δ_R2 normR' v * η ^ 3 ≤
      η * (sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
        sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2) := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set η' := effStepSize η u v
  set c₁ := sdConst1 μ L u v; set c₂ := sdConst2 μ u v
  set c₄ := sdConst4 L σ_R δ_R2 normR' v; set c₅ := sdConst5 L σ_R δ_R2 normR' v
  set c₆ := sdConst6 σ_R δ_RC normR' normC'; set c₈ := sdConst8 L σ_C δ_C2 R v
  set c₉ := sdConst9 L σ_C δ_C2 R v; set c₁₀ := sdConst10 L σ_C δ_C2 R v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have hc₁_nn : 0 ≤ c₁ := by simp only [c₁, sdConst1_def]; positivity
  have hc₂_nn : 0 ≤ c₂ := by simp only [c₂, sdConst2_def]; positivity
  have hc₄_nn : 0 ≤ c₄ := by
    simp only [c₄, sdConst4_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  have hc₅_nn : 0 ≤ c₅ := by
    simp only [c₅, sdConst5_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  have hc₆_nn : 0 ≤ c₆ := by
    simp only [c₆, sdConst6_def, sdOpNormT_def]; have := zero_le_one.trans hδRC; positivity
  have hc₈_nn : 0 ≤ c₈ := by simp only [c₈, sdConst8_def]; positivity
  have hc₉_nn : 0 ≤ c₉ := by simp only [c₉, sdConst9_def]; positivity
  have hc₁₀_nn : 0 ≤ c₁₀ := by simp only [c₁₀, sdConst10_def]; positivity
  have hη'_pos : 0 < η' := by simp only [η', effStepSize_def]; positivity
  have hη'μ_lt1 : η' * μ < 1 := by have h1 := (lt_div_iff₀ (add_pos hμ hL)).mp hη'; nlinarith
  obtain ⟨hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22⟩ :=
    sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  have hA_nn : ∀ i j : Fin 3, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A]
    · rw [hA00]; linarith
    · rw [hA01]; positivity
    · rw [hA02]; positivity
    · rw [hA10]; positivity
    · rw [hA11]; positivity
    · rw [hA12]; positivity
    · rw [hA20]; positivity
    · rw [hA21]; positivity
    · rw [hA22]; positivity
  have h1mA00 : 1 - A 0 0 = η' * μ := by dsimp only [A]; rw [hA00]; ring
  have h1mA11_ge : (1 - σ_R ^ 2) / 3 ≤ 1 - A 1 1 := by dsimp only [A]; rw [hA11]; linarith
  have h1mA11_le : 1 - A 1 1 ≤ (1 - σ_R ^ 2) / 2 :=
    one_sub_transitionMatrix_11_le (zero_le_one.trans hδR2) hnormR' h1mR
  have h1mA22_ge : (1 - σ_C ^ 2) / 3 ≤ 1 - A 2 2 := by dsimp only [A]; rw [hA22]; linarith
  have hdiag_lt : ∀ i : Fin 3, A i i < 1 := by
    intro i; fin_cases i
    · change A 0 0 < 1; have : 0 < η' * μ := mul_pos hη'_pos hμ; linarith [h1mA00]
    · change A 1 1 < 1; linarith
    · change A 2 2 < 1; linarith
  have hhalf_pos : 0 < (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) := by
    have : 0 < 1 - A 0 0 := by linarith [h1mA00, mul_pos hη'_pos hμ]
    have : 0 < 1 - A 1 1 := by linarith
    have : 0 < 1 - A 2 2 := by linarith
    positivity
  have hprod_ge := diag_prod_lower_bound hμ hσR0 hσR1 hσC0 hσC1 huTv hη0 h1mA11_ge h1mA22_ge
  have ht1 : A 0 1 * A 1 2 * A 2 0 = (c₁ * c₆ * c₈) * η ^ 5 := by
    dsimp only [A]; rw [hA01, hA12, hA20]; ring
  have ht2 : A 0 2 * A 1 0 * A 2 1 = (c₂ * c₄ * c₉) * η ^ 3 := by
    dsimp only [A]; rw [hA02, hA10, hA21]; ring
  have ht3 : (1 - A 1 1) * A 0 2 * A 2 0 ≤ (((1 - σ_R ^ 2) / 2) * c₂ * c₈) * η ^ 3 := by
    dsimp only [A]; rw [hA02, hA20]
    have hmul_nn : 0 ≤ (c₂ * η) * (c₈ * η ^ 2) := by positivity
    calc
      (1 - A 1 1) * (sdConst2 μ u v * η) * (sdConst8 L σ_C δ_C2 R v * η ^ 2)
          = (1 - A 1 1) * ((c₂ * η) * (c₈ * η ^ 2)) := by dsimp only [c₂, c₈]; ring
      _ ≤ ((1 - σ_R ^ 2) / 2) * ((c₂ * η) * (c₈ * η ^ 2)) :=
          mul_le_mul_of_nonneg_right h1mA11_le hmul_nn
      _ = (((1 - σ_R ^ 2) / 2) * c₂ * c₈) * η ^ 3 := by ring
  have ht4 : (1 - A 0 0) * A 1 2 * A 2 1 =
      ((∑ i : Fin n, u i * v (Sum.inl i)) * μ * c₆ * c₉ / (n : ℝ)) * η ^ 3 := by
    rw [h1mA00]; dsimp only [A]; rw [hA12, hA21]; simp only [η', effStepSize_def]
    dsimp only [c₆, c₉]; field_simp [hn_pos.ne']
  have hcomb_eq : (c₁ * c₆ * c₈) * η ^ 5 +
      ((c₂ * c₄ * c₉) * η ^ 3 + (((1 - σ_R ^ 2) / 2) * c₂ * c₈) * η ^ 3 +
        (((1 - σ_C ^ 2) / 2) * c₁ * c₄) * η ^ 3 +
        ((∑ i : Fin n, u i * v (Sum.inl i)) * μ * c₆ * c₉ / (n : ℝ)) * η ^ 3) =
      η * (sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
        sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2) := by
    rw [sdStepBoundD1_def, sdStepBoundD2_def]; dsimp only [c₁, c₂, c₄, c₆, c₈, c₉]; ring
  exact ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hhalf_pos, hprod_ge, by linarith⟩

/-- Spectral contraction criterion (`(18)`–`(24)`, `\label{det}`, `\label{eqeta}`,
`\label{eqeta2}`): under the step-size threshold (Theorem 1 / `(24)`), all entries of `A` are
nonnegative, `A i i < 1`, `det(I - A) > (1/2) ∏_i (1 - A_{ii}) > 0`, and
`A.realSpectralRadius < 1`. -/
theorem sdPushPull_spectralRadius_lt_one {n : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (_hδC2 : 1 ≤ δ_C2)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ) (hnormR' : IsVectorNorm normR')
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 <
      sdStepBoundD3 μ σ_R σ_C u v) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    (∀ i j : Fin 3, 0 ≤ A i j) ∧ (∀ i : Fin 3, A i i < 1) ∧
    (1 - σ_R ^ 2) / 3 ≤ 1 - A 1 1 ∧ (1 - σ_C ^ 2) / 3 ≤ 1 - A 2 2 ∧
    (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) <
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det ∧
    0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det ∧ A.realSpectralRadius < 1 := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  obtain ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hhalf_pos, hprod_ge, hcross⟩ :=
    sdPushPull_spectral_base hμ hL hσR0 hσR1 hσC0 hσC1 hδR2 hδRC R normR' hnormR' normC'
      u v huTv hη0 hη' hηR hηC
  have ht5 := sdPushPull_ht5_le (L := L) (σ_R := σ_R) (σ_C := σ_C) (δ_R2 := δ_R2)
    (δ_RC := δ_RC) (δ_C2 := δ_C2) (R := R) (normC' := normC') hμ (by nlinarith) (by nlinarith)
    (zero_le_one.trans hδR2) hnormR' huTv hη0.le
  have hpoly_lt := mul_lt_mul_of_pos_left hηPoly hη0
  have hdet_gt_half : (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) <
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := by linarith [det_one_sub_fin3 A]
  have hdet_pos : 0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := lt_trans hhalf_pos hdet_gt_half
  have hρ_lt : A.realSpectralRadius < 1 :=
    (matrix3_realSpectralRadius_lt_iff_det_pos A hA_nn zero_lt_one hdiag_lt).mpr
      (by simpa using hdet_pos)
  exact ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hdet_gt_half, hdet_pos, hρ_lt⟩

private lemma sdPushPull_det_ge_half_of_le {n : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (R : Matrix (Fin n) (Fin n) ℝ)
    (normR' : (Fin n → ℝ) → ℝ) (hnormR' : IsVectorNorm normR')
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 ≤
      sdStepBoundD3 μ σ_R σ_C u v) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    (∀ i j : Fin 3, 0 ≤ A i j) ∧ (∀ i : Fin 3, A i i < 1) ∧
    (1 - σ_R ^ 2) / 3 ≤ 1 - A 1 1 ∧ (1 - σ_C ^ 2) / 3 ≤ 1 - A 2 2 ∧
    (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) ≤
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det ∧
    0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  obtain ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hhalf_pos, hprod_ge, hcross⟩ :=
    sdPushPull_spectral_base hμ hL hσR0 hσR1 hσC0 hσC1 hδR2 hδRC R normR' hnormR' normC'
      u v huTv hη0 hη' hηR hηC
  have ht5 := sdPushPull_ht5_le (L := L) (σ_R := σ_R) (σ_C := σ_C) (δ_R2 := δ_R2)
    (δ_RC := δ_RC) (δ_C2 := δ_C2) (R := R) (normC' := normC') hμ (by nlinarith) (by nlinarith)
    (zero_le_one.trans hδR2) hnormR' huTv hη0.le
  have hpoly_le := mul_le_mul_of_nonneg_left hηPoly hη0.le
  have hdet_ge_half : (1 / 2) * (1 - A 0 0) * (1 - A 1 1) * (1 - A 2 2) ≤
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := by linarith [det_one_sub_fin3 A]
  exact ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hdet_ge_half, lt_of_lt_of_le hhalf_pos hdet_ge_half⟩

private lemma sdPushPull_spectral_of_pos_le {n : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 < σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 < σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (hδC2 : 1 ≤ δ_C2)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.rowStochastic ℝ (Fin n))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 ≤
      sdStepBoundD3 μ σ_R σ_C u v) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    (∀ i j : Fin 3, 0 ≤ A i j) ∧ (∀ i : Fin 3, A i i < 1) ∧
    0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det ∧
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧
    ∃ w : Fin 3 → ℝ, (∀ i : Fin 3, 0 < w i) ∧
      A.mulVec w = A.realSpectralRadius • w := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  obtain ⟨hA_nn, hdiag_lt, _, _, _, hdet_pos⟩ := sdPushPull_det_ge_half_of_le hμ hL hσR0.le hσR1
    hσC0.le hσC1 hδR2 hδRC R normR' hnormR' normC' u v huTv hη0 hη' hηR hηC hηPoly
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have hvT_ne : (fun i : Fin n ↦ v (Sum.inl i)) ≠ 0 := fun h0 ↦ by
    have : ∑ i : Fin n, u i * v (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [congrFun h0 i]
    linarith
  have hvT_norm : 0 < normR' (fun i ↦ v (Sum.inl i)) := hnormR'.pos_of_ne_zero hvT_ne
  have hv_l2 : 0 < l2VecNorm v :=
    IsVectorNorm.l2VecNorm.pos_of_ne_zero fun h0 ↦ hvT_ne (funext fun i ↦ congrFun h0 (Sum.inl i))
  have hu_sq : 0 < ∑ i : Fin n, (u i) ^ 2 := by
    by_contra! hle
    have h0 : ∀ i : Fin n, u i = 0 := fun i ↦ sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (f := fun j ↦ (u j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans hle) (sq_nonneg _))
    have : ∑ i : Fin n, u i * v (Sum.inl i) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
    linarith
  have hQC_ge1 := one_le_inducedOpNorm_Q_C (n := n) v
  have hRT_ge1 := one_le_inducedOpNorm_RT hR
  have hT_pos := sdOpNormT_pos hnormR' hnormC'
  have hc1 : 0 < sdConst1 μ L u v := by rw [sdConst1_def]; positivity
  have hc2 : 0 < sdConst2 μ u v := by rw [sdConst2_def]; positivity
  have hc4 : 0 < sdConst4 L σ_R δ_R2 normR' v := by rw [sdConst4_def]; positivity
  have hc6 : 0 < sdConst6 σ_R δ_RC normR' normC' := by rw [sdConst6_def]; positivity
  have hc8 : 0 < sdConst8 L σ_C δ_C2 R v := by rw [sdConst8_def]; positivity
  have hc9 : 0 < sdConst9 L σ_C δ_C2 R v := by
    rw [sdConst9_def]
    have := inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm (R - 1)
    positivity
  obtain ⟨hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22⟩ :=
    sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  have hA00_pos : 0 < A 0 0 := by
    dsimp only [A]; rw [hA00]
    have h1 := (lt_div_iff₀ (add_pos hμ hL)).mp hη'
    have hη'_pos : 0 < effStepSize η u v := by rw [effStepSize_def]; positivity
    nlinarith
  have hA_pos : ∀ i j : Fin 3, 0 < A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A]
    · exact hA00_pos
    · rw [hA01]; positivity
    · rw [hA02]; positivity
    · rw [hA10]; positivity
    · rw [hA11, sdConst5_def]; positivity
    · rw [hA12]; positivity
    · rw [hA20]; positivity
    · rw [hA21]; positivity
    · rw [hA22, sdConst10_def]; positivity
  obtain ⟨hr_pos, hr_lt1, w, hw_pos, hAw⟩ :=
    matrix3_perron_eigenvector_of_pos_det_pos hA_pos zero_lt_one hdiag_lt (by simpa using hdet_pos)
  exact ⟨hA_nn, hdiag_lt, hdet_pos, hr_pos, hr_lt1, w, hw_pos, hAw⟩

end StepSizeThreshold

/-! ### 2. Theorem 1 (`\label{th1}`): Exponential Linear Convergence and Steady-State Bounds -/

section Theorem1

private lemma matrix3_mulVec_mono {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) {x y : Fin 3 → ℝ} (hxy : ∀ j : Fin 3, x j ≤ y j)
    (i : Fin 3) : (M.mulVec x) i ≤ (M.mulVec y) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hM_nn i j)

private lemma matrix3_pow_nonneg' {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) (k : ℕ) (i j : Fin 3) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM_nn l j)

private lemma matrix3_pow_mulVec_perron {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) {r : ℝ} {w : Fin 3 → ℝ}
    (hw_pos : ∀ i : Fin 3, 0 < w i) (hMw : M.mulVec w = r • w) (v₀ : Fin 3 → ℝ) :
    let C₀ := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v₀ i / w i))
    0 ≤ C₀ ∧ ∀ (k : ℕ) (i : Fin 3), ((M ^ k).mulVec v₀) i ≤ r ^ k * C₀ * w i := by
  dsimp only
  set C₀ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v₀ i / w i))
  have hC₀_nn : 0 ≤ C₀ := le_max_left _ _
  have hv₀_le : ∀ j : Fin 3, v₀ j ≤ C₀ * w j := fun j ↦
    (div_le_iff₀ (hw_pos j)).mp
      ((Finset.le_sup' (fun i ↦ v₀ i / w i) (Finset.mem_univ j)).trans (le_max_right _ _))
  have hpow_w : ∀ k : ℕ, (M ^ k).mulVec w = r ^ k • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMw, smul_smul,
        mul_comm, ← pow_succ']
  refine ⟨hC₀_nn, fun k i ↦ ?_⟩
  have h1 : ((M ^ k).mulVec v₀) i ≤ ((M ^ k).mulVec (fun j ↦ C₀ * w j)) i :=
    matrix3_mulVec_mono (matrix3_pow_nonneg' hM_nn k) hv₀_le i
  have h2 : ((M ^ k).mulVec (fun j ↦ C₀ * w j)) i = r ^ k * C₀ * w i := by
    have hsm : (fun j ↦ C₀ * w j) = C₀ • w := rfl
    rw [hsm, Matrix.mulVec_smul, hpow_w k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  exact h1.trans_eq h2

/-- Theorem 1 (`\label{th1}`, `\label{eqf}`, `(16)`–`(24)`): Under Assumptions 1–3 and the step-size
condition (Theorem 1 / `(24)`), `0 < A.realSpectralRadius < 1`, there exist a positive Perron
eigenvector `w ∈ ℝ_{++}^3` (`A *ᵥ w = A.realSpectralRadius • w`) and a constant `C₀ ≥ 0` such
that along every finite horizon `K` and step `k ≤ K`,
`𝔼[V_k] ≤ A.realSpectralRadius ^ k * C₀ w + (I - A)⁻¹ b`, establishing geometric linear
convergence at the exact spectral-radius rate `O(ρ(A)^k)` to `(I - A)⁻¹ b`. -/
theorem sdPushPull_linear_convergence {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hValid : IsValidWeightMatrices R Ctilde α β)
    {u : Fin n → ℝ} (hunn : ∀ i, 0 ≤ u i) (huR : ∀ j, ∑ i, u i * R i j = u j)
    (huSum : ∑ i, u i = n)
    {v : Fin n ⊕ Fin n → ℝ}
    (hvC : ∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a)
    (hvSum : ∑ a : Fin n ⊕ Fin n, v a = n)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    {η : ℝ} (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (hC'_low : ∀ y, l2VecNorm y ≤ normC' y)
    {σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hσR0 : 0 < σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 < σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (hδC2 : 1 ≤ δ_C2)
    (hcontrR : ∀ x : Fin n → ℝ,
      normR' ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤ σ_R * normR' x)
    (hcontrC : ∀ y : Fin n ⊕ Fin n → ℝ,
      normC' ((stateDecompMatrix Ctilde α β -
        (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * normC' y)
    (hC2_up : ∀ y : Fin n ⊕ Fin n → ℝ, normC' y ≤ δ_C2 * l2VecNorm y)
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 ≤
      sdStepBoundD3 μ σ_R σ_C u v)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    let b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧
    ∃ (w : Fin 3 → ℝ) (C₀ : ℝ),
      (∀ i : Fin 3, 0 < w i) ∧ A.mulVec w = A.realSpectralRadius • w ∧ 0 ≤ C₀ ∧
      ∀ (K k : ℕ), k ≤ K → ∀ (i : Fin 3),
        ∫ ξ, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise ξ) k i ∂(noiseHorizonMeasure (p := p) θ K) ≤
          A.realSpectralRadius ^ k * C₀ * w i +
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) i := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  have hηL : η < 1 / L :=
    (eta_lt_inv_L_of_le_sqrt_c10 hValid.1 hCost.2.1 hσC0.le hσC1 hδC2 v hηC).2
  let V₀ : Fin 3 → ℝ := fun j ↦
    ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (Function.update 0 0 w) 0 j ∂(noiseStepMeasure (p := p) θ)
  obtain ⟨hA_nn, hdiag_lt, hdet_pos, hr_pos, hr_lt1, w, hw_pos, hAw⟩ :=
    sdPushPull_spectral_of_pos_le hCost.1 hCost.2.1 hσR0 hσR1 hσC0 hσC1 hδR2 hδRC hδC2
      hValid.1 hnormR' hnormC' u v huTv hη0 hη' hηR hηC hηPoly
  obtain ⟨hC₀_nn, hpow_bd⟩ := matrix3_pow_mulVec_perron hA_nn hw_pos hAw V₀
  obtain ⟨hb0, hb1, hb2⟩ := sdNoiseVec_entries n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  have hb_nn : ∀ i : Fin 3, 0 ≤ b i := by
    intro i; have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
    have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, b]
    · rw [hb0]; simp only [sdConst3Rep_def, sdConst3_def]; positivity
    · rw [hb1]; simp only [sdConst7_def]
      have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
    · rw [hb2]; simp only [sdConst11_def, sdConst11Paper_def]; positivity
  refine ⟨hr_pos, hr_lt1, w, _, hw_pos, hAw, hC₀_nn, fun K k hk i ↦ ?_⟩
  let P := noiseHorizonMeasure (p := p) θ K
  have _ := isProbabilityMeasure_noiseHorizonMeasure (p := p) hθ K
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  set V : ℕ → Fin 3 → ℝ := fun m j ↦
    ∫ ξ, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (extendHorizonNoise ξ) m j ∂P
  have hV0_le : ∀ j : Fin 3, V 0 j ≤ V₀ j := by
    intro j
    let g₀ : StepVec n p → ℝ := fun w ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update 0 0 w) 0 j
    have hg₀_int : Integrable g₀ (noiseStepMeasure (p := p) θ) :=
      integrable_sdLyapVec_upd1 hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v hθ 0 0 0 j
    have hpt : ∀ ξ : Fin (K + 1) → StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise ξ) 0 j = g₀ (ξ 0) := by
      intro ξ
      have hcongr := sdLyapVec_congr_prefix hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (ξ₁ := extendHorizonNoise ξ) (ξ₂ := Function.update 0 0 (ξ 0)) (m := 0) fun t ht ↦ by
          have ht0 : t = 0 := Nat.le_zero.mp ht
          subst ht0
          simp [extendHorizonNoise_def]
      exact congrFun hcongr j
    have hmp := measurePreserving_eval (fun _ : Fin (K + 1) ↦ noiseStepMeasure (p := p) θ) 0
    have haes : AEStronglyMeasurable g₀ (P.map (Function.eval (0 : Fin (K + 1)))) := by
      change AEStronglyMeasurable g₀
        ((Measure.pi fun _ : Fin (K + 1) ↦ noiseStepMeasure (p := p) θ).map (Function.eval 0))
      rw [hmp.map_eq]
      exact hg₀_int.aestronglyMeasurable
    have heq : V 0 j = V₀ j := by
      calc
        V 0 j = ∫ ξ : Fin (K + 1) → StepVec n p, g₀ (ξ 0) ∂P :=
            integral_congr_ae (ae_of_all _ hpt)
        _ = ∫ w : StepVec n p, g₀ w ∂(P.map (Function.eval (0 : Fin (K + 1)))) :=
            (integral_map (measurable_pi_apply (0 : Fin (K + 1))).aemeasurable haes).symm
        _ = V₀ j := by
            change ∫ w : StepVec n p, g₀ w ∂
              ((Measure.pi fun _ : Fin (K + 1) ↦ noiseStepMeasure (p := p) θ).map
                (Function.eval 0)) = V₀ j
            rw [hmp.map_eq]
    exact heq.le
  have hind : ∀ m : ℕ, m ≤ K → ∀ j : Fin 3,
      V m j ≤ ((A ^ m).mulVec (V 0)) j + ∑ l ∈ Finset.range m, ((A ^ l).mulVec b) j := by
    intro m
    induction m with
    | zero => intro _ j; simp
    | succ m ih =>
      intro hm j
      have hstep := sdPushPull_lyapunov_step hCost hValid hunn huR huSum hvC hvSum huTv
        hη0 hηL hη' x₀ y₀α y₀β hnormR' hR'_low hnormC' hC'_low hσR0.le hσR1 hσC0.le hσC1
        hδR2 hδRC hδC2 hcontrR hcontrC hC2_up hθ K m hm j
      have hmon := matrix3_mulVec_mono hA_nn (ih (by omega)) j
      have hmul_add : (A.mulVec (fun r ↦ ((A ^ m).mulVec (V 0)) r +
          ∑ l ∈ Finset.range m, ((A ^ l).mulVec b) r)) j =
          ((A ^ (m + 1)).mulVec (V 0)) j +
            ∑ l ∈ Finset.range m, ((A ^ (l + 1)).mulVec b) j := by
        simp only [Matrix.mulVec, dotProduct, pow_succ', Matrix.mul_apply, Finset.mul_sum,
          Finset.sum_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      have hsum_shift : (∑ l ∈ Finset.range m, ((A ^ (l + 1)).mulVec b) j) + b j =
          ∑ l ∈ Finset.range (m + 1), ((A ^ l).mulVec b) j := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      dsimp [V, A, b] at hstep hmon ⊢
      linarith
  have hV0_mono : ((A ^ k).mulVec (V 0)) i ≤ ((A ^ k).mulVec V₀) i :=
    matrix3_mulVec_mono (matrix3_pow_nonneg' hA_nn k) hV0_le i
  have hneumann := matrix3_neumann_sum_le A hA_nn hdiag_lt hdet_pos hb_nn k i
  linarith [hind k hk i, hpow_bd k i]

/-- Closed-form steady-state average optimality bound `(25)` (`\label{bound1}`) in Theorem 1. -/
theorem sdPushPull_steadyState_bound1 {n p : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (_hδC2 : 1 ≤ δ_C2)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ) (hnormR' : IsVectorNorm normR')
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 ≤
      sdStepBoundD3 μ σ_R σ_C u v)
    (θ : Fin n → ℝ) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    let b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
    let η' := effStepSize η u v
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    let c₁ := sdConst1 μ L u v; let c₂ := sdConst2 μ u v; let c₃ := sdConst3Rep n p u v
    let c₆ := sdConst6 σ_R δ_RC normR' normC'; let c₇ := sdConst7 n p σ_R δ_R2 normR' v
    let c₉ := sdConst9 L σ_C δ_C2 R v; let c₁₁ := sdConst11 n p σ_C δ_C2 R v
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 0 ≤
      (18 * θbar ^ 2 / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2))) *
        (((1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 4 - c₆ * c₉ * η ^ 2) * c₃ * η ^ 2 +
          (c₂ * c₉ + c₁ * (1 - σ_C ^ 2) / 2) * c₇ * η ^ 3 +
          (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - σ_R ^ 2) / 2) * c₁₁) := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  set η' := effStepSize η u v
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set c₁ := sdConst1 μ L u v; set c₂ := sdConst2 μ u v; set c₃ := sdConst3Rep n p u v
  set c₆ := sdConst6 σ_R δ_RC normR' normC'; set c₇ := sdConst7 n p σ_R δ_R2 normR' v
  set c₉ := sdConst9 L σ_C δ_C2 R v; set c₁₁ := sdConst11 n p σ_C δ_C2 R v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have hη'_pos : 0 < η' := by simp only [η', effStepSize_def]; positivity
  have hc₁_nn : 0 ≤ c₁ := by simp only [c₁, sdConst1_def]; positivity
  have hc₂_nn : 0 ≤ c₂ := by simp only [c₂, sdConst2_def]; positivity
  have hc₃_nn : 0 ≤ c₃ := by simp only [c₃, sdConst3Rep_def, sdConst3_def]; positivity
  have hc₆_nn : 0 ≤ c₆ := by
    simp only [c₆, sdConst6_def, sdOpNormT_def]; have := zero_le_one.trans hδRC; positivity
  have hc₇_nn : 0 ≤ c₇ := by
    simp only [c₇, sdConst7_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  have hc₉_nn : 0 ≤ c₉ := by simp only [c₉, sdConst9_def]; positivity
  have hc₁₁_nn : 0 ≤ c₁₁ := by simp only [c₁₁, sdConst11_def, sdConst11Paper_def]; positivity
  obtain ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hdet_ge, hdet_pos⟩ :=
    sdPushPull_det_ge_half_of_le hμ hL hσR0 hσR1 hσC0 hσC1 hδR2 hδRC
      R normR' hnormR' normC' u v huTv hη0 hη' hηR hηC hηPoly
  obtain ⟨hA00, hA01, hA02, _, _, hA12, _, hA21, _⟩ :=
    sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  obtain ⟨hb0, hb1, hb2⟩ := sdNoiseVec_entries n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  set B : Matrix (Fin 3) (Fin 3) ℝ := 1 - A
  have h1mA00 : 1 - A 0 0 = η' * μ := by dsimp only [A]; rw [hA00]; ring
  have h1mA11_le : 1 - A 1 1 ≤ (1 - σ_R ^ 2) / 2 :=
    one_sub_transitionMatrix_11_le (zero_le_one.trans hδR2) hnormR' h1mR
  have h1mA22_le : 1 - A 2 2 ≤ (1 - σ_C ^ 2) / 2 := one_sub_transitionMatrix_22_le h1mC
  have hdet_lb : η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18 ≤ B.det := by
    have hprod := diag_prod_lower_bound hμ hσR0 hσR1 hσC0 hσC1 huTv hη0 h1mA11_ge h1mA22_ge
    have heq : η * sdStepBoundD3 μ σ_R σ_C u v = η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18 := by
      rw [sdStepBoundD3_def]; simp only [η', effStepSize_def]; field_simp [hn_pos.ne']
    change _ ≤ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det
    dsimp only [A]
    linarith
  have hBinv_row0 : (B⁻¹.mulVec b) 0 =
      (((1 - A 1 1) * (1 - A 2 2) - c₆ * c₉ * η ^ 2) * c₃ * η ^ 2 * θbar ^ 2 +
        (c₁ * η * (1 - A 2 2) + c₂ * c₉ * η) * c₇ * η ^ 2 * θbar ^ 2 +
        (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - A 1 1)) * c₁₁ * θbar ^ 2) / B.det := by
    change (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 0 =
      _ / ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det
    rw [inv_mulVec_one_sub_fin3_0 A b]
    dsimp only [A, b]
    rw [hA01, hA02, hA12, hA21, hb0, hb1, hb2]; ring
  have hprod_diag_le : (1 - A 1 1) * (1 - A 2 2) ≤ (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 4 :=
    (mul_le_mul h1mA11_le h1mA22_le (sub_nonneg.mpr (hdiag_lt 2).le)
      (div_nonneg h1mR.le zero_le_two)).trans_eq (by ring)
  set rhs0 := (((1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 4 - c₆ * c₉ * η ^ 2) * c₃ * η ^ 2 +
    (c₂ * c₉ + c₁ * (1 - σ_C ^ 2) / 2) * c₇ * η ^ 3 +
    (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - σ_R ^ 2) / 2) * c₁₁)
  have hnum_le : ((1 - A 1 1) * (1 - A 2 2) - c₆ * c₉ * η ^ 2) * c₃ * η ^ 2 * θbar ^ 2 +
      (c₁ * η * (1 - A 2 2) + c₂ * c₉ * η) * c₇ * η ^ 2 * θbar ^ 2 +
      (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - A 1 1)) * c₁₁ * θbar ^ 2 ≤ θbar ^ 2 * rhs0 := by
    have ht1 : ((1 - A 1 1) * (1 - A 2 2) - c₆ * c₉ * η ^ 2) * (c₃ * η ^ 2 * θbar ^ 2) ≤
        ((1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 4 - c₆ * c₉ * η ^ 2) * (c₃ * η ^ 2 * θbar ^ 2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hprod_diag_le _) (by positivity)
    have ht2 : (c₁ * η * (1 - A 2 2) + c₂ * c₉ * η) * (c₇ * η ^ 2 * θbar ^ 2) ≤
        (c₁ * η * ((1 - σ_C ^ 2) / 2) + c₂ * c₉ * η) * (c₇ * η ^ 2 * θbar ^ 2) := by gcongr
    have ht3 : (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - A 1 1)) * (c₁₁ * θbar ^ 2) ≤
        (c₁ * c₆ * η ^ 3 + c₂ * η * ((1 - σ_R ^ 2) / 2)) * (c₁₁ * θbar ^ 2) := by gcongr
    dsimp only [rhs0]; linarith
  have hnum_nn : 0 ≤ θbar ^ 2 * rhs0 := by
    have hdiag_nn : 0 ≤ (1 - A 1 1) * (1 - A 2 2) - c₆ * c₉ * η ^ 2 := by
      have h00 : 0 < 1 - A 0 0 := h1mA00 ▸ mul_pos hη'_pos hμ
      have hdet_sub : (1 - A 0 0) * ((1 - A 1 1) * (1 - A 2 2) - c₆ * c₉ * η ^ 2) =
          B.det + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 +
            (1 - A 1 1) * A 0 2 * A 2 0 + (1 - A 2 2) * A 0 1 * A 1 0 := by
        have hBdet : B.det = ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := rfl
        rw [hBdet, det_one_sub_fin3 A, show A 1 2 = c₆ * η ^ 2 from by dsimp only [A]; rw [hA12],
          show A 2 1 = c₉ from by dsimp only [A]; rw [hA21]]; ring
      have h01 := hA_nn 0 1; have h02 := hA_nn 0 2; have h10 := hA_nn 1 0
      have h12 := hA_nn 1 2; have h20 := hA_nn 2 0; have h21 := hA_nn 2 1
      have h11 : 0 ≤ 1 - A 1 1 := sub_nonneg.mpr (hdiag_lt 1).le
      have h22 : 0 ≤ 1 - A 2 2 := sub_nonneg.mpr (hdiag_lt 2).le
      exact nonneg_of_mul_nonneg_right (by rw [hdet_sub]; positivity) h00
    have h2 : 0 ≤ (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 4 - c₆ * c₉ * η ^ 2 :=
      hdiag_nn.trans (sub_le_sub_right hprod_diag_le _)
    dsimp only [rhs0]; positivity
  have hden_pos : 0 < η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18 := by positivity
  rw [hBinv_row0]
  calc
    (((1 - A 1 1) * (1 - A 2 2) - c₆ * c₉ * η ^ 2) * c₃ * η ^ 2 * θbar ^ 2 +
        (c₁ * η * (1 - A 2 2) + c₂ * c₉ * η) * c₇ * η ^ 2 * θbar ^ 2 +
        (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - A 1 1)) * c₁₁ * θbar ^ 2) / B.det
      ≤ (θbar ^ 2 * rhs0) / B.det := div_le_div_of_nonneg_right hnum_le hdet_pos.le
    _ ≤ (θbar ^ 2 * rhs0) / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hdet_lb
    _ = (18 * θbar ^ 2 / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2))) * rhs0 := by
        field_simp [hη'_pos.ne', hμ.ne', h1mR.ne', h1mC.ne']

/-- Closed-form steady-state consensus error bound `(26)` (`\label{bound2}`) in Theorem 1. -/
theorem sdPushPull_steadyState_bound2 {n p : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (_hδC2 : 1 ≤ δ_C2)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ) (hnormR' : IsVectorNorm normR')
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη0 : 0 < η) (hη' : effStepSize η u v < 1 / (μ + L))
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 ≤
      sdStepBoundD3 μ σ_R σ_C u v)
    (θ : Fin n → ℝ) :
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    let b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
    let η' := effStepSize η u v
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    let c₂ := sdConst2 μ u v; let c₃ := sdConst3Rep n p u v
    let c₄ := sdConst4 L σ_R δ_R2 normR' v; let c₆ := sdConst6 σ_R δ_RC normR' normC'
    let c₇ := sdConst7 n p σ_R δ_R2 normR' v; let c₈ := sdConst8 L σ_C δ_C2 R v
    let c₁₁ := sdConst11 n p σ_C δ_C2 R v
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 1 ≤
      (18 * θbar ^ 2 / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2))) *
        ((c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - σ_C ^ 2) / 2) * c₃ * η ^ 2 +
          (η' * μ * (1 - σ_C ^ 2) / 2 - c₂ * c₈ * η ^ 3) * c₇ * η ^ 2 +
          (c₂ * c₄ * η ^ 3 + c₆ * η ^ 2 * η' * μ) * c₁₁) := by
  dsimp only
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  set η' := effStepSize η u v
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set c₂ := sdConst2 μ u v; set c₃ := sdConst3Rep n p u v
  set c₄ := sdConst4 L σ_R δ_R2 normR' v; set c₆ := sdConst6 σ_R δ_RC normR' normC'
  set c₇ := sdConst7 n p σ_R δ_R2 normR' v; set c₈ := sdConst8 L σ_C δ_C2 R v
  set c₁₁ := sdConst11 n p σ_C δ_C2 R v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have hη'_pos : 0 < η' := by simp only [η', effStepSize_def]; positivity
  have hc₂_nn : 0 ≤ c₂ := by simp only [c₂, sdConst2_def]; positivity
  have hc₃_nn : 0 ≤ c₃ := by simp only [c₃, sdConst3Rep_def, sdConst3_def]; positivity
  have hc₄_nn : 0 ≤ c₄ := by
    simp only [c₄, sdConst4_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  have hc₆_nn : 0 ≤ c₆ := by
    simp only [c₆, sdConst6_def, sdOpNormT_def]; have := zero_le_one.trans hδRC; positivity
  have hc₇_nn : 0 ≤ c₇ := by
    simp only [c₇, sdConst7_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
  have hc₈_nn : 0 ≤ c₈ := by simp only [c₈, sdConst8_def]; positivity
  have hc₁₁_nn : 0 ≤ c₁₁ := by simp only [c₁₁, sdConst11_def, sdConst11Paper_def]; positivity
  obtain ⟨hA_nn, hdiag_lt, h1mA11_ge, h1mA22_ge, hdet_ge, hdet_pos⟩ :=
    sdPushPull_det_ge_half_of_le hμ hL hσR0 hσR1 hσC0 hσC1 hδR2 hδRC
      R normR' hnormR' normC' u v huTv hη0 hη' hηR hηC hηPoly
  obtain ⟨hA00, _, hA02, hA10, _, hA12, hA20, _, _⟩ :=
    sdTransitionMatrix_entries μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  obtain ⟨hb0, hb1, hb2⟩ := sdNoiseVec_entries n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  set B : Matrix (Fin 3) (Fin 3) ℝ := 1 - A
  have h1mA00 : 1 - A 0 0 = η' * μ := by dsimp only [A]; rw [hA00]; ring
  have h1mA22_le : 1 - A 2 2 ≤ (1 - σ_C ^ 2) / 2 := one_sub_transitionMatrix_22_le h1mC
  have hdet_lb : η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18 ≤ B.det := by
    have hprod := diag_prod_lower_bound hμ hσR0 hσR1 hσC0 hσC1 huTv hη0 h1mA11_ge h1mA22_ge
    have heq : η * sdStepBoundD3 μ σ_R σ_C u v = η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18 := by
      rw [sdStepBoundD3_def]; simp only [η', effStepSize_def]; field_simp [hn_pos.ne']
    change _ ≤ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det
    dsimp only [A]
    linarith
  have hBinv_row1 : (B⁻¹.mulVec b) 1 =
      ((c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - A 2 2)) * c₃ * η ^ 2 * θbar ^ 2 +
        (η' * μ * (1 - A 2 2) - c₂ * c₈ * η ^ 3) * c₇ * η ^ 2 * θbar ^ 2 +
        (c₂ * c₄ * η ^ 3 + c₆ * η ^ 2 * η' * μ) * c₁₁ * θbar ^ 2) / B.det := by
    change (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 1 =
      _ / ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det
    rw [inv_mulVec_one_sub_fin3_1 A b, h1mA00]
    dsimp only [A, b]
    rw [hA02, hA10, hA12, hA20, hb0, hb1, hb2]; ring
  set rhs1 := ((c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - σ_C ^ 2) / 2) * c₃ * η ^ 2 +
    (η' * μ * (1 - σ_C ^ 2) / 2 - c₂ * c₈ * η ^ 3) * c₇ * η ^ 2 +
    (c₂ * c₄ * η ^ 3 + c₆ * η ^ 2 * η' * μ) * c₁₁)
  have hnum_le : (c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - A 2 2)) * c₃ * η ^ 2 * θbar ^ 2 +
      (η' * μ * (1 - A 2 2) - c₂ * c₈ * η ^ 3) * c₇ * η ^ 2 * θbar ^ 2 +
      (c₂ * c₄ * η ^ 3 + c₆ * η ^ 2 * η' * μ) * c₁₁ * θbar ^ 2 ≤ θbar ^ 2 * rhs1 := by
    have ht1 : (c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - A 2 2)) * (c₃ * η ^ 2 * θbar ^ 2) ≤
        (c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * ((1 - σ_C ^ 2) / 2)) * (c₃ * η ^ 2 * θbar ^ 2) := by gcongr
    have ht2 : (η' * μ * (1 - A 2 2) - c₂ * c₈ * η ^ 3) * (c₇ * η ^ 2 * θbar ^ 2) ≤
        (η' * μ * ((1 - σ_C ^ 2) / 2) - c₂ * c₈ * η ^ 3) * (c₇ * η ^ 2 * θbar ^ 2) := by gcongr
    dsimp only [rhs1]; linarith
  have hnum_nn : 0 ≤ θbar ^ 2 * rhs1 := by
    have hdiag_nn : 0 ≤ η' * μ * (1 - A 2 2) - c₂ * c₈ * η ^ 3 := by
      have h11 : 0 < 1 - A 1 1 := sub_pos.mpr (hdiag_lt 1)
      have hdet_sub : (1 - A 1 1) * (η' * μ * (1 - A 2 2) - c₂ * c₈ * η ^ 3) =
          B.det + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 +
            (1 - A 0 0) * A 1 2 * A 2 1 + (1 - A 2 2) * A 0 1 * A 1 0 := by
        have hBdet : B.det = ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det := rfl
        rw [hBdet, det_one_sub_fin3 A, h1mA00, show A 0 2 = c₂ * η from hA02,
          show A 2 0 = c₈ * η ^ 2 from hA20]; ring
      have h01 := hA_nn 0 1; have h02 := hA_nn 0 2; have h10 := hA_nn 1 0
      have h12 := hA_nn 1 2; have h20 := hA_nn 2 0; have h21 := hA_nn 2 1
      have h00 : 0 ≤ 1 - A 0 0 := sub_nonneg.mpr (hdiag_lt 0).le
      have h22 : 0 ≤ 1 - A 2 2 := sub_nonneg.mpr (hdiag_lt 2).le
      exact nonneg_of_mul_nonneg_right (by rw [hdet_sub]; positivity) h11
    have h1' : η' * μ * (1 - A 2 2) ≤ η' * μ * (1 - σ_C ^ 2) / 2 :=
      (mul_le_mul_of_nonneg_left h1mA22_le (mul_nonneg hη'_pos.le hμ.le)).trans_eq (by ring)
    have h2 : 0 ≤ η' * μ * (1 - σ_C ^ 2) / 2 - c₂ * c₈ * η ^ 3 :=
      hdiag_nn.trans (sub_le_sub_right h1' _)
    dsimp only [rhs1]; positivity
  have hden_pos : 0 < η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18 := by positivity
  rw [hBinv_row1]
  calc
    ((c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - A 2 2)) * c₃ * η ^ 2 * θbar ^ 2 +
        (η' * μ * (1 - A 2 2) - c₂ * c₈ * η ^ 3) * c₇ * η ^ 2 * θbar ^ 2 +
        (c₂ * c₄ * η ^ 3 + c₆ * η ^ 2 * η' * μ) * c₁₁ * θbar ^ 2) / B.det
      ≤ (θbar ^ 2 * rhs1) / B.det := div_le_div_of_nonneg_right hnum_le hdet_pos.le
    _ ≤ (θbar ^ 2 * rhs1) / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 18) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hdet_lb
    _ = (18 * θbar ^ 2 / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2))) * rhs1 := by
        field_simp [hη'_pos.ne', hμ.ne', h1mR.ne', h1mC.ne']

private lemma tendsto_sSup_tail_limsup {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    {r C B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hle : ∀ k : ℕ, f k ≤ r ^ k * C + B) :
    (∀ k : ℕ, sSup {x : ℝ | ∃ l : ℕ, k ≤ l ∧ f l = x} ≤ r ^ k * C + B) ∧
    Filter.Tendsto (fun k : ℕ ↦ sSup {x : ℝ | ∃ l : ℕ, k ≤ l ∧ f l = x})
      Filter.atTop (nhds (Filter.limsup f Filter.atTop)) ∧
    Filter.limsup f Filter.atTop ≤ B := by
  let S : ℕ → ℝ := fun k ↦ sSup {x : ℝ | ∃ l : ℕ, k ≤ l ∧ f l = x}
  have hmem (k : ℕ) : f k ∈ {x : ℝ | ∃ l : ℕ, k ≤ l ∧ f l = x} := ⟨k, le_rfl, rfl⟩
  have hne (k : ℕ) : ({x : ℝ | ∃ l : ℕ, k ≤ l ∧ f l = x}).Nonempty := ⟨f k, hmem k⟩
  have hbdd (k : ℕ) : BddAbove {x : ℝ | ∃ l : ℕ, k ≤ l ∧ f l = x} := by
    refine ⟨r ^ k * C + B, ?_⟩
    rintro x ⟨l, hl, rfl⟩
    have hpow : r ^ l ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le hl
    exact (hle l).trans (add_le_add (mul_le_mul_of_nonneg_right hpow hC) le_rfl)
  have hS_ub (k : ℕ) : S k ≤ r ^ k * C + B := by
    refine csSup_le (hne k) ?_
    rintro x ⟨l, hl, rfl⟩
    have hpow : r ^ l ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le hl
    exact (hle l).trans (add_le_add (mul_le_mul_of_nonneg_right hpow hC) le_rfl)
  have hS_nn (k : ℕ) : 0 ≤ S k := (hf_nn k).trans (le_csSup (hbdd k) (hmem k))
  have hS_anti : Antitone S := fun k₁ k₂ hk ↦
    csSup_le_csSup (hbdd k₁) (hne k₂) (fun x ⟨l, hl, hx⟩ ↦ ⟨l, hk.trans hl, hx⟩)
  have hS_bdd : BddBelow (Set.range S) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hS_nn k⟩
  have htend : Filter.Tendsto S Filter.atTop (nhds (⨅ k : ℕ, S k)) :=
    tendsto_atTop_ciInf hS_anti hS_bdd
  have h_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hf_nn
  have hlimsup_le_S (k : ℕ) : Filter.limsup f Filter.atTop ≤ S k := by
    refine Filter.limsup_le_of_le h_cobdd (Filter.eventually_atTop.mpr ⟨k, fun l hl ↦ ?_⟩)
    exact le_csSup (hbdd k) ⟨l, hl, rfl⟩
  have hlimsup_eq : (⨅ k : ℕ, S k) = Filter.limsup f Filter.atTop := by
    refine le_antisymm ?_ (le_ciInf hlimsup_le_S)
    have hne_limsup : ({a : ℝ | ∀ᶠ n in Filter.atTop, f n ≤ a}).Nonempty := by
      refine ⟨C + B, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
      have hpow : r ^ n ≤ 1 := by
        simpa using pow_le_pow_of_le_one hr0 hr1.le (Nat.zero_le n)
      exact (hle n).trans (add_le_add (mul_le_of_le_one_left hC hpow) le_rfl)
    refine le_csInf hne_limsup fun a ha ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
    exact (ciInf_le hS_bdd N).trans (csSup_le (hne N) fun x ⟨l, hl, hx⟩ ↦ hx ▸ hN l hl)
  have htend_limsup : Filter.Tendsto S Filter.atTop (nhds (Filter.limsup f Filter.atTop)) :=
    hlimsup_eq ▸ htend
  have hlimsup_le_B : Filter.limsup f Filter.atTop ≤ B := by
    have hbound_tend : Filter.Tendsto (fun k : ℕ ↦ r ^ k * C + B) Filter.atTop (nhds (0 * C + B)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C).add_const B
    rw [zero_mul, zero_add] at hbound_tend
    exact ge_of_tendsto hbound_tend (Filter.eventually_atTop.mpr ⟨0, fun k _ ↦
      (hlimsup_le_S k).trans (hS_ub k)⟩)
  exact ⟨hS_ub, htend_limsup, hlimsup_le_B⟩

/-- End-to-end Theorem 1 (`\label{th1}`) directly from Assumptions 1–3
(`IsStrongConvexSmoothCost`, `IsValidWeightMatrices`, `CommonSpanningRoot`):
extracts the canonical eigenvectors `u, v`, contracting norms `normR', normC'`, contraction
rates `σ_R, σ_C ∈ (0, 1)`, norm-equivalence constants `δ_R2, δ_RC, δ_C2 ≥ 1`, and step-size
threshold `sdStepBound > 0`, and for every `0 < η` with `effStepSize η u v < 1 / (μ + L)` and
`η ≤ sdStepBound465 ...` establishes `0 < A.realSpectralRadius < 1`, a positive Perron
eigenvector `w`, uniform finite-horizon linear convergence at the exact rate
`A.realSpectralRadius ^ k`, tail-supremum convergence to `limsup`, steady-state asymptotic
bounds `(I - A)⁻¹ b`, and closed-form bounds `(25)` and `(26)`. -/
theorem sdPushPull_convergence_of_assumptions {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hValid : IsValidWeightMatrices R Ctilde α β)
    (hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β))
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) :
    ∃ (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
      (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
      (σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ),
      (∀ i : Fin n, 0 ≤ u i) ∧
      (∀ j : Fin n, ∑ i : Fin n, u i * R i j = u j) ∧
      (∑ i : Fin n, u i = (n : ℝ)) ∧
      (∀ a : Fin n ⊕ Fin n, 0 ≤ v a) ∧
      (∀ a : Fin n ⊕ Fin n,
        ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a) ∧
      (∑ a : Fin n ⊕ Fin n, v a = (n : ℝ)) ∧
      0 < ∑ i : Fin n, u i * v (Sum.inl i) ∧
      IsVectorNorm normR' ∧ IsVectorNorm normC' ∧
      0 < σ_R ∧ σ_R < 1 ∧ 0 < σ_C ∧ σ_C < 1 ∧
      1 ≤ δ_R2 ∧ 1 ≤ δ_RC ∧ 1 ≤ δ_C2 ∧
      (∀ x : Fin n → ℝ, l2VecNorm x ≤ normR' x ∧ normR' x ≤ δ_R2 * l2VecNorm x) ∧
      (∀ y : Fin n ⊕ Fin n → ℝ, l2VecNorm y ≤ normC' y ∧ normC' y ≤ δ_C2 * l2VecNorm y) ∧
      (∀ y : Fin n ⊕ Fin n → ℝ, normR' (fun i ↦ y (Sum.inl i)) ≤ δ_RC * normC' y) ∧
      (∀ x : Fin n → ℝ,
        normR' ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
          σ_R * normR' x) ∧
      (∀ y : Fin n ⊕ Fin n → ℝ,
        normC' ((stateDecompMatrix Ctilde α β -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
          σ_C * normC' y) ∧
      0 < sdStepBound μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v ∧
      ∀ {η : ℝ}, 0 < η → effStepSize η u v < 1 / (μ + L) →
        η ≤ sdStepBound465 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v →
        let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
        let b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
        let η' := effStepSize η u v
        let θbar := Finset.univ.sup' Finset.univ_nonempty θ
        let c₁ := sdConst1 μ L u v
        let c₂ := sdConst2 μ u v
        let c₃ := sdConst3Rep n p u v
        let c₄ := sdConst4 L σ_R δ_R2 normR' v
        let c₆ := sdConst6 σ_R δ_RC normR' normC'
        let c₇ := sdConst7 n p σ_R δ_R2 normR' v
        let c₈ := sdConst8 L σ_C δ_C2 R v
        let c₉ := sdConst9 L σ_C δ_C2 R v
        let c₁₁ := sdConst11 n p σ_C δ_C2 R v
        let V (K k : ℕ) (i : Fin 3) : ℝ :=
          ∫ ξ, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (extendHorizonNoise ξ) k i ∂(noiseHorizonMeasure (p := p) θ K)
        0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧
        ∃ (w : Fin 3 → ℝ) (C₀ : ℝ),
          (∀ i : Fin 3, 0 < w i) ∧ A.mulVec w = A.realSpectralRadius • w ∧ 0 ≤ C₀ ∧
          (∀ (K k : ℕ), k ≤ K → ∀ i : Fin 3,
            V K k i ≤ A.realSpectralRadius ^ k * C₀ * w i +
              (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) i) ∧
          (∀ i : Fin 3, ∀ k : ℕ,
            sSup {x : ℝ | ∃ l : ℕ, k ≤ l ∧ V l l i = x} ≤
              A.realSpectralRadius ^ k * C₀ * w i +
                (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) i) ∧
          (∀ i : Fin 3,
            Filter.Tendsto (fun k ↦ sSup {x : ℝ | ∃ l : ℕ, k ≤ l ∧ V l l i = x})
              Filter.atTop (nhds (Filter.limsup (fun k ↦ V k k i) Filter.atTop))) ∧
          (∀ i : Fin 3,
            Filter.limsup (fun k ↦ V k k i) Filter.atTop ≤
              (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) i) ∧
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 0 ≤
            (18 * θbar ^ 2 / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2))) *
              (((1 - σ_R ^ 2) * (1 - σ_C ^ 2) / 4 - c₆ * c₉ * η ^ 2) * c₃ * η ^ 2 +
                (c₂ * c₉ + c₁ * (1 - σ_C ^ 2) / 2) * c₇ * η ^ 3 +
                (c₁ * c₆ * η ^ 3 + c₂ * η * (1 - σ_R ^ 2) / 2) * c₁₁) ∧
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) - A)⁻¹.mulVec b) 1 ≤
            (18 * θbar ^ 2 / (η' * μ * (1 - σ_R ^ 2) * (1 - σ_C ^ 2))) *
              ((c₆ * c₈ * η ^ 4 + c₄ * η ^ 2 * (1 - σ_C ^ 2) / 2) * c₃ * η ^ 2 +
                (η' * μ * (1 - σ_C ^ 2) / 2 - c₂ * c₈ * η ^ 3) * c₇ * η ^ 2 +
                (c₂ * c₄ * η ^ 3 + c₆ * η ^ 2 * η' * μ) * c₁₁) := by
  obtain ⟨⟨u, ⟨hunn, huR, huSum⟩, _⟩, _⟩ := existsUnique_left_eigenvector_R hValid hRoot
  obtain ⟨⟨v, ⟨hvnn, hvC, hvSum⟩, _⟩, _⟩ := existsUnique_right_eigenvector_C hValid hRoot
  have huTv := u_dot_Tv_pos hValid hRoot hunn huR huSum hvnn hvC hvSum
  obtain ⟨_, hnormR_ex⟩ := exists_contracting_norm_R hValid hRoot hunn huR huSum
  obtain ⟨normR₀, σ_R₀, hnormR₀, _, hσR1₀, _, _, hcontrR₀⟩ := hnormR_ex zero_lt_one
  obtain ⟨_, hnormC_ex⟩ := exists_contracting_norm_C hValid hRoot hvnn hvC hvSum
  obtain ⟨normC₀, σ_C₀, hnormC₀, _, hσC1₀, _, _, hcontrC₀⟩ := hnormC_ex zero_lt_one
  let σ_R : ℝ := max σ_R₀ (1 / 2)
  let σ_C : ℝ := max σ_C₀ (1 / 2)
  have hσR_pos : 0 < σ_R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hσR1 : σ_R < 1 := max_lt hσR1₀ (by norm_num)
  have hσC_pos : 0 < σ_C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hσC1 : σ_C < 1 := max_lt hσC1₀ (by norm_num)
  obtain ⟨normR', normC', _, δ_C2₀, δ_RC₀, δ_R2₀, hnormR', hnormC',
    ⟨cR, hcR, hR'_eq⟩, ⟨cC, hcC, hC'_eq⟩, _, _, _, _, hbC', hbR', hRC_map₀, _, _⟩ :=
    exists_norm_equivalence_constants hnormR₀ hnormC₀
  let δ_R2 := max 1 δ_R2₀; let δ_RC := max 1 δ_RC₀; let δ_C2 := max 1 δ_C2₀
  have hδR2 : 1 ≤ δ_R2 := le_max_left 1 δ_R2₀
  have hδRC : 1 ≤ δ_RC := le_max_left 1 δ_RC₀
  have hδC2 : 1 ≤ δ_C2 := le_max_left 1 δ_C2₀
  have hcontrR : ∀ x : Fin n → ℝ,
      normR' ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤ σ_R * normR' x := by
    intro x; rw [hR'_eq]
    calc
      cR * normR₀ ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
          cR * (σ_R₀ * normR₀ x) := mul_le_mul_of_nonneg_left (hcontrR₀ x) hcR.le
      _ ≤ cR * (σ_R * normR₀ x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnormR₀.nonneg x)) hcR.le
      _ = σ_R * (cR * normR₀ x) := by ring
  have hcontrC : ∀ y : Fin n ⊕ Fin n → ℝ,
      normC' ((stateDecompMatrix Ctilde α β -
        (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * normC' y := by
    intro y; rw [hC'_eq]
    calc
      cC * normC₀ ((stateDecompMatrix Ctilde α β -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
          cC * (σ_C₀ * normC₀ y) := mul_le_mul_of_nonneg_left (hcontrC₀ y) hcC.le
      _ ≤ cC * (σ_C * normC₀ y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnormC₀.nonneg y)) hcC.le
      _ = σ_C * (cC * normC₀ y) := by ring
  have hRC_map : ∀ y : Fin n ⊕ Fin n → ℝ, normR' (fun i ↦ y (Sum.inl i)) ≤ δ_RC * normC' y :=
    fun y ↦ (hRC_map₀ y).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 δ_RC₀) (hnormC'.nonneg y))
  have hR2_eqv : ∀ x : Fin n → ℝ, l2VecNorm x ≤ normR' x ∧ normR' x ≤ δ_R2 * l2VecNorm x :=
    fun x ↦ ⟨(hbR' x).2, (hbR' x).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 δ_R2₀) (l2VecNorm_nonneg x))⟩
  have hC2_up : ∀ y : Fin n ⊕ Fin n → ℝ, normC' y ≤ δ_C2 * l2VecNorm y :=
    fun y ↦ (hbC' y).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 δ_C2₀) (l2VecNorm_nonneg y))
  have hC2_eqv : ∀ y : Fin n ⊕ Fin n → ℝ,
      l2VecNorm y ≤ normC' y ∧ normC' y ≤ δ_C2 * l2VecNorm y :=
    fun y ↦ ⟨(hbC' y).2, hC2_up y⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμ := hCost.1; have hL := hCost.2.1
  have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
  have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
  have hvT_pos : 0 < normR' (fun i ↦ v (Sum.inl i)) := hnormR'.pos_of_ne_zero fun h0 ↦ by
    have : ∑ i : Fin n, u i * v (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [congrFun h0 i]
    linarith
  have hQC_pos : 0 < inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
      (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) :=
    lt_of_lt_of_le zero_lt_one (one_le_inducedOpNorm_Q_C (n := n) v)
  have hRT_pos : 0 < inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n) :=
    lt_of_lt_of_le zero_lt_one (one_le_inducedOpNorm_RT hValid.1)
  have hv_pos : 0 < l2VecNorm v := IsVectorNorm.l2VecNorm.pos_of_ne_zero fun h0 ↦ by
    have : ∑ a : Fin n ⊕ Fin n, v a = 0 := by simp [h0]
    linarith [hn_pos, hvSum]
  have hc₅_pos : 0 < 6 * sdConst5 L σ_R δ_R2 normR' v := by rw [sdConst5_def]; positivity
  have hc₁₀_pos : 0 < 6 * sdConst10 L σ_C δ_C2 R v := by rw [sdConst10_def]; positivity
  set d₁ := sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v
  set d₂ := sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set d₃ := sdStepBoundD3 μ σ_R σ_C u v
  have hd₁ : 0 ≤ d₁ := by
    rw [show d₁ = _ from sdStepBoundD1_def ..]
    simp only [sdConst1_def, sdConst6_def, sdOpNormT_def, sdConst8_def]; positivity
  have hd₂_pos : 0 < d₂ := by
    have hT_pos := sdOpNormT_pos hnormR' hnormC'
    have hc₆_pos : 0 < sdConst6 σ_R δ_RC normR' normC' := by rw [sdConst6_def]; positivity
    have hc₉_pos : 0 < sdConst9 L σ_C δ_C2 R v := by
      rw [sdConst9_def]
      have hR1_nn : 0 ≤ inducedOpNorm l2VecNorm (R - 1) :=
        inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm (R - 1)
      positivity
    have hc₁ : 0 ≤ sdConst1 μ L u v := by simp only [sdConst1_def]; positivity
    have hc₂ : 0 ≤ sdConst2 μ u v := by simp only [sdConst2_def]; positivity
    have hc₄ : 0 ≤ sdConst4 L σ_R δ_R2 normR' v := by simp only [sdConst4_def]; positivity
    have hc₈ : 0 ≤ sdConst8 L σ_C δ_C2 R v := by simp only [sdConst8_def]; positivity
    rw [show d₂ = _ from sdStepBoundD2_def ..]
    positivity
  have hd₃ : 0 < d₃ := by rw [show d₃ = _ from sdStepBoundD3_def ..]; positivity
  refine ⟨u, v, normR', normC', σ_R, σ_C, δ_R2, δ_RC, δ_C2,
    hunn, huR, huSum, hvnn, hvC, hvSum, huTv, hnormR', hnormC',
    hσR_pos, hσR1, hσC_pos, hσC1, hδR2, hδRC, hδC2,
    hR2_eqv, hC2_eqv, hRC_map, hcontrR, hcontrC, ?_, fun {η} hη0 hη' hη_bd ↦ ?_⟩
  · rw [sdStepBound_def]; dsimp only
    refine lt_min (div_pos hn_pos (mul_pos huTv (add_pos hμ hL)))
      (lt_min (Real.sqrt_pos.mpr (div_pos h1mR hc₅_pos))
        (lt_min (Real.sqrt_pos.mpr (div_pos h1mC hc₁₀_pos)) (Real.sqrt_pos.mpr ?_)))
    have hs_pos : 0 < Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃) := Real.sqrt_pos.mpr (by positivity)
    exact div_pos (mul_pos two_pos hd₃) (add_pos hd₂_pos hs_pos)
  · rw [sdStepBound465_def] at hη_bd; dsimp only at hη_bd
    have hη2 : η ≤ Real.sqrt ((1 - σ_R ^ 2) / (6 * sdConst5 L σ_R δ_R2 normR' v)) :=
      hη_bd.trans (min_le_left _ _)
    have hη3 : η ≤ Real.sqrt ((1 - σ_C ^ 2) / (6 * sdConst10 L σ_C δ_C2 R v)) :=
      hη_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη4 : η ≤ Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))) :=
      hη_bd.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 ≤ 1 - σ_R ^ 2 := by
      have h1 := mul_self_le_mul_self hη0.le hη2
      rw [← sq, Real.mul_self_sqrt (div_nonneg h1mR.le hc₅_pos.le)] at h1
      exact (le_div_iff₀' hc₅_pos).mp h1
    have hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 ≤ 1 - σ_C ^ 2 := by
      have h1 := mul_self_le_mul_self hη0.le hη3
      rw [← sq, Real.mul_self_sqrt (div_nonneg h1mC.le hc₁₀_pos.le)] at h1
      exact (le_div_iff₀' hc₁₀_pos).mp h1
    have hηPoly : d₁ * η ^ 4 + d₂ * η ^ 2 ≤ d₃ :=
      sdStepBound_implies_poly_le hd₁ hd₂_pos.le hd₃ (by linarith) hη0.le hη4
    obtain ⟨hr_pos, hr_lt1, w, C₀, hw_pos, hAw, hC₀_nn, hconv⟩ :=
      sdPushPull_linear_convergence hCost hValid hunn huR huSum hvC hvSum huTv
        hη0 hη' x₀ y₀α y₀β hnormR' (fun x ↦ (hbR' x).2) hnormC' (fun y ↦ (hbC' y).2)
        hσR_pos hσR1 hσC_pos hσC1 hδR2 hδRC hδC2 hcontrR hcontrC hC2_up hηR hηC hηPoly hθ
    have hbound1 := sdPushPull_steadyState_bound1 (p := p) hμ hL hσR_pos.le hσR1 hσC_pos.le
      hσC1 hδR2 hδRC hδC2 R normR' hnormR' normC' u v huTv hη0 hη' hηR hηC hηPoly θ
    have hbound2 := sdPushPull_steadyState_bound2 (p := p) hμ hL hσR_pos.le hσR1 hσC_pos.le
      hσC1 hδR2 hδRC hδC2 R normR' hnormR' normC' u v huTv hη0 hη' hηR hηC hηPoly θ
    have hV_nn (k : ℕ) (i : Fin 3) :
        0 ≤ ∫ ξ, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise ξ) k i ∂(noiseHorizonMeasure (p := p) θ k) := by
      refine integral_nonneg fun ξ ↦ ?_; rw [sdLyapVec_def]
      fin_cases i <;> [change 0 ≤ ‖_‖ ^ 2; change 0 ≤ (_) ^ 2; change 0 ≤ (_) ^ 2] <;> positivity
    have htail (i : Fin 3) :=
      tendsto_sSup_tail_limsup (fun k ↦ hV_nn k i) hr_pos.le hr_lt1
        (mul_nonneg hC₀_nn (hw_pos i).le)
        (fun k ↦ (hconv k k le_rfl i).trans_eq (by rw [mul_assoc]))
    exact ⟨hr_pos, hr_lt1, w, C₀, hw_pos, hAw, hC₀_nn,
      fun K k hk i ↦ hconv K k hk i,
      fun i k ↦ ((htail i).1 k).trans_eq (by rw [← mul_assoc]),
      fun i ↦ (htail i).2.1,
      fun i ↦ (htail i).2.2,
      hbound1, hbound2⟩

end Theorem1

end Papers.arxiv_2107_04370
