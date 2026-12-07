module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Minimization of Stochastic
   First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization",
   arXiv:2112.07163 (v2), https://arxiv.org/abs/2112.07163. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07163.Defs
import Mathlib.Analysis.Real.Sqrt

/-!
# Non-Bias-Corrected Adaptive Preconditioner Families (Table 1)

Formalization of the SGD, Momentum, AMSGrad, and AMSBound preconditioner families from Table 1
(`table:ex`) of `arXiv:2112.07163v2`, together with coordinate-wise clipping monotonicity, strict
positivity, condition `(A1)` monotonicity, and condition `(A2)` expectation bounds.

## Main declarations

* `le_clip`, `clip_mono`: lower bound and monotonicity of coordinate-wise clipping `C(x, l, u)`.
* `identityPrecondDiag`: identity diagonal preconditioner `H_k = I_d` for SGD and Momentum, with
  positivity, `(A1)`, and `(A2)` (`H_i = 1`).
* `amsgradV`, `amsgradVHat`, `amsgradHDiag`: AMSGrad second-moment accumulator, running maximum,
  and preconditioner diagonal `√(v̂_{k,i})`, with positivity, `(A1)`, and `(A2)` (`H_i = √M`).
* `amsboundHDiag`: AMSBound clipped inverse preconditioner diagonal, with positivity, `(A1)`,
  and `(A2)` (`H_i = l_*⁻¹`).

## Source correspondence

* Section 2.2 (`iiduka2021.tex`, lines 233--241, 271--320, Table 1 `table:ex`): `le_clip`,
  `clip_mono`, `identityPrecondDiag`, `amsgradV`, `amsgradVHat`, `amsgradHDiag`, `amsboundHDiag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

section ClipMonotonicity

/-- Lower bound `l ≤ C(x, l, u)` for the clipping operator when `l ≤ u`. -/
theorem le_clip {x l u : ℝ} (hlu : l ≤ u) : l ≤ clip x l u := by
  by_cases h1 : x < l
  · rw [clip_of_lt h1]
  · by_cases h2 : u < x
    · rw [clip_of_gt hlu h2]; exact hlu
    · rw [clip_of_mem_Icc ⟨not_lt.mp h1, not_lt.mp h2⟩]; exact not_lt.mp h1

/-- Monotonicity of the coordinate-wise clipping operator `clip` in its argument and bounds. -/
theorem clip_mono {x₁ x₂ l₁ l₂ u₁ u₂ : ℝ}
    (hx : x₁ ≤ x₂) (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂) (hlu₁ : l₁ ≤ u₁) (hlu₂ : l₂ ≤ u₂) :
    clip x₁ l₁ u₁ ≤ clip x₂ l₂ u₂ := by
  by_cases h1 : x₁ < l₁
  · rw [clip_of_lt h1]
    by_cases h2 : x₂ < l₂
    · have hrhs : clip x₂ l₂ u₂ = l₂ := clip_of_lt h2
      rw [hrhs]; exact hl
    · by_cases h3 : u₂ < x₂
      · have hrhs : clip x₂ l₂ u₂ = u₂ := clip_of_gt hlu₂ h3
        rw [hrhs]; exact le_trans hl hlu₂
      · have hrhs : clip x₂ l₂ u₂ = x₂ := clip_of_mem_Icc ⟨not_lt.mp h2, not_lt.mp h3⟩
        rw [hrhs]; exact le_trans hl (not_lt.mp h2)
  · by_cases h1u : u₁ < x₁
    · rw [clip_of_gt hlu₁ h1u]
      have hu1x2 : u₁ < x₂ := lt_of_lt_of_le h1u hx
      by_cases h2 : x₂ < l₂
      · have hrhs : clip x₂ l₂ u₂ = l₂ := clip_of_lt h2
        rw [hrhs]; exact le_of_lt (lt_trans hu1x2 h2)
      · by_cases h3 : u₂ < x₂
        · have hrhs : clip x₂ l₂ u₂ = u₂ := clip_of_gt hlu₂ h3
          rw [hrhs]; exact hu
        · have hrhs : clip x₂ l₂ u₂ = x₂ := clip_of_mem_Icc ⟨not_lt.mp h2, not_lt.mp h3⟩
          rw [hrhs]; exact le_of_lt hu1x2
    · rw [clip_of_mem_Icc ⟨not_lt.mp h1, not_lt.mp h1u⟩]
      by_cases h2 : x₂ < l₂
      · have hrhs : clip x₂ l₂ u₂ = l₂ := clip_of_lt h2
        rw [hrhs]; exact le_trans hx (le_of_lt h2)
      · by_cases h3 : u₂ < x₂
        · have hrhs : clip x₂ l₂ u₂ = u₂ := clip_of_gt hlu₂ h3
          rw [hrhs]; exact le_trans (not_lt.mp h1u) hu
        · have hrhs : clip x₂ l₂ u₂ = x₂ := clip_of_mem_Icc ⟨not_lt.mp h2, not_lt.mp h3⟩
          rw [hrhs]; exact hx

end ClipMonotonicity

section SGDAndMomentum

/-- Identity preconditioner diagonal `h_{k,i} = 1` (`H_k = I_d`) used by SGD (`β = γ = 0`)
and Momentum (`γ = 0`). -/
def identityPrecondDiag {d : ℕ} {Ω : Type*} (_k : ℕ) (_ω : Ω) (_i : Fin d) : ℝ := 1

/-- Unfolding lemma for `identityPrecondDiag`. -/
theorem identityPrecondDiag_def {d : ℕ} {Ω : Type*} :
    (identityPrecondDiag : ℕ → Ω → Fin d → ℝ) = fun _ _ _ ↦ 1 := by
  unfold identityPrecondDiag; rfl

@[simp]
theorem identityPrecondDiag_apply {d : ℕ} {Ω : Type*} (k : ℕ) (ω : Ω) (i : Fin d) :
    identityPrecondDiag k ω i = 1 := by unfold identityPrecondDiag; rfl

theorem identityPrecondDiag_pos {d : ℕ} {Ω : Type*} (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < identityPrecondDiag k ω i := by simp

theorem identityPrecondDiag_mono {d : ℕ} {Ω : Type*} (k : ℕ) (ω : Ω) (i : Fin d) :
    identityPrecondDiag k ω i ≤ identityPrecondDiag (k + 1) ω i := by simp

/-- SGD (`β = γ = 0`) and Momentum (`γ = 0`) with `H_k = I_d` satisfy condition `(A1)`. -/
theorem identityPrecondDiag_satisfiesA1 {d b : ℕ} {Ω Ξ : Type*}
    (opt : DeepLearningOptimizer d b Ω Ξ)
    (hh : ∀ k ω i, opt.hDiag k ω i = identityPrecondDiag k ω i) :
    opt.SatisfiesA1 := by
  rw [opt.satisfiesA1_iff]
  intro k ω i
  rw [hh k ω i, hh (k + 1) ω i]
  exact identityPrecondDiag_mono k ω i

/-- SGD (`β = γ = 0`) and Momentum (`γ = 0`) with `H_k = I_d` satisfy condition `(A2)` with
`H_i = 1` on any probability space. -/
theorem identityPrecondDiag_satisfiesA2 {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (opt : DeepLearningOptimizer d b Ω Ξ)
    (hh : ∀ k ω i, opt.hDiag k ω i = identityPrecondDiag k ω i) :
    opt.SatisfiesA2 μ (fun _ ↦ 1) := by
  rw [opt.satisfiesA2_iff]
  refine ⟨fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro k i
    have hfn : (fun ω ↦ opt.hDiag k ω i) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by simp [hh]
    rw [hfn]
    exact integrable_const 1
  · intro k i
    have hfn : (fun ω ↦ opt.hDiag k ω i) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by simp [hh]
    rw [hfn]
    simp

end SGDAndMomentum

section AMSGrad

/-- AMSGrad exponential moving average `v_k` of squared batch gradients `p_k = g_k ⊙ g_k`. -/
noncomputable def amsgradV {d : ℕ} {Ω : Type*} (η : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → Fin d → ℝ
  | 0, ω, i => η * vInit i + (1 - η) * hadamardSq (g 0 ω) i
  | k + 1, ω, i => η * amsgradV η vInit g k ω i + (1 - η) * hadamardSq (g (k + 1) ω) i

@[simp]
theorem amsgradV_zero {d : ℕ} {Ω : Type*} (η : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin d) :
    amsgradV η vInit g 0 ω i = η * vInit i + (1 - η) * hadamardSq (g 0 ω) i := by
  unfold amsgradV; rfl

@[simp]
theorem amsgradV_succ {d : ℕ} {Ω : Type*} (η : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsgradV η vInit g (k + 1) ω i =
      η * amsgradV η vInit g k ω i + (1 - η) * hadamardSq (g (k + 1) ω) i := by
  simp only [amsgradV]

/-- AMSGrad coordinate-wise running maximum `v̂_k = max(v̂_{k-1}, v_k)`. -/
noncomputable def amsgradVHat {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → Fin d → ℝ
  | 0, ω, i => max (vHatInit i) (amsgradV η vInit g 0 ω i)
  | k + 1, ω, i => max (amsgradVHat η vInit vHatInit g k ω i) (amsgradV η vInit g (k + 1) ω i)

@[simp]
theorem amsgradVHat_zero {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin d) :
    amsgradVHat η vInit vHatInit g 0 ω i = max (vHatInit i) (amsgradV η vInit g 0 ω i) := by
  unfold amsgradVHat; rfl

@[simp]
theorem amsgradVHat_succ {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsgradVHat η vInit vHatInit g (k + 1) ω i =
      max (amsgradVHat η vInit vHatInit g k ω i) (amsgradV η vInit g (k + 1) ω i) := by
  simp only [amsgradVHat]

/-- AMSGrad diagonal preconditioner entries `h_{k,i} = √(v̂_{k,i})`. -/
noncomputable def amsgradHDiag {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  Real.sqrt (amsgradVHat η vInit vHatInit g k ω i)

/-- Unfolding lemma for `amsgradHDiag`. -/
theorem amsgradHDiag_def {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsgradHDiag η vInit vHatInit g k ω i =
      Real.sqrt (amsgradVHat η vInit vHatInit g k ω i) := by unfold amsgradHDiag; rfl

@[simp]
theorem amsgradHDiag_apply {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsgradHDiag η vInit vHatInit g k ω i =
      Real.sqrt (amsgradVHat η vInit vHatInit g k ω i) := by unfold amsgradHDiag; rfl

theorem amsgradV_nonneg {d : ℕ} {Ω : Type*} {η : ℝ} {vInit : Fin d → ℝ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hv : ∀ i, 0 ≤ vInit i) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 ≤ amsgradV η vInit g k ω i := by
  induction k with
  | zero =>
    simp only [amsgradV_zero, hadamardSq_apply]
    exact add_nonneg (mul_nonneg hη₀ (hv i)) (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg _))
  | succ k ih =>
    simp only [amsgradV_succ, hadamardSq_apply]
    exact add_nonneg (mul_nonneg hη₀ ih) (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg _))

theorem amsgradVHat_pos {d : ℕ} {Ω : Type*} {η : ℝ} {vInit vHatInit : Fin d → ℝ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat : ∀ i, 0 < vHatInit i) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < amsgradVHat η vInit vHatInit g k ω i := by
  induction k with
  | zero =>
    simp only [amsgradVHat_zero]
    exact lt_of_lt_of_le (hvHat i) (le_max_left _ _)
  | succ k ih =>
    simp only [amsgradVHat_succ]
    exact lt_of_lt_of_le ih (le_max_left _ _)

/-- Strict positivity `h_{k,i} > 0` for AMSGrad. -/
theorem amsgradHDiag_pos {d : ℕ} {Ω : Type*} {η : ℝ} {vInit vHatInit : Fin d → ℝ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat : ∀ i, 0 < vHatInit i) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < amsgradHDiag η vInit vHatInit g k ω i := by
  rw [amsgradHDiag_def, Real.sqrt_pos]
  exact amsgradVHat_pos g hvHat k ω i

/-- Coordinate-wise monotonicity `h_{k,i} ≤ h_{k+1,i}` for AMSGrad (`(A1)`). -/
theorem amsgradHDiag_mono {d : ℕ} {Ω : Type*} (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsgradHDiag η vInit vHatInit g k ω i ≤ amsgradHDiag η vInit vHatInit g (k + 1) ω i := by
  rw [amsgradHDiag_def, amsgradHDiag_def]
  exact Real.sqrt_le_sqrt (le_max_left _ _)

/-- AMSGrad satisfies condition `(A1)`. -/
theorem amsgradHDiag_satisfiesA1 {d b : ℕ} {Ω Ξ : Type*}
    (opt : DeepLearningOptimizer d b Ω Ξ) (η : ℝ) (vInit vHatInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hh : ∀ k ω i, opt.hDiag k ω i = amsgradHDiag η vInit vHatInit g k ω i) :
    opt.SatisfiesA1 := by
  rw [opt.satisfiesA1_iff]
  intro k ω i
  rw [hh k ω i, hh (k + 1) ω i]
  exact amsgradHDiag_mono η vInit vHatInit g k ω i

theorem amsgradV_le_of_bound {d : ℕ} {Ω : Type*} {η M : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hv : vInit i ≤ M)
    (hg : ∀ k ω, (g k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    amsgradV η vInit g k ω i ≤ M := by
  induction k with
  | zero =>
    simp only [amsgradV_zero, hadamardSq_apply]
    have h1 : η * vInit i ≤ η * M := mul_le_mul_of_nonneg_left hv hη₀
    have h2 : (1 - η) * (g 0 ω i) ^ 2 ≤ (1 - η) * M :=
      mul_le_mul_of_nonneg_left (hg 0 ω) (sub_nonneg.mpr hη₁)
    linarith
  | succ k ih =>
    simp only [amsgradV_succ, hadamardSq_apply]
    have h1 : η * amsgradV η vInit g k ω i ≤ η * M := mul_le_mul_of_nonneg_left ih hη₀
    have h2 : (1 - η) * (g (k + 1) ω i) ^ 2 ≤ (1 - η) * M :=
      mul_le_mul_of_nonneg_left (hg (k + 1) ω) (sub_nonneg.mpr hη₁)
    linarith

theorem amsgradVHat_le_of_bound {d : ℕ} {Ω : Type*} {η M : ℝ} {vInit vHatInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hv : vInit i ≤ M) (hvHat : vHatInit i ≤ M)
    (hg : ∀ k ω, (g k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    amsgradVHat η vInit vHatInit g k ω i ≤ M := by
  induction k with
  | zero =>
    simp only [amsgradVHat_zero]
    exact max_le hvHat (amsgradV_le_of_bound hη₀ hη₁ hv hg 0 ω)
  | succ k ih =>
    simp only [amsgradVHat_succ]
    exact max_le ih (amsgradV_le_of_bound hη₀ hη₁ hv hg (k + 1) ω)

/-- Uniform upper bound `h_{k,i} ≤ √M` for AMSGrad under bounded squared batch gradients,
verifying condition `(A2)` with `H_i = √M`. -/
theorem amsgradHDiag_le_sqrt_of_bound {d : ℕ} {Ω : Type*} {η M : ℝ} {vInit vHatInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hv : vInit i ≤ M) (hvHat : vHatInit i ≤ M)
    (hg : ∀ k ω, (g k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    amsgradHDiag η vInit vHatInit g k ω i ≤ Real.sqrt M := by
  rw [amsgradHDiag_def]
  exact Real.sqrt_le_sqrt (amsgradVHat_le_of_bound hη₀ (le_of_lt hη₁) hv hvHat hg k ω)

/-- AMSGrad satisfies condition `(A2)` with `H_i = √M` on any probability space when the
diagonal entries are integrable. -/
theorem amsgradHDiag_satisfiesA2 {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (opt : DeepLearningOptimizer d b Ω Ξ) {η M : ℝ} {vInit vHatInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hv : ∀ i, vInit i ≤ M) (hvHat : ∀ i, vHatInit i ≤ M)
    (hg : ∀ k ω i, (g k ω i) ^ 2 ≤ M)
    (hint : ∀ k i, Integrable (fun ω ↦ opt.hDiag k ω i) μ)
    (hh : ∀ k ω i, opt.hDiag k ω i = amsgradHDiag η vInit vHatInit g k ω i) :
    opt.SatisfiesA2 μ (fun _ ↦ Real.sqrt M) := by
  rw [opt.satisfiesA2_iff]
  refine ⟨fun _ ↦ Real.sqrt_pos.mpr hM, hint, fun k i ↦ ?_⟩
  have hle : (fun ω ↦ opt.hDiag k ω i) ≤ fun _ ↦ Real.sqrt M := fun ω ↦ by
    dsimp only
    rw [hh k ω i]
    exact amsgradHDiag_le_sqrt_of_bound hη₀ hη₁ (hv i) (hvHat i) (fun m ω' ↦ hg m ω' i) k ω
  calc
    ∫ ω, opt.hDiag k ω i ∂μ ≤ ∫ _ : Ω, Real.sqrt M ∂μ :=
      integral_mono (hint k i) (integrable_const _) hle
    _ = Real.sqrt M := by simp

end AMSGrad

section AMSBound

/-- AMSBound diagonal preconditioner entries `h_{k,i} = C(1 / √(v̂_{k,i}), l_k, u_k)^{-1}`. -/
noncomputable def amsboundHDiag {d : ℕ} {Ω : Type*} (l u : ℕ → ℝ)
    (vHat : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  (clip (1 / Real.sqrt (vHat k ω i)) (l k) (u k))⁻¹

/-- Unfolding lemma for `amsboundHDiag`. -/
theorem amsboundHDiag_def {d : ℕ} {Ω : Type*} (l u : ℕ → ℝ)
    (vHat : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsboundHDiag l u vHat k ω i = (clip (1 / Real.sqrt (vHat k ω i)) (l k) (u k))⁻¹ := by
  unfold amsboundHDiag; rfl

@[simp]
theorem amsboundHDiag_apply {d : ℕ} {Ω : Type*} (l u : ℕ → ℝ)
    (vHat : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) (i : Fin d) :
    amsboundHDiag l u vHat k ω i = (clip (1 / Real.sqrt (vHat k ω i)) (l k) (u k))⁻¹ := by
  unfold amsboundHDiag; rfl

/-- Strict positivity `h_{k,i} > 0` for AMSBound when `0 < l_k ≤ u_k`. -/
theorem amsboundHDiag_pos {d : ℕ} {Ω : Type*} {l u : ℕ → ℝ}
    (vHat : ℕ → Ω → Fin d → ℝ) {k : ℕ} (hl : 0 < l k) (hlu : l k ≤ u k)
    (ω : Ω) (i : Fin d) :
    0 < amsboundHDiag l u vHat k ω i := by
  rw [amsboundHDiag_def, inv_pos]
  exact clip_pos hl hlu

/-- Coordinate-wise monotonicity `h_{k,i} ≤ h_{k+1,i}` for AMSBound (`(A1)`) when `v̂_{k,i}` is
non-decreasing and `l_k, u_k` are non-increasing with `l_k ≤ u_k` and `0 < l_{k+1} ≤ u_{k+1}`. -/
theorem amsboundHDiag_mono {d : ℕ} {Ω : Type*} {l u : ℕ → ℝ}
    {vHat : ℕ → Ω → Fin d → ℝ} {k : ℕ} {ω : Ω} {i : Fin d}
    (hvPos : 0 < vHat k ω i) (hv : vHat k ω i ≤ vHat (k + 1) ω i)
    (hluCurr : l k ≤ u k) (hlPos : 0 < l (k + 1)) (hluNext : l (k + 1) ≤ u (k + 1))
    (hlAnti : l (k + 1) ≤ l k) (huAnti : u (k + 1) ≤ u k) :
    amsboundHDiag l u vHat k ω i ≤ amsboundHDiag l u vHat (k + 1) ω i := by
  rw [amsboundHDiag_def, amsboundHDiag_def]
  have hsqrtPos : 0 < Real.sqrt (vHat k ω i) := Real.sqrt_pos.mpr hvPos
  have hsqrtMono : Real.sqrt (vHat k ω i) ≤ Real.sqrt (vHat (k + 1) ω i) :=
    Real.sqrt_le_sqrt hv
  have hinvLe : 1 / Real.sqrt (vHat (k + 1) ω i) ≤ 1 / Real.sqrt (vHat k ω i) :=
    one_div_le_one_div_of_le hsqrtPos hsqrtMono
  have hclipLe :
      clip (1 / Real.sqrt (vHat (k + 1) ω i)) (l (k + 1)) (u (k + 1)) ≤
        clip (1 / Real.sqrt (vHat k ω i)) (l k) (u k) :=
    clip_mono hinvLe hlAnti huAnti hluNext hluCurr
  have hclipPos :
      0 < clip (1 / Real.sqrt (vHat (k + 1) ω i)) (l (k + 1)) (u (k + 1)) :=
    clip_pos hlPos hluNext
  exact inv_anti₀ hclipPos hclipLe

/-- AMSBound satisfies condition `(A1)` under non-decreasing `v̂_k` and non-increasing clipping
bounds `0 < l_{k+1} ≤ l_k ≤ u_k` and `l_{k+1} ≤ u_{k+1} ≤ u_k`. -/
theorem amsboundHDiag_satisfiesA1 {d b : ℕ} {Ω Ξ : Type*}
    (opt : DeepLearningOptimizer d b Ω Ξ) {l u : ℕ → ℝ}
    {vHat : ℕ → Ω → Fin d → ℝ}
    (hvPos : ∀ k ω i, 0 < vHat k ω i) (hvMono : ∀ k ω i, vHat k ω i ≤ vHat (k + 1) ω i)
    (hlPos : ∀ k, 0 < l k) (hlu : ∀ k, l k ≤ u k)
    (hlAnti : ∀ k, l (k + 1) ≤ l k) (huAnti : ∀ k, u (k + 1) ≤ u k)
    (hh : ∀ k ω i, opt.hDiag k ω i = amsboundHDiag l u vHat k ω i) :
    opt.SatisfiesA1 := by
  rw [opt.satisfiesA1_iff]
  intro k ω i
  rw [hh k ω i, hh (k + 1) ω i]
  exact amsboundHDiag_mono (hvPos k ω i) (hvMono k ω i) (hlu k) (hlPos (k + 1))
    (hlu (k + 1)) (hlAnti k) (huAnti k)

/-- Stepwise upper bound `h_{k,i} ≤ (l_k)⁻¹` for AMSBound when `0 < l_k ≤ u_k`. -/
theorem amsboundHDiag_le_inv {d : ℕ} {Ω : Type*} {l u : ℕ → ℝ}
    (vHat : ℕ → Ω → Fin d → ℝ) {k : ℕ}
    (hl : 0 < l k) (hlu : l k ≤ u k) (ω : Ω) (i : Fin d) :
    amsboundHDiag l u vHat k ω i ≤ (l k)⁻¹ := by
  rw [amsboundHDiag_def]
  exact inv_anti₀ hl (le_clip hlu)

/-- AMSBound satisfies condition `(A2)` with `H_i = l_*⁻¹` on any probability space when
`0 < l_* ≤ l_k ≤ u_k` and the diagonal entries are integrable. -/
theorem amsboundHDiag_satisfiesA2 {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (opt : DeepLearningOptimizer d b Ω Ξ) {l u : ℕ → ℝ}
    {vHat : ℕ → Ω → Fin d → ℝ} {lStar : ℝ}
    (hlStar : 0 < lStar) (hl : ∀ k, lStar ≤ l k) (hlu : ∀ k, l k ≤ u k)
    (hint : ∀ k i, Integrable (fun ω ↦ opt.hDiag k ω i) μ)
    (hh : ∀ k ω i, opt.hDiag k ω i = amsboundHDiag l u vHat k ω i) :
    opt.SatisfiesA2 μ (fun _ ↦ lStar⁻¹) := by
  rw [opt.satisfiesA2_iff]
  refine ⟨fun _ ↦ inv_pos.mpr hlStar, hint, fun k i ↦ ?_⟩
  have hle : (fun ω ↦ opt.hDiag k ω i) ≤ fun _ ↦ lStar⁻¹ := fun ω ↦ by
    dsimp only
    rw [hh k ω i]
    exact le_trans (amsboundHDiag_le_inv vHat (lt_of_lt_of_le hlStar (hl k)) (hlu k) ω i)
      (inv_anti₀ hlStar (hl k))
  calc
    ∫ ω, opt.hDiag k ω i ∂μ ≤ ∫ _ : Ω, lStar⁻¹ ∂μ :=
      integral_mono (hint k i) (integrable_const _) hle
    _ = lStar⁻¹ := by simp

end AMSBound

end Papers.arxiv_2112_07163
