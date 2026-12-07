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
# Bias-Corrected Adaptive Preconditioner Families: Adam and AdaBelief (Table 1)

Formalization of the Adam and AdaBelief diagonal preconditioner families from Table 1 (`table:ex`)
of `arXiv:2112.07163v2`, together with strict positivity, exact bias-adjusted monotonicity
conditions for `(A1)`, and uniform upper bounds verifying condition `(A2)`.

## Main declarations

* `adamV`, `adamVBar`, `adamHDiag`: Adam second-moment accumulator, bias-corrected estimate
  `v_{k,i} / (1 - ζ^{k+1})`, and preconditioner diagonal `√(v̄_{k,i})`, with positivity, `(A1)`
  under `ζ = 0` or bias-adjusted growth, and `(A2)` (`H_i = √(M / (1 - ζ))`).
* `adabeliefS`, `adabeliefSHat`, `adabeliefHDiag`: AdaBelief gradient-prediction residual
  accumulator, bias-corrected estimate `s_{k,i} / (1 - ζ^{k+1})`, and preconditioner diagonal
  `√(ŝ_{k,i})`, with positivity, `(A1)`, and `(A2)` (`H_i = √(M / (1 - ζ))`).

## Source correspondence

* Section 2.2 (`iiduka2021.tex`, lines 271--283, 321--345, Table 1 `table:ex`): `adamV`,
  `adamVBar`, `adamHDiag`, `adabeliefS`, `adabeliefSHat`, `adabeliefHDiag`.

## Formalization Notes

Table 1 writes `1 - ζ^k`, AdaBelief recursion `s_k = η v_{k-1} + (1 - η) s̃_k`, and states that
`v_{k,i} ≤ v_{k+1,i}` / `s_{k,i} ≤ s_{k+1,i}` implies `(A1)`. Formalized definitions use
`1 - ζ^{k+1}`, `s_{k-1}`, and the bias-adjusted growth condition
`v_{k,i} (1 - ζ^{k+2}) ≤ v_{k+1,i} (1 - ζ^{k+1})`; see `README.md#formalization-notes` and
`ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

section Adam

/-- Adam exponential moving average `v_k` of squared batch gradients `p_k = g_k ⊙ g_k`. -/
noncomputable def adamV {d : ℕ} {Ω : Type*} (η : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → Fin d → ℝ
  | 0, ω, i => η * vInit i + (1 - η) * hadamardSq (g 0 ω) i
  | k + 1, ω, i => η * adamV η vInit g k ω i + (1 - η) * hadamardSq (g (k + 1) ω) i

@[simp]
theorem adamV_zero {d : ℕ} {Ω : Type*} (η : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin d) :
    adamV η vInit g 0 ω i = η * vInit i + (1 - η) * hadamardSq (g 0 ω) i := by unfold adamV; rfl

@[simp]
theorem adamV_succ {d : ℕ} {Ω : Type*} (η : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adamV η vInit g (k + 1) ω i =
      η * adamV η vInit g k ω i + (1 - η) * hadamardSq (g (k + 1) ω) i := by
  simp only [adamV]

/-- Adam bias-corrected second moment `v̄_k = v_k / (1 - ζ^{k+1})`. -/
noncomputable def adamVBar {d : ℕ} {Ω : Type*} (η ζ : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  adamV η vInit g k ω i / (1 - ζ ^ (k + 1))

/-- Unfolding lemma for `adamVBar`. -/
theorem adamVBar_def {d : ℕ} {Ω : Type*} (η ζ : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adamVBar η ζ vInit g k ω i = adamV η vInit g k ω i / (1 - ζ ^ (k + 1)) := by
  unfold adamVBar; rfl

@[simp]
theorem adamVBar_apply {d : ℕ} {Ω : Type*} (η ζ : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adamVBar η ζ vInit g k ω i = adamV η vInit g k ω i / (1 - ζ ^ (k + 1)) := by
  unfold adamVBar; rfl

/-- Adam diagonal preconditioner entries `h_{k,i} = √(v̄_{k,i})`. -/
noncomputable def adamHDiag {d : ℕ} {Ω : Type*} (η ζ : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  Real.sqrt (adamVBar η ζ vInit g k ω i)

/-- Unfolding lemma for `adamHDiag`. -/
theorem adamHDiag_def {d : ℕ} {Ω : Type*} (η ζ : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adamHDiag η ζ vInit g k ω i = Real.sqrt (adamVBar η ζ vInit g k ω i) := by
  unfold adamHDiag; rfl

@[simp]
theorem adamHDiag_apply {d : ℕ} {Ω : Type*} (η ζ : ℝ) (vInit : Fin d → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adamHDiag η ζ vInit g k ω i = Real.sqrt (adamVBar η ζ vInit g k ω i) := by
  unfold adamHDiag; rfl

theorem adamV_pos {d : ℕ} {Ω : Type*} {η : ℝ} {vInit : Fin d → ℝ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hv : ∀ i, 0 < vInit i) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < adamV η vInit g k ω i := by
  induction k with
  | zero =>
    simp only [adamV_zero, hadamardSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hη₀ (hv i))
      (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg _))
  | succ k ih =>
    simp only [adamV_succ, hadamardSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hη₀ ih)
      (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg _))

/-- Strict positivity `h_{k,i} > 0` for Adam when `η ∈ (0, 1]`, `vInit > 0`, and `ζ ∈ [0, 1)`. -/
theorem adamHDiag_pos {d : ℕ} {Ω : Type*} {η ζ : ℝ} {vInit : Fin d → ℝ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hv : ∀ i, 0 < vInit i)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < adamHDiag η ζ vInit g k ω i := by
  rw [adamHDiag_def, adamVBar_def, Real.sqrt_pos]
  have hden : 0 < 1 - ζ ^ (k + 1) := by
    rw [← gammaTildeSeq_def]
    exact gammaTildeSeq_pos hζ₀ hζ₁ k
  exact div_pos (adamV_pos g hη₀ hη₁ hv k ω i) hden

/-- Monotonicity `h_{k,i} ≤ h_{k+1,i}` for Adam without second-moment bias correction (`ζ = 0`)
under `v_{k,i} ≤ v_{k+1,i}`. -/
theorem adamHDiag_mono_of_zeta_zero {d : ℕ} {Ω : Type*} {η : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {ω : Ω} {i : Fin d}
    (hv : adamV η vInit g k ω i ≤ adamV η vInit g (k + 1) ω i) :
    adamHDiag η 0 vInit g k ω i ≤ adamHDiag η 0 vInit g (k + 1) ω i := by
  rw [adamHDiag_def, adamHDiag_def, adamVBar_def, adamVBar_def]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero, div_one]
  exact Real.sqrt_le_sqrt hv

/-- Monotonicity `h_{k,i} ≤ h_{k+1,i}` for Adam under bias-adjusted growth
`v_{k,i} (1 - ζ^{k+2}) ≤ v_{k+1,i} (1 - ζ^{k+1})`. -/
theorem adamHDiag_mono {d : ℕ} {Ω : Type*} {η ζ : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {ω : Ω} {i : Fin d}
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hv : adamV η vInit g k ω i * (1 - ζ ^ (k + 2)) ≤
      adamV η vInit g (k + 1) ω i * (1 - ζ ^ (k + 1))) :
    adamHDiag η ζ vInit g k ω i ≤ adamHDiag η ζ vInit g (k + 1) ω i := by
  rw [adamHDiag_def, adamHDiag_def, adamVBar_def, adamVBar_def]
  have hd1 : 0 < 1 - ζ ^ (k + 1) := by
    rw [← gammaTildeSeq_def]; exact gammaTildeSeq_pos hζ₀ hζ₁ k
  have hd2 : 0 < 1 - ζ ^ (k + 2) := by
    rw [← gammaTildeSeq_def]; exact gammaTildeSeq_pos hζ₀ hζ₁ (k + 1)
  exact Real.sqrt_le_sqrt ((div_le_div_iff₀ hd1 hd2).mpr hv)

/-- Adam satisfies condition `(A1)` under bias-adjusted second-moment monotonicity. -/
theorem adamHDiag_satisfiesA1 {d b : ℕ} {Ω Ξ : Type*}
    (opt : DeepLearningOptimizer d b Ω Ξ) {η ζ : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hv : ∀ k ω i, adamV η vInit g k ω i * (1 - ζ ^ (k + 2)) ≤
      adamV η vInit g (k + 1) ω i * (1 - ζ ^ (k + 1)))
    (hh : ∀ k ω i, opt.hDiag k ω i = adamHDiag η ζ vInit g k ω i) :
    opt.SatisfiesA1 := by
  rw [opt.satisfiesA1_iff]
  intro k ω i
  rw [hh k ω i, hh (k + 1) ω i]
  exact adamHDiag_mono hζ₀ hζ₁ (hv k ω i)

/-- Uniform upper bound `v_{k,i} ≤ M` on Adam's exponential moving average under bounded
squared batch gradients. -/
theorem adamV_le_of_bound {d : ℕ} {Ω : Type*} {η M : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hv : vInit i ≤ M)
    (hg : ∀ k ω, (g k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    adamV η vInit g k ω i ≤ M := by
  induction k with
  | zero =>
    simp only [adamV_zero, hadamardSq_apply]
    have h1 : η * vInit i ≤ η * M := mul_le_mul_of_nonneg_left hv hη₀
    have h2 : (1 - η) * (g 0 ω i) ^ 2 ≤ (1 - η) * M :=
      mul_le_mul_of_nonneg_left (hg 0 ω) (sub_nonneg.mpr hη₁)
    linarith
  | succ k ih =>
    simp only [adamV_succ, hadamardSq_apply]
    have h1 : η * adamV η vInit g k ω i ≤ η * M := mul_le_mul_of_nonneg_left ih hη₀
    have h2 : (1 - η) * (g (k + 1) ω i) ^ 2 ≤ (1 - η) * M :=
      mul_le_mul_of_nonneg_left (hg (k + 1) ω) (sub_nonneg.mpr hη₁)
    linarith

/-- Uniform upper bound `h_{k,i} ≤ √(M / (1 - ζ))` for Adam under bounded squared batch
gradients (`iiduka2021.tex`, Section 2.2). -/
theorem adamHDiag_le_sqrt_div_of_bound {d : ℕ} {Ω : Type*} {η ζ M : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hM : 0 ≤ M) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hv : vInit i ≤ M) (hg : ∀ k ω, (g k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    adamHDiag η ζ vInit g k ω i ≤ Real.sqrt (M / (1 - ζ)) := by
  rw [adamHDiag_def, adamVBar_def]
  have hd0 : 0 < 1 - ζ := by
    rw [← gammaTilde_def]; exact gammaTilde_pos hζ₁
  have hdk : 0 < 1 - ζ ^ (k + 1) := by
    rw [← gammaTildeSeq_def]; exact gammaTildeSeq_pos hζ₀ hζ₁ k
  have hle : 1 - ζ ≤ 1 - ζ ^ (k + 1) := by
    rw [← gammaTilde_def, ← gammaTildeSeq_def]
    exact gammaTilde_le_gammaTildeSeq hζ₀ (le_of_lt hζ₁) k
  have h1 : adamV η vInit g k ω i / (1 - ζ ^ (k + 1)) ≤ M / (1 - ζ ^ (k + 1)) :=
    div_le_div_of_nonneg_right (adamV_le_of_bound hη₀ hη₁ hv hg k ω) (le_of_lt hdk)
  have h2 : M / (1 - ζ ^ (k + 1)) ≤ M / (1 - ζ) :=
    div_le_div_of_nonneg_left hM hd0 hle
  exact Real.sqrt_le_sqrt (le_trans h1 h2)

/-- Adam satisfies condition `(A2)` with `H_i = √(M / (1 - ζ))` on any probability space when
the diagonal entries are integrable (`iiduka2021.tex`, Section 2.2). -/
theorem adamHDiag_satisfiesA2 {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (opt : DeepLearningOptimizer d b Ω Ξ) {η ζ M : ℝ} {vInit : Fin d → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hv : ∀ i, vInit i ≤ M)
    (hg : ∀ k ω i, (g k ω i) ^ 2 ≤ M)
    (hint : ∀ k i, Integrable (fun ω ↦ opt.hDiag k ω i) μ)
    (hh : ∀ k ω i, opt.hDiag k ω i = adamHDiag η ζ vInit g k ω i) :
    opt.SatisfiesA2 μ (fun _ ↦ Real.sqrt (M / (1 - ζ))) := by
  rw [opt.satisfiesA2_iff]
  refine ⟨fun _ ↦ Real.sqrt_pos.mpr (div_pos hM (sub_pos.mpr hζ₁)), hint, fun k i ↦ ?_⟩
  have hle : (fun ω ↦ opt.hDiag k ω i) ≤ fun _ ↦ Real.sqrt (M / (1 - ζ)) := fun ω ↦ by
    dsimp only
    rw [hh k ω i]
    exact adamHDiag_le_sqrt_div_of_bound (le_of_lt hM) hη₀ hη₁ hζ₀ hζ₁
      (hv i) (fun m ω' ↦ hg m ω' i) k ω
  calc
    ∫ ω, opt.hDiag k ω i ∂μ ≤ ∫ _ : Ω, Real.sqrt (M / (1 - ζ)) ∂μ :=
      integral_mono (hint k i) (integrable_const _) hle
    _ = Real.sqrt (M / (1 - ζ)) := by simp

end Adam

section AdaBelief

/-- AdaBelief exponential moving average `s_k` of squared gradient-prediction residuals
`s̃_k = (g_k - m_k) ⊙ (g_k - m_k)`. -/
noncomputable def adabeliefS {d : ℕ} {Ω : Type*} (η : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → Fin d → ℝ
  | 0, ω, i => η * sInit i + (1 - η) * hadamardSq (g 0 ω - m 0 ω) i
  | k + 1, ω, i =>
      η * adabeliefS η sInit g m k ω i + (1 - η) * hadamardSq (g (k + 1) ω - m (k + 1) ω) i

@[simp]
theorem adabeliefS_zero {d : ℕ} {Ω : Type*} (η : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin d) :
    adabeliefS η sInit g m 0 ω i = η * sInit i + (1 - η) * hadamardSq (g 0 ω - m 0 ω) i := by
  unfold adabeliefS; rfl

@[simp]
theorem adabeliefS_succ {d : ℕ} {Ω : Type*} (η : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adabeliefS η sInit g m (k + 1) ω i =
      η * adabeliefS η sInit g m k ω i + (1 - η) * hadamardSq (g (k + 1) ω - m (k + 1) ω) i := by
  simp only [adabeliefS]

/-- AdaBelief bias-corrected residual variance `ŝ_k = s_k / (1 - ζ^{k+1})`. -/
noncomputable def adabeliefSHat {d : ℕ} {Ω : Type*} (η ζ : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  adabeliefS η sInit g m k ω i / (1 - ζ ^ (k + 1))

/-- Unfolding lemma for `adabeliefSHat`. -/
theorem adabeliefSHat_def {d : ℕ} {Ω : Type*} (η ζ : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adabeliefSHat η ζ sInit g m k ω i = adabeliefS η sInit g m k ω i / (1 - ζ ^ (k + 1)) := by
  unfold adabeliefSHat; rfl

@[simp]
theorem adabeliefSHat_apply {d : ℕ} {Ω : Type*} (η ζ : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adabeliefSHat η ζ sInit g m k ω i = adabeliefS η sInit g m k ω i / (1 - ζ ^ (k + 1)) := by
  unfold adabeliefSHat; rfl

/-- AdaBelief diagonal preconditioner entries `h_{k,i} = √(ŝ_{k,i})`. -/
noncomputable def adabeliefHDiag {d : ℕ} {Ω : Type*} (η ζ : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  Real.sqrt (adabeliefSHat η ζ sInit g m k ω i)

/-- Unfolding lemma for `adabeliefHDiag`. -/
theorem adabeliefHDiag_def {d : ℕ} {Ω : Type*} (η ζ : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adabeliefHDiag η ζ sInit g m k ω i = Real.sqrt (adabeliefSHat η ζ sInit g m k ω i) := by
  unfold adabeliefHDiag; rfl

@[simp]
theorem adabeliefHDiag_apply {d : ℕ} {Ω : Type*} (η ζ : ℝ) (sInit : Fin d → ℝ)
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) (i : Fin d) :
    adabeliefHDiag η ζ sInit g m k ω i = Real.sqrt (adabeliefSHat η ζ sInit g m k ω i) := by
  unfold adabeliefHDiag; rfl

theorem adabeliefS_pos {d : ℕ} {Ω : Type*} {η : ℝ} {sInit : Fin d → ℝ}
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hs : ∀ i, 0 < sInit i) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < adabeliefS η sInit g m k ω i := by
  induction k with
  | zero =>
    simp only [adabeliefS_zero, hadamardSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hη₀ (hs i))
      (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg _))
  | succ k ih =>
    simp only [adabeliefS_succ, hadamardSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hη₀ ih)
      (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg _))

/-- Strict positivity `h_{k,i} > 0` for AdaBelief when `η ∈ (0, 1]`, `sInit > 0`, and
`ζ ∈ [0, 1)`. -/
theorem adabeliefHDiag_pos {d : ℕ} {Ω : Type*} {η ζ : ℝ} {sInit : Fin d → ℝ}
    (g m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hs : ∀ i, 0 < sInit i)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < adabeliefHDiag η ζ sInit g m k ω i := by
  rw [adabeliefHDiag_def, adabeliefSHat_def, Real.sqrt_pos]
  have hden : 0 < 1 - ζ ^ (k + 1) := by
    rw [← gammaTildeSeq_def]
    exact gammaTildeSeq_pos hζ₀ hζ₁ k
  exact div_pos (adabeliefS_pos g m hη₀ hη₁ hs k ω i) hden

/-- Monotonicity `h_{k,i} ≤ h_{k+1,i}` for AdaBelief without second-moment bias correction
(`ζ = 0`) under `s_{k,i} ≤ s_{k+1,i}`. -/
theorem adabeliefHDiag_mono_of_zeta_zero {d : ℕ} {Ω : Type*} {η : ℝ} {sInit : Fin d → ℝ}
    {g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {ω : Ω} {i : Fin d}
    (hs : adabeliefS η sInit g m k ω i ≤ adabeliefS η sInit g m (k + 1) ω i) :
    adabeliefHDiag η 0 sInit g m k ω i ≤ adabeliefHDiag η 0 sInit g m (k + 1) ω i := by
  rw [adabeliefHDiag_def, adabeliefHDiag_def, adabeliefSHat_def, adabeliefSHat_def]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero, div_one]
  exact Real.sqrt_le_sqrt hs

/-- Monotonicity `h_{k,i} ≤ h_{k+1,i}` for AdaBelief under bias-adjusted growth
`s_{k,i} (1 - ζ^{k+2}) ≤ s_{k+1,i} (1 - ζ^{k+1})`. -/
theorem adabeliefHDiag_mono {d : ℕ} {Ω : Type*} {η ζ : ℝ} {sInit : Fin d → ℝ}
    {g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {ω : Ω} {i : Fin d}
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hs : adabeliefS η sInit g m k ω i * (1 - ζ ^ (k + 2)) ≤
      adabeliefS η sInit g m (k + 1) ω i * (1 - ζ ^ (k + 1))) :
    adabeliefHDiag η ζ sInit g m k ω i ≤ adabeliefHDiag η ζ sInit g m (k + 1) ω i := by
  rw [adabeliefHDiag_def, adabeliefHDiag_def, adabeliefSHat_def, adabeliefSHat_def]
  have hd1 : 0 < 1 - ζ ^ (k + 1) := by
    rw [← gammaTildeSeq_def]; exact gammaTildeSeq_pos hζ₀ hζ₁ k
  have hd2 : 0 < 1 - ζ ^ (k + 2) := by
    rw [← gammaTildeSeq_def]; exact gammaTildeSeq_pos hζ₀ hζ₁ (k + 1)
  exact Real.sqrt_le_sqrt ((div_le_div_iff₀ hd1 hd2).mpr hs)

/-- AdaBelief satisfies condition `(A1)` under bias-adjusted residual variance monotonicity. -/
theorem adabeliefHDiag_satisfiesA1 {d b : ℕ} {Ω Ξ : Type*}
    (opt : DeepLearningOptimizer d b Ω Ξ) {η ζ : ℝ} {sInit : Fin d → ℝ}
    {g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hs : ∀ k ω i, adabeliefS η sInit g m k ω i * (1 - ζ ^ (k + 2)) ≤
      adabeliefS η sInit g m (k + 1) ω i * (1 - ζ ^ (k + 1)))
    (hh : ∀ k ω i, opt.hDiag k ω i = adabeliefHDiag η ζ sInit g m k ω i) :
    opt.SatisfiesA1 := by
  rw [opt.satisfiesA1_iff]
  intro k ω i
  rw [hh k ω i, hh (k + 1) ω i]
  exact adabeliefHDiag_mono hζ₀ hζ₁ (hs k ω i)

/-- Uniform upper bound `s_{k,i} ≤ M` on AdaBelief's residual variance accumulator under
bounded squared prediction residuals. -/
theorem adabeliefS_le_of_bound {d : ℕ} {Ω : Type*} {η M : ℝ} {sInit : Fin d → ℝ}
    {g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hs : sInit i ≤ M)
    (hgm : ∀ k ω, (g k ω i - m k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    adabeliefS η sInit g m k ω i ≤ M := by
  induction k with
  | zero =>
    simp only [adabeliefS_zero, hadamardSq_apply, PiLp.sub_apply]
    have h1 : η * sInit i ≤ η * M := mul_le_mul_of_nonneg_left hs hη₀
    have h2 : (1 - η) * (g 0 ω i - m 0 ω i) ^ 2 ≤ (1 - η) * M :=
      mul_le_mul_of_nonneg_left (hgm 0 ω) (sub_nonneg.mpr hη₁)
    linarith
  | succ k ih =>
    simp only [adabeliefS_succ, hadamardSq_apply, PiLp.sub_apply]
    have h1 : η * adabeliefS η sInit g m k ω i ≤ η * M := mul_le_mul_of_nonneg_left ih hη₀
    have h2 : (1 - η) * (g (k + 1) ω i - m (k + 1) ω i) ^ 2 ≤ (1 - η) * M :=
      mul_le_mul_of_nonneg_left (hgm (k + 1) ω) (sub_nonneg.mpr hη₁)
    linarith

/-- Uniform upper bound `h_{k,i} ≤ √(M / (1 - ζ))` for AdaBelief under bounded squared
prediction residuals. -/
theorem adabeliefHDiag_le_sqrt_div_of_bound {d : ℕ} {Ω : Type*} {η ζ M : ℝ} {sInit : Fin d → ℝ}
    {g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hM : 0 ≤ M) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hs : sInit i ≤ M) (hgm : ∀ k ω, (g k ω i - m k ω i) ^ 2 ≤ M) (k : ℕ) (ω : Ω) :
    adabeliefHDiag η ζ sInit g m k ω i ≤ Real.sqrt (M / (1 - ζ)) := by
  rw [adabeliefHDiag_def, adabeliefSHat_def]
  have hd0 : 0 < 1 - ζ := by
    rw [← gammaTilde_def]; exact gammaTilde_pos hζ₁
  have hdk : 0 < 1 - ζ ^ (k + 1) := by
    rw [← gammaTildeSeq_def]; exact gammaTildeSeq_pos hζ₀ hζ₁ k
  have hle : 1 - ζ ≤ 1 - ζ ^ (k + 1) := by
    rw [← gammaTilde_def, ← gammaTildeSeq_def]
    exact gammaTilde_le_gammaTildeSeq hζ₀ (le_of_lt hζ₁) k
  have h1 : adabeliefS η sInit g m k ω i / (1 - ζ ^ (k + 1)) ≤ M / (1 - ζ ^ (k + 1)) :=
    div_le_div_of_nonneg_right (adabeliefS_le_of_bound hη₀ hη₁ hs hgm k ω) (le_of_lt hdk)
  have h2 : M / (1 - ζ ^ (k + 1)) ≤ M / (1 - ζ) :=
    div_le_div_of_nonneg_left hM hd0 hle
  exact Real.sqrt_le_sqrt (le_trans h1 h2)

/-- AdaBelief satisfies condition `(A2)` with `H_i = √(M / (1 - ζ))` on any probability space
when the diagonal entries are integrable. -/
theorem adabeliefHDiag_satisfiesA2 {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (opt : DeepLearningOptimizer d b Ω Ξ) {η ζ M : ℝ} {sInit : Fin d → ℝ}
    {g m : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hs : ∀ i, sInit i ≤ M)
    (hgm : ∀ k ω i, (g k ω i - m k ω i) ^ 2 ≤ M)
    (hint : ∀ k i, Integrable (fun ω ↦ opt.hDiag k ω i) μ)
    (hh : ∀ k ω i, opt.hDiag k ω i = adabeliefHDiag η ζ sInit g m k ω i) :
    opt.SatisfiesA2 μ (fun _ ↦ Real.sqrt (M / (1 - ζ))) := by
  rw [opt.satisfiesA2_iff]
  refine ⟨fun _ ↦ Real.sqrt_pos.mpr (div_pos hM (sub_pos.mpr hζ₁)), hint, fun k i ↦ ?_⟩
  have hle : (fun ω ↦ opt.hDiag k ω i) ≤ fun _ ↦ Real.sqrt (M / (1 - ζ)) := fun ω ↦ by
    dsimp only
    rw [hh k ω i]
    exact adabeliefHDiag_le_sqrt_div_of_bound (le_of_lt hM) hη₀ hη₁ hζ₀ hζ₁
      (hs i) (fun m' ω' ↦ hgm m' ω' i) k ω
  calc
    ∫ ω, opt.hDiag k ω i ∂μ ≤ ∫ _ : Ω, Real.sqrt (M / (1 - ζ)) ∂μ :=
      integral_mono (hint k i) (integrable_const _) hle
    _ = Real.sqrt (M / (1 - ζ)) := by simp

end AdaBelief

end Papers.arxiv_2112_07163
