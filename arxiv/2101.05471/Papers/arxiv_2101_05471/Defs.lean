module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import PaperLib.Optimization.FirstOrder.AverageSmoothness

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Core Definitions for Practical Adam (`arXiv:2101.05471v2`)

This module defines the algorithmic trajectories, parameter restrictions, stochastic assumptions,
auxiliary conditional quantities, and constants for Generic Adam (Algorithm 1), Mini-Batch Adam
(Algorithm 2), and Distributed Adam (Algorithm 3) from Chen, Shen, Zou, and Liu
(`arXiv:2101.05471v2`).

All declarations live in `namespace Papers.«arxiv-2101.05471»` and use canonical `Mathlib` and
`PaperLib` carriers: `EuclideanSpace ℝ (Fin d)`, `Optimization.IsLipschitzGrad`,
`MeasureTheory.Measure`, `MeasureTheory.Filtration`, and `MeasureTheory.condExp`.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

variable {d : ℕ}

/-! ### Vector Norms and Schedule Quantities -/

/-- Weighted squared norm `‖u‖_η^2 = ∑_{k=1}^d η_k u_k^2` (`sample.tex:306, 964`). -/
def weightedNormSq (η u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, η k * (u k) ^ 2

theorem weightedNormSq_def (η u : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq η u = ∑ k : Fin d, η k * (u k) ^ 2 := by rfl

/-- The `ℓ_1` norm `‖u‖_1 = ∑_{k=1}^d |u_k|` on `ℝ^d` (`sample.tex:964`). -/
def l1Norm (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, |u k|

theorem l1Norm_def (u : EuclideanSpace ℝ (Fin d)) :
    l1Norm u = ∑ k : Fin d, |u k| := by rfl

/-- Auxiliary schedule `χ_t = α_t / √(1 - θ_t)` from restriction (R3) (`sample.tex:248`). -/
def chiSeq (α θ : ℕ → ℝ) (t : ℕ) : ℝ :=
  α t / Real.sqrt (1 - θ t)

theorem chiSeq_def (α θ : ℕ → ℝ) (t : ℕ) :
    chiSeq α θ t = α t / Real.sqrt (1 - θ t) := by rfl

/-- Product `Θ_{(t, i)} = ∏_{j = i + 1}^t θ_j` (`sample.tex:1017`), equal to `1` when `t ≤ i`. -/
def thetaProd (θ : ℕ → ℝ) (t i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ioc i t, θ j

theorem thetaProd_def (θ : ℕ → ℝ) (t i : ℕ) :
    thetaProd θ t i = ∏ j ∈ Finset.Ioc i t, θ j := by rfl

@[simp]
theorem thetaProd_self (θ : ℕ → ℝ) (t : ℕ) : thetaProd θ t t = 1 := by
  simp [thetaProd]

/-- Product `B_{(t, i)} = ∏_{j = i + 1}^t β_j` (`sample.tex:1049`), equal to `1` when `t ≤ i`. -/
def betaProd (β : ℕ → ℝ) (t i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ioc i t, β j

theorem betaProd_def (β : ℕ → ℝ) (t i : ℕ) :
    betaProd β t i = ∏ j ∈ Finset.Ioc i t, β j := by rfl

@[simp]
theorem betaProd_self (β : ℕ → ℝ) (t : ℕ) : betaProd β t t = 1 := by
  simp [betaProd]

/-- Cumulative weight `W_t = ∏_{i=1}^t θ_i⁻¹`, with `W_0 = 1` (`sample.tex:1572`). -/
def cumWeight (θ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 t, (θ i)⁻¹

theorem cumWeight_def (θ : ℕ → ℝ) (t : ℕ) :
    cumWeight θ t = ∏ i ∈ Finset.Icc 1 t, (θ i)⁻¹ := by rfl

@[simp]
theorem cumWeight_zero (θ : ℕ → ℝ) : cumWeight θ 0 = 1 := by
  simp [cumWeight]

/-- Incremental weight `w_t = (1 - θ_t) W_t` (`sample.tex:1572`). -/
def stepWeight (θ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - θ t) * cumWeight θ t

theorem stepWeight_def (θ : ℕ → ℝ) (t : ℕ) :
    stepWeight θ t = (1 - θ t) * cumWeight θ t := by rfl

/-! ### Algorithm 1: Generic Adam (Deterministic Trajectory & Stochastic Lift) -/

/-- Second-moment EMA sequence `v_t` of Generic Adam (`sample.tex:153, 157`) for a realization
`g : ℕ → ℝ^d`, with `v_0 = ε · 1` and `v_t = θ_t v_{t-1} + (1 - θ_t) g_t^2`. -/
def adamV (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => WithLp.toLp 2 (fun _ => ε)
  | t + 1 => WithLp.toLp 2 fun k =>
      θ (t + 1) * adamV θ ε g t k + (1 - θ (t + 1)) * (g (t + 1) k) ^ 2

@[simp]
theorem adamV_zero (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    adamV θ ε g 0 k = ε := by rfl

@[simp]
theorem adamV_succ (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    adamV θ ε g (t + 1) k =
      θ (t + 1) * adamV θ ε g t k + (1 - θ (t + 1)) * (g (t + 1) k) ^ 2 := by rfl

/-- First-moment EMA sequence `m_t` of Generic Adam (`sample.tex:153, 158`) for a realization
`g : ℕ → ℝ^d`, with `m_0 = 0` and `m_t = β_t m_{t-1} + (1 - β_t) g_t`. -/
def adamM (β : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => WithLp.toLp 2 fun k =>
      β (t + 1) * adamM β g t k + (1 - β (t + 1)) * g (t + 1) k

@[simp]
theorem adamM_zero (β : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    adamM β g 0 k = 0 := by rfl

@[simp]
theorem adamM_succ (β : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    adamM β g (t + 1) k =
      β (t + 1) * adamM β g t k + (1 - β (t + 1)) * g (t + 1) k := by rfl

/-- Step displacement `Δ_t = -α_t m_t / √v_t` (`sample.tex:159, 1089`). -/
def adamDelta (α β θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => -(α t * adamM β g t k / Real.sqrt (adamV θ ε g t k))

@[simp]
theorem adamDelta_apply (α β θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    adamDelta α β θ ε g t k = -(α t * adamM β g t k / Real.sqrt (adamV θ ε g t k)) := by rfl

/-- Iterate sequence `x_t` of Generic Adam (`sample.tex:153, 159`), indexed 1-based so
`x_1 = x₁` and `x_{t+1} = x_t + Δ_t` for `t ≥ 1` (with `x_0 = x₁`). -/
def adamX (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₁
  | 1 => x₁
  | t + 2 => WithLp.toLp 2 fun k =>
      adamX α β θ ε x₁ g (t + 1) k -
        α (t + 1) * adamM β g (t + 1) k / Real.sqrt (adamV θ ε g (t + 1) k)

@[simp]
theorem adamX_one (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamX α β θ ε x₁ g 1 = x₁ := by rfl

theorem adamX_succ_of_pos (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    adamX α β θ ε x₁ g (t + 1) k =
      adamX α β θ ε x₁ g t k - α t * adamM β g t k / Real.sqrt (adamV θ ε g t k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  rfl

theorem adamX_succ_sub_eq_adamDelta (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    adamX α β θ ε x₁ g (t + 1) - adamX α β θ ε x₁ g t = adamDelta α β θ ε g t := by
  ext k
  simp [adamX_succ_of_pos α β θ ε x₁ g ht k]

/-- Normalized gradient vector `√(1 - θ_t) g_t / √v_t` appearing throughout Appendices A–F. -/
def normalizedGrad (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => Real.sqrt (1 - θ t) * g t k / Real.sqrt (adamV θ ε g t k)

@[simp]
theorem normalizedGrad_apply (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    normalizedGrad θ ε g t k = Real.sqrt (1 - θ t) * g t k / Real.sqrt (adamV θ ε g t k) := by
  rfl

/-- Bias-corrected vanilla Adam (`sample.tex:165-168`) with constant `β, θ` and base step size
`αHat`, showing equivalence to Generic Adam with `α_t = αHat_t √(1 - θ^t) / (1 - β^t)`. -/
def vanillaAdamX (αHat : ℕ → ℝ) (β θ ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₁
  | 1 => x₁
  | t + 2 => WithLp.toLp 2 fun k =>
      vanillaAdamX αHat β θ ε x₁ g (t + 1) k -
        αHat (t + 1) * (adamM (fun _ => β) g (t + 1) k / (1 - β ^ (t + 1))) /
          Real.sqrt (adamV (fun _ => θ) ε g (t + 1) k / (1 - θ ^ (t + 1)))

/-- Remark (`sample.tex:165-168`): bias-corrected vanilla Adam coincides with Generic Adam under
the reparameterized learning rate `α_t = αHat_t √(1 - θ^t) / (1 - β^t)`. -/
theorem vanillaAdamX_eq_adamX (αHat : ℕ → ℝ) {β θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    vanillaAdamX αHat β θ ε x₁ g t =
      adamX (fun n => αHat n * Real.sqrt (1 - θ ^ n) / (1 - β ^ n))
        (fun _ => β) (fun _ => θ) ε x₁ g t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      ext k
      have h1 : 0 ≤ 1 - θ ^ (m + 1) := by
        have hpow : θ ^ (m + 1) ≤ 1 := pow_le_one₀ hθ0 hθ1.le
        linarith
      simp only [vanillaAdamX, adamX]
      rw [ih, Real.sqrt_div' _ h1, div_div_eq_mul_div]
      ring

/-! ### Stochastic Trajectories on a Filtered Probability Space -/

section Stochastic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Stochastic second-moment EMA `v_t(ω)`. -/
def vSeq (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  adamV θ ε (fun s => g s ω) t

theorem vSeq_def (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    vSeq θ ε g t ω = adamV θ ε (fun s => g s ω) t := by rfl

@[simp]
theorem vSeq_zero (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (k : Fin d) :
    vSeq θ ε g 0 ω k = ε := by rfl

@[simp]
theorem vSeq_succ (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    vSeq θ ε g (t + 1) ω k =
      θ (t + 1) * vSeq θ ε g t ω k + (1 - θ (t + 1)) * (g (t + 1) ω k) ^ 2 := by rfl

/-- Stochastic first-moment EMA `m_t(ω)`. -/
def mSeq (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  adamM β (fun s => g s ω) t

theorem mSeq_def (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    mSeq β g t ω = adamM β (fun s => g s ω) t := by rfl

@[simp]
theorem mSeq_zero (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (k : Fin d) :
    mSeq β g 0 ω k = 0 := by rfl

@[simp]
theorem mSeq_succ (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    mSeq β g (t + 1) ω k =
      β (t + 1) * mSeq β g t ω k + (1 - β (t + 1)) * g (t + 1) ω k := by rfl

/-- Stochastic displacement `Δ_t(ω) = x_{t+1}(ω) - x_t(ω)`. -/
def deltaSeq (α β θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  adamDelta α β θ ε (fun s => g s ω) t

theorem deltaSeq_def (α β θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    deltaSeq α β θ ε g t ω = adamDelta α β θ ε (fun s => g s ω) t := by rfl

@[simp]
theorem deltaSeq_apply (α β θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    deltaSeq α β θ ε g t ω k =
      -(α t * mSeq β g t ω k / Real.sqrt (vSeq θ ε g t ω k)) := by rfl

/-- Stochastic Generic Adam iterates `x_t(ω)`. -/
def xSeq (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  adamX α β θ ε x₁ (fun s => g s ω) t

theorem xSeq_def (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    xSeq α β θ ε x₁ g t ω = adamX α β θ ε x₁ (fun s => g s ω) t := by rfl

@[simp]
theorem xSeq_one (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    xSeq α β θ ε x₁ g 1 ω = x₁ := by rfl

theorem xSeq_succ_sub_eq_deltaSeq (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    xSeq α β θ ε x₁ g (t + 1) ω - xSeq α β θ ε x₁ g t ω = deltaSeq α β θ ε g t ω :=
  adamX_succ_sub_eq_adamDelta α β θ ε x₁ (fun s => g s ω) ht

/-- Stochastic normalized gradient `√(1 - θ_t) g_t(ω) / √v_t(ω)`. -/
def normalizedGradSeq (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  normalizedGrad θ ε (fun s => g s ω) t

@[simp]
theorem normalizedGradSeq_apply (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    normalizedGradSeq θ ε g t ω k =
      Real.sqrt (1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k) := by rfl

/-- Conditional second moment vector `δ_t^2 = max(0, E[g_t^2 | ℱ_{t-1}])` (`sample.tex:1089`). -/
def deltaSqSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => max 0 (μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω)

@[simp]
theorem deltaSqSeq_apply (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    deltaSqSeq ℱ μ g t ω k = max 0 (μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)] ω) := by rfl

/-- Coordinatewise conditional RMS `δ_t = √(δ_t^2)` (`sample.tex:1089`). -/
def deltaCoordSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => Real.sqrt (deltaSqSeq ℱ μ g t ω k)

@[simp]
theorem deltaCoordSeq_apply (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    deltaCoordSeq ℱ μ g t ω k = Real.sqrt (deltaSqSeq ℱ μ g t ω k) := by rfl

/-- Predictable second-moment surrogate `v̂_t = θ_t v_{t-1} + (1 - θ_t) δ_t^2`
(`sample.tex:306, 1089`). -/
def vHatSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) (θ : ℕ → ℝ) (ε : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k =>
    θ t * vSeq θ ε g (t - 1) ω k + (1 - θ t) * deltaSqSeq ℱ μ g t ω k

@[simp]
theorem vHatSeq_apply (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) (θ : ℕ → ℝ) (ε : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    vHatSeq ℱ μ θ ε g t ω k =
      θ t * vSeq θ ε g (t - 1) ω k + (1 - θ t) * deltaSqSeq ℱ μ g t ω k := by rfl

/-- Predictable adaptive learning rate `η̂_t = α_t / √v̂_t` (`sample.tex:306, 1089`). -/
def etaHatSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) (α θ : ℕ → ℝ) (ε : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => α t / Real.sqrt (vHatSeq ℱ μ θ ε g t ω k)

@[simp]
theorem etaHatSeq_apply (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) (α θ : ℕ → ℝ) (ε : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    etaHatSeq ℱ μ α θ ε g t ω k = α t / Real.sqrt (vHatSeq ℱ μ θ ε g t ω k) := by rfl

/-- Descent potential increment `M_t = E[⟨∇f(x_t), Δ_t⟩ + L ‖Δ_t‖^2]` (`sample.tex:1171`). -/
def MVal (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω, (inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) +
    L * ‖deltaSeq α β θ ε g t ω‖ ^ 2) ∂μ

theorem MVal_def (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    MVal μ f L α β θ ε x₁ g t =
      ∫ ω, (inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω) +
        L * ‖deltaSeq α β θ ε g t ω‖ ^ 2) ∂μ := by rfl

/-- Expected gradient norm at a uniformly chosen iterate `τ ~ Unif({1, ..., T})`,
namely `E[‖∇f(x_τ)‖] = (1/T) ∑_{t=1}^T E[‖∇f(x_t)‖]` (`sample.tex:262, 1743`). -/
def expectedUniformGradNorm (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ

theorem expectedUniformGradNorm_def (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    expectedUniformGradNorm μ f α β θ ε x₁ g T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (xSeq α β θ ε x₁ g t ω)‖ ∂μ := by rfl

/-- Definition 1 (`def_eps`, `sample.tex:492-498`): a random vector `X` is an `ε`-stationary
point of `f` if `E[‖∇f(X)‖] ≤ ε`. -/
def IsEpsStationary (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  (∫ ω, ‖gradient f (X ω)‖ ∂μ) ≤ ε

theorem isEpsStationary_iff (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsEpsStationary μ f X ε ↔ (∫ ω, ‖gradient f (X ω)‖ ∂μ) ≤ ε := by exact Iff.rfl

end Stochastic

/-! ### Parameter Restrictions (R1)–(R3) and Assumptions (A1)–(A5) -/

/-- Parameter restrictions (R1)–(R3) of Section 2 (`sample.tex:246-248`). -/
structure ParamRestrictions (α β θ : ℕ → ℝ) (βMax θLim C₀ : ℝ) (a : ℕ → ℝ) : Prop where
  /-- Base learning rates are strictly positive (`sample.tex:146`). -/
  alpha_pos : ∀ t ≥ 1, 0 < α t
  /-- (R1) Momentum parameters are non-negative. -/
  beta_nonneg : ∀ t ≥ 1, 0 ≤ β t
  /-- (R1) Momentum parameters are bounded above by `βMax`. -/
  beta_le : ∀ t ≥ 1, β t ≤ βMax
  /-- (R1) Upper bound `βMax < 1`. -/
  betaMax_lt_one : βMax < 1
  /-- (R2) Second-moment decay parameters are strictly positive. -/
  theta_pos : ∀ t ≥ 1, 0 < θ t
  /-- (R2) Second-moment decay parameters are strictly less than `1`. -/
  theta_lt_one : ∀ t ≥ 1, θ t < 1
  /-- (R2) `θ_t` is non-decreasing for `t ≥ 1`. -/
  theta_mono : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j → θ i ≤ θ j
  /-- (R2) `θ_t → θLim` as `t → ∞`. -/
  theta_tendsto : Tendsto θ atTop (𝓝 θLim)
  /-- (R2) `θLim > βMax^2`. -/
  betaMax_sq_lt_thetaLim : βMax ^ 2 < θLim
  /-- (R3) Bounding sequence `a_t` is non-increasing for `t ≥ 1`. -/
  a_antitone : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j → a j ≤ a i
  /-- (R3) Constant `C₀ > 0`. -/
  C₀_pos : 0 < C₀
  /-- (R3) Lower comparison `a_t ≤ χ_t`. -/
  a_le_chi : ∀ t ≥ 1, a t ≤ chiSeq α θ t
  /-- (R3) Upper comparison `χ_t ≤ C₀ a_t`. -/
  chi_le_mul_a : ∀ t ≥ 1, chiSeq α θ t ≤ C₀ * a t

/-- Cutoff data `(θ', N)` for `C₁ = ∏_{j=1}^N (θ_j / θ')` (`sample.tex:253-257, 1020-1036`).
Allows both `βMax^2 < θ' < θLim` with general `N` and constant `θ_t = θ'`, `N = 0` (`C₁ = 1`). -/
structure ThetaCutoff (θ : ℕ → ℝ) (βMax θ' : ℝ) (N : ℕ) : Prop where
  /-- `βMax^2 < θ'`. -/
  betaMax_sq_lt : βMax ^ 2 < θ'
  /-- `θ' > 0`. -/
  theta'_pos : 0 < θ'
  /-- `θ_j ≤ θ'` for `1 ≤ j ≤ N`. -/
  le_below : ∀ j ∈ Finset.Icc 1 N, θ j ≤ θ'
  /-- `θ' ≤ θ_j` for all `j > N`. -/
  ge_above : ∀ j, N < j → θ' ≤ θ j

/-- Constant `C₁ = ∏_{j=1}^N (θ_j / θ')` from Eq. (`Constant-C1`, `sample.tex:255`). -/
def constC1 (θ : ℕ → ℝ) (θ' : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 N, (θ j / θ')

theorem constC1_def (θ : ℕ → ℝ) (θ' : ℝ) (N : ℕ) :
    constC1 θ θ' N = ∏ j ∈ Finset.Icc 1 N, (θ j / θ') := by rfl

@[simp]
theorem constC1_zero (θ : ℕ → ℝ) (θ' : ℝ) : constC1 θ θ' 0 = 1 := by
  simp [constC1]

/-- Ratio `γ = βMax^2 / θ' < 1` (`sample.tex:253, 1042`). -/
def gammaVal (βMax θ' : ℝ) : ℝ :=
  βMax ^ 2 / θ'

theorem gammaVal_def (βMax θ' : ℝ) : gammaVal βMax θ' = βMax ^ 2 / θ' := by rfl

/-- Assumptions (A1)–(A4) of Section 2 (`sample.tex:234-239`), using the repaired conditional
second-moment bound `E[‖g_t‖^2 | ℱ_{t-1}] ≤ G^2` (`sample.tex:1253, 1622, 1724`). -/
structure AdamAssumptions {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L G ε : ℝ)
    (α β θ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Initial second-moment floor `ε > 0` (`sample.tex:146`). -/
  eps_pos : 0 < ε
  /-- Second-moment bound parameter `G ≥ 0`. -/
  G_nonneg : 0 ≤ G
  /-- (A1) Objective `f` is lower-bounded by `fStar`. -/
  lower_bound : ∀ x, fStar ≤ f x
  /-- (A2) `f` is differentiable with `L`-Lipschitz gradient. -/
  lipschitz_grad : Optimization.IsLipschitzGrad L f
  /-- Stochastic gradient `g_t` is `ℱ_t`-measurable for `t ≥ 1`. -/
  g_meas : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)
  /-- `‖g_t‖^2` is integrable for `t ≥ 1`. -/
  g_sq_integrable : ∀ t ≥ 1, Integrable (fun ω => ‖g t ω‖ ^ 2) μ
  /-- (A3) Unbiasedness: `E[g_t | ℱ_{t-1}] = ∇f(x_t)` a.e. -/
  unbiased : ∀ t ≥ 1,
    μ[g t | ℱ (t - 1)] =ᵐ[μ] fun ω => gradient f (xSeq α β θ ε x₁ g t ω)
  /-- (A4) Repaired conditional second-moment bound: `E[‖g_t‖^2 | ℱ_{t-1}] ≤ G^2` a.e. -/
  second_moment_le : ∀ t ≥ 1,
    μ[fun ω => ‖g t ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ] fun _ => G ^ 2

/-! ### Algorithm 2 (Mini-Batch Adam) & Algorithm 3 (Distributed Adam) -/

/-- Averaged mini-batch stochastic gradient `ḡ_t = (1/s) ∑_{i=1}^s g_t^{(i)}`
(`sample.tex:550`). -/
def miniBatchGrad {Ω : Type*} {s : ℕ}
    (gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i ω

theorem miniBatchGrad_def {Ω : Type*} {s : ℕ}
    (gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    miniBatchGrad gSamples t ω = (s : ℝ)⁻¹ • ∑ i : Fin s, gSamples t i ω := by rfl

@[simp]
theorem miniBatchGrad_apply {Ω : Type*} {s : ℕ}
    (gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    miniBatchGrad gSamples t ω k = (s : ℝ)⁻¹ * ∑ i : Fin s, gSamples t i ω k := by
  simp [miniBatchGrad, PiLp.smul_apply, smul_eq_mul]

/-- Assumptions (A1)–(A5) for Mini-Batch Adam (`sample.tex:541-569`). -/
structure MiniBatchAssumptions {Ω : Type*} {m₀ : MeasurableSpace Ω} {s : ℕ}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L G σ ε : ℝ)
    (α β θ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (gSamples : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Positive mini-batch size `s ≥ 1`. -/
  s_pos : 0 < s
  /-- Initial second-moment floor `ε > 0`. -/
  eps_pos : 0 < ε
  /-- Second-moment bound parameter `G ≥ 0`. -/
  G_nonneg : 0 ≤ G
  /-- Variance bound parameter `σ ≥ 0`. -/
  sigma_nonneg : 0 ≤ σ
  /-- (A1) Objective lower bound. -/
  lower_bound : ∀ x, fStar ≤ f x
  /-- (A2) `L`-Lipschitz gradient. -/
  lipschitz_grad : Optimization.IsLipschitzGrad L f
  /-- Each mini-batch sample `g_t^{(i)}` is `ℱ_t`-measurable. -/
  sample_meas : ∀ t ≥ 1, ∀ i : Fin s, StronglyMeasurable[ℱ t] (gSamples t i)
  /-- Each sample has integrable squared norm. -/
  sample_sq_integrable : ∀ t ≥ 1, ∀ i : Fin s,
    Integrable (fun ω => ‖gSamples t i ω‖ ^ 2) μ
  /-- (A3) Each sample is conditionally unbiased for `∇f(x_t)`. -/
  sample_unbiased : ∀ t ≥ 1, ∀ i : Fin s,
    μ[gSamples t i | ℱ (t - 1)] =ᵐ[μ]
      fun ω => gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)
  /-- (A4) Conditional second-moment bound per sample. -/
  sample_second_moment_le : ∀ t ≥ 1, ∀ i : Fin s,
    μ[fun ω => ‖gSamples t i ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ] fun _ => G ^ 2
  /-- (A5) Conditional variance bound per sample (`sample.tex:566`). -/
  sample_var_le : ∀ t ≥ 1, ∀ i : Fin s,
    μ[fun ω => ‖gSamples t i ω -
        gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
      fun _ => σ ^ 2
  /-- Conditional uncorrelatedness of distinct samples given `ℱ_{t-1}` (`sample.tex:541, 1895`). -/
  sample_cond_orthog : ∀ t ≥ 1, ∀ i j : Fin s, i ≠ j →
    μ[fun ω => inner ℝ
        (gSamples t i ω - gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω))
        (gSamples t j ω - gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)) |
      ℱ (t - 1)] =ᵐ[μ] 0

/-- Parameter-server state for Distributed Adam (Algorithm 3, `sample.tex:672-695`):
the server maintains `(x, m, v)` and broadcasts `x` to all `s` workers. -/
structure ServerState (d : ℕ) where
  /-- Current parameter vector `x_t` on the server (broadcast to all workers). -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Server first-moment accumulator `m_{t-1}`. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Server second-moment accumulator `v_{t-1}`. -/
  v : EuclideanSpace ℝ (Fin d)

/-- One synchronous communication round of Algorithm 3 (`sample.tex:678-693`):
each worker `i ∈ Fin s` sends its local gradient `workerGrad i`, the server averages them and
updates `(v, m, x)`. -/
def distributedAdamRound (α_t β_t θ_t : ℝ) {s : ℕ}
    (st : ServerState d) (workerGrad : Fin s → EuclideanSpace ℝ (Fin d)) : ServerState d :=
  let gBar : EuclideanSpace ℝ (Fin d) := (s : ℝ)⁻¹ • ∑ i : Fin s, workerGrad i
  let vNew : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k => θ_t * st.v k + (1 - θ_t) * (gBar k) ^ 2
  let mNew : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k => β_t * st.m k + (1 - β_t) * gBar k
  let xNew : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k => st.x k - α_t * mNew k / Real.sqrt (vNew k)
  ⟨xNew, mNew, vNew⟩

/-- Full trajectory of Algorithm 3 (`sample.tex:672-695`), indexed so `state 0` has `(x₁, 0, ε·1)`
and `state t` holds `(x_{t+1}, m_t, v_t)` after `t` communication rounds. -/
def distributedAdamRun {Ω : Type*} {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (workerGrads : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → ServerState d
  | 0, _ => ⟨x₁, 0, WithLp.toLp 2 (fun _ => ε)⟩
  | t + 1, ω =>
      distributedAdamRound (α (t + 1)) (β (t + 1)) (θ (t + 1))
        (distributedAdamRun α β θ ε x₁ workerGrads t ω) (fun i => workerGrads (t + 1) i ω)

/-- Server iterate `x_t` at step `t ≥ 1` of Algorithm 3 (`distributedAdamX ... 1 = x₁`). -/
def distributedAdamX {Ω : Type*} {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (workerGrads : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (distributedAdamRun α β θ ε x₁ workerGrads (t - 1) ω).x

theorem distributedAdamX_def {Ω : Type*} {s : ℕ} (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (workerGrads : ℕ → Fin s → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    distributedAdamX α β θ ε x₁ workerGrads t ω =
      (distributedAdamRun α β θ ε x₁ workerGrads (t - 1) ω).x := by rfl

/-! ### Explicit Constants of Theorems 1–2 and Corollaries 1–4 -/

/-- Constant `C₂' = (β/(1-β)) / √(C₁(1-γ)θ₁) + 1` (`sample.tex:1280`). -/
def constC2' (βMax C₁ γ θ₁ : ℝ) : ℝ :=
  (βMax / (1 - βMax)) / Real.sqrt (C₁ * (1 - γ) * θ₁) + 1

theorem constC2'_def (βMax C₁ γ θ₁ : ℝ) :
    constC2' βMax C₁ γ θ₁ = (βMax / (1 - βMax)) / Real.sqrt (C₁ * (1 - γ) * θ₁) + 1 := by rfl

/-- Constant `C₂ = 2 (C₂')^2` (`sample.tex:1198, 1367`). -/
def constC2 (βMax C₁ γ θ₁ : ℝ) : ℝ :=
  2 * (constC2' βMax C₁ γ θ₁) ^ 2

theorem constC2_def (βMax C₁ γ θ₁ : ℝ) :
    constC2 βMax C₁ γ θ₁ = 2 * (constC2' βMax C₁ γ θ₁) ^ 2 := by rfl

/-- Constant `C₃` of Lemma `lem1-006` and Theorem 1 (`sample.tex:273, 1496`). -/
def constC3 (C₀ C₁ γ χ₁ L βMax θ₁ G : ℝ) : ℝ :=
  C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) *
    (C₀ ^ 2 * χ₁ * L / (C₁ * (1 - Real.sqrt γ) ^ 2) + constC2 βMax C₁ γ θ₁ * G)

theorem constC3_def (C₀ C₁ γ χ₁ L βMax θ₁ G : ℝ) :
    constC3 C₀ C₁ γ χ₁ L βMax θ₁ G =
      C₀ / (Real.sqrt C₁ * (1 - Real.sqrt γ)) *
        (C₀ ^ 2 * χ₁ * L / (C₁ * (1 - Real.sqrt γ) ^ 2) + constC2 βMax C₁ γ θ₁ * G) := by rfl

/-- Constant `C₄ = f(x₁) - f*` of Theorem 1 (`sample.tex:272`). -/
def constC4 (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) : ℝ :=
  f x₁ - fStar

theorem constC4_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (fStar : ℝ) : constC4 f x₁ fStar = f x₁ - fStar := by rfl

/-- Constant `C` of Theorem 1 (`sample.tex:269, 1763`). -/
def constC (d : ℕ) (C₀ C₃ C₄ G ε βMax χ₁ : ℝ) : ℝ :=
  2 * C₀ * Real.sqrt (G ^ 2 + ε * d) / (1 - βMax) *
    (C₄ + C₃ * C₀ * d * χ₁ * Real.log (1 + G ^ 2 / (ε * d)))

theorem constC_def (d : ℕ) (C₀ C₃ C₄ G ε βMax χ₁ : ℝ) :
    constC d C₀ C₃ C₄ G ε βMax χ₁ =
      2 * C₀ * Real.sqrt (G ^ 2 + ε * d) / (1 - βMax) *
        (C₄ + C₃ * C₀ * d * χ₁ * Real.log (1 + G ^ 2 / (ε * d))) := by rfl

/-- Constant `C'` of Theorem 1 (`sample.tex:266, 1764`). -/
def constC' (d : ℕ) (C₀ C₃ G ε βMax θ₁ : ℝ) : ℝ :=
  2 * C₀ ^ 2 * C₃ * d * Real.sqrt (G ^ 2 + ε * d) / ((1 - βMax) * θ₁)

theorem constC'_def (d : ℕ) (C₀ C₃ G ε βMax θ₁ : ℝ) :
    constC' d C₀ C₃ G ε βMax θ₁ =
      2 * C₀ ^ 2 * C₃ * d * Real.sqrt (G ^ 2 + ε * d) / ((1 - βMax) * θ₁) := by rfl

/-- `Bound(T) = (C + C' ∑_{t=1}^T α_t √(1 - θ_t)) / (T α_T)` (`sample.tex:344`). -/
def boundT (C C' : ℝ) (α θ : ℕ → ℝ) (T : ℕ) : ℝ :=
  (C + C' * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) / ((T : ℝ) * α T)

theorem boundT_def (C C' : ℝ) (α θ : ℕ → ℝ) (T : ℕ) :
    boundT C C' α θ T =
      (C + C' * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) / ((T : ℝ) * α T) := by rfl

/-- Constant `C₆` of Corollary `practical_adam` (`sample.tex:517, 1868`, with `C₁ = 1`). -/
def constC6 (α θVal L β γ G : ℝ) : ℝ :=
  1 / (1 - Real.sqrt γ) *
    (α * L / (Real.sqrt θVal * (1 - Real.sqrt γ) ^ 2) +
      2 * (2 * (β / (1 - β)) / Real.sqrt (1 - γ) + 1) ^ 2 * G)

theorem constC6_def (α θVal L β γ G : ℝ) :
    constC6 α θVal L β γ G =
      1 / (1 - Real.sqrt γ) *
        (α * L / (Real.sqrt θVal * (1 - Real.sqrt γ) ^ 2) +
          2 * (2 * (β / (1 - β)) / Real.sqrt (1 - γ) + 1) ^ 2 * G) := by rfl

/-- Literal constant `C₅` of Corollary `practical_adam` (`sample.tex:516, 1867`). -/
def constC5Literal (d : ℕ) (G ε α β C₄ C₆ θVal : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + ε * d) / (α * (1 - β)) *
    (C₄ + C₆ * d * (α / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
      4 * C₆ * d * α / Real.sqrt θVal)

theorem constC5Literal_def (d : ℕ) (G ε α β C₄ C₆ θVal : ℝ) :
    constC5Literal d G ε α β C₄ C₆ θVal =
      2 * Real.sqrt (G ^ 2 + ε * d) / (α * (1 - β)) *
        (C₄ + C₆ * d * (α / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
          4 * C₆ * d * α / Real.sqrt θVal) := by rfl

/-- Repaired constant `C₅` of Corollary `practical_adam` (valid for all `θ > 0` with `θ/T ≤ 3/4`,
replacing `4 C₆ d α / √θ` by `4 C₆ d α √θ`). -/
def constC5Repaired (d : ℕ) (G ε α β C₄ C₆ θVal : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + ε * d) / (α * (1 - β)) *
    (C₄ + C₆ * d * (α / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
      4 * C₆ * d * α * Real.sqrt θVal)

theorem constC5Repaired_def (d : ℕ) (G ε α β C₄ C₆ θVal : ℝ) :
    constC5Repaired d G ε α β C₄ C₆ θVal =
      2 * Real.sqrt (G ^ 2 + ε * d) / (α * (1 - β)) *
        (C₄ + C₆ * d * (α / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
          4 * C₆ * d * α * Real.sqrt θVal) := by rfl

/-- Constant `C₇` of Lemma `Mtmulbit` and Theorem 2 (`sample.tex:601, 1995`). -/
def constC7 (α θVal L β γ G : ℝ) : ℝ :=
  1 / (1 - Real.sqrt γ) *
    (α ^ 2 * L / (θVal * (1 - Real.sqrt γ) ^ 2) +
      2 * (2 * (β / (1 - β)) / Real.sqrt (1 - γ) + 1) ^ 2 * G * α / Real.sqrt θVal)

theorem constC7_def (α θVal L β γ G : ℝ) :
    constC7 α θVal L β γ G =
      1 / (1 - Real.sqrt γ) *
        (α ^ 2 * L / (θVal * (1 - Real.sqrt γ) ^ 2) +
          2 * (2 * (β / (1 - β)) / Real.sqrt (1 - γ) + 1) ^ 2 * G * α / Real.sqrt θVal) := by rfl

/-- Constant `C₈` of Theorem 2 (`sample.tex:597, 2105`). -/
def constC8 (T s d : ℕ) (σ θVal ε α : ℝ) : ℝ :=
  Real.sqrt T * Real.sqrt (2 * σ ^ 2 * θVal + ε * s * d) / (Real.sqrt s * α)

theorem constC8_def (T s d : ℕ) (σ θVal ε α : ℝ) :
    constC8 T s d σ θVal ε α =
      Real.sqrt T * Real.sqrt (2 * σ ^ 2 * θVal + ε * s * d) / (Real.sqrt s * α) := by rfl

/-- Constant `C₉ = √(2θ / α^2)` of Theorem 2 (`sample.tex:598, 2106`). -/
def constC9 (θVal α : ℝ) : ℝ :=
  Real.sqrt (2 * θVal / α ^ 2)

theorem constC9_def (θVal α : ℝ) :
    constC9 θVal α = Real.sqrt (2 * θVal / α ^ 2) := by rfl

/-- Repaired constant `C₁₀` of Theorem 2 (accounting for `log W_T ≤ 4θ` in Lemma `sumgv`). -/
def constC10Repaired (d s : ℕ) (β C₄ C₇ θVal σ ε : ℝ) : ℝ :=
  2 / (1 - β) *
    (C₄ + 4 * C₇ * d * θVal + 2 * C₇ * d * (1 + 2 * σ ^ 2 / (d * ε * s)) ^ ((1 : ℝ) / 4))

theorem constC10Repaired_def (d s : ℕ) (β C₄ C₇ θVal σ ε : ℝ) :
    constC10Repaired d s β C₄ C₇ θVal σ ε =
      2 / (1 - β) *
        (C₄ + 4 * C₇ * d * θVal +
          2 * C₇ * d * (1 + 2 * σ ^ 2 / (d * ε * s)) ^ ((1 : ℝ) / 4)) := by rfl

/-- Repaired constant `C₁₁` of Theorem 2 (restoring `C₇` and the factor `2d` from Lemma `sumgv`). -/
def constC11Repaired (T d : ℕ) (β C₇ θVal ε : ℝ) : ℝ :=
  4 * C₇ * d / (1 - β) * (2 * θVal / (d * ε * T)) ^ ((1 : ℝ) / 4)

theorem constC11Repaired_def (T d : ℕ) (β C₇ θVal ε : ℝ) :
    constC11Repaired T d β C₇ θVal ε =
      4 * C₇ * d / (1 - β) * (2 * θVal / (d * ε * T)) ^ ((1 : ℝ) / 4) := by rfl

/-- Combined mini-batch bound `F_T` (`sample.tex:596`) evaluated on constants `C₈, C₉, C₁₀, C₁₁`. -/
def miniBatchBoundF (T : ℕ) (C₈ C₉ C₁₀ C₁₁ : ℝ) : ℝ :=
  (Real.sqrt T)⁻¹ *
    ((4 * C₈ * C₁₀) ^ ((1 : ℝ) / 2) + (4 * C₈ * C₁₁) ^ ((2 : ℝ) / 3) +
      4 * C₉ * C₁₀ + (4 * C₉ * C₁₁) ^ 2)

theorem miniBatchBoundF_def (T : ℕ) (C₈ C₉ C₁₀ C₁₁ : ℝ) :
    miniBatchBoundF T C₈ C₉ C₁₀ C₁₁ =
      (Real.sqrt T)⁻¹ *
        ((4 * C₈ * C₁₀) ^ ((1 : ℝ) / 2) + (4 * C₈ * C₁₁) ^ ((2 : ℝ) / 3) +
          4 * C₉ * C₁₀ + (4 * C₉ * C₁₁) ^ 2) := by rfl

/-! ### Basic Positivity, Monotonicity, and Adaptedness API -/

theorem ParamRestrictions.betaMax_nonneg {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) : 0 ≤ βMax :=
  le_trans (hR.beta_nonneg 1 le_rfl) (hR.beta_le 1 le_rfl)

theorem ParamRestrictions.chi_pos {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) {t : ℕ} (ht : 1 ≤ t) :
    0 < chiSeq α θ t := by
  rw [chiSeq_def]
  exact div_pos (hR.alpha_pos t ht) (Real.sqrt_pos.mpr (sub_pos.mpr (hR.theta_lt_one t ht)))

theorem ParamRestrictions.one_le_C₀ {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) : 1 ≤ C₀ := by
  have h1 : 0 < chiSeq α θ 1 := hR.chi_pos le_rfl
  have h2 : chiSeq α θ 1 ≤ C₀ * chiSeq α θ 1 :=
    le_trans (hR.chi_le_mul_a 1 le_rfl)
      (mul_le_mul_of_nonneg_left (hR.a_le_chi 1 le_rfl) hR.C₀_pos.le)
  nlinarith

theorem ParamRestrictions.thetaLim_le_one {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) : θLim ≤ 1 := by
  apply le_of_tendsto hR.theta_tendsto
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  exact (hR.theta_lt_one t ht).le

theorem ParamRestrictions.theta_le_thetaLim {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) {t : ℕ} (ht : 1 ≤ t) : θ t ≤ θLim := by
  apply ge_of_tendsto hR.theta_tendsto
  filter_upwards [Filter.eventually_ge_atTop t] with n hn
  exact hR.theta_mono ht hn

theorem ThetaCutoff.constC1_pos {θ : ℕ → ℝ} {βMax θ' : ℝ} {N : ℕ}
    (hθ_pos : ∀ t ≥ 1, 0 < θ t) (hC : ThetaCutoff θ βMax θ' N) :
    0 < constC1 θ θ' N := by
  rw [constC1_def]
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact div_pos (hθ_pos j hj.1) hC.theta'_pos

private theorem prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem ThetaCutoff.constC1_le_one {θ : ℕ → ℝ} {βMax θ' : ℝ} {N : ℕ}
    (hθ_pos : ∀ t ≥ 1, 0 < θ t) (hC : ThetaCutoff θ βMax θ' N) :
    constC1 θ θ' N ≤ 1 := by
  rw [constC1_def]
  apply prod_le_one_real
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact (div_pos (hθ_pos j hj.1) hC.theta'_pos).le
  · intro j hj
    exact (div_le_one hC.theta'_pos).mpr (hC.le_below j hj)

theorem ThetaCutoff.gammaVal_nonneg {θ : ℕ → ℝ} {βMax θ' : ℝ} {N : ℕ}
    (hC : ThetaCutoff θ βMax θ' N) : 0 ≤ gammaVal βMax θ' := by
  rw [gammaVal_def]
  exact div_nonneg (sq_nonneg _) hC.theta'_pos.le

theorem ThetaCutoff.gammaVal_lt_one {θ : ℕ → ℝ} {βMax θ' : ℝ} {N : ℕ}
    (hC : ThetaCutoff θ βMax θ' N) : gammaVal βMax θ' < 1 := by
  rw [gammaVal_def]
  exact (div_lt_one hC.theta'_pos).mpr hC.betaMax_sq_lt

/-- Existence of the cutoff index `N` for any `θ'` with `βMax^2 < θ' < θLim` (`sample.tex:257`). -/
theorem exists_thetaCutoff_of_lt {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (h1 : βMax ^ 2 < θ') (h2 : θ' < θLim) :
    ∃ N : ℕ, ThetaCutoff θ βMax θ' N := by
  have hθ'_pos : 0 < θ' := lt_of_le_of_lt (sq_nonneg _) h1
  have hev : ∀ᶠ n in atTop, θ' < θ n :=
    hR.theta_tendsto.eventually (Ioi_mem_nhds h2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun j => θ j < θ')
  by_cases hS : S.Nonempty
  · refine ⟨S.max' hS, ⟨h1, hθ'_pos, ?_, ?_⟩⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hmax_mem : S.max' hS ∈ S := Finset.max'_mem S hS
      rw [Finset.mem_filter, Finset.mem_Icc] at hmax_mem
      exact (lt_of_le_of_lt (hR.theta_mono hj.1 hj.2) hmax_mem.2).le
    · intro j hj
      by_contra hlt
      push Not at hlt
      have hj1 : 1 ≤ j := Nat.one_le_of_lt hj
      have hjM : j ≤ M := by
        by_contra hgt
        push Not at hgt
        exact (lt_asymm hlt (hM j hgt.le)).elim
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjM⟩, hlt⟩
      exact Nat.not_lt.mpr (Finset.le_max' S j hjS) hj
  · refine ⟨0, ⟨h1, hθ'_pos, by simp, ?_⟩⟩
    intro j hj
    by_contra hlt
    push Not at hlt
    have hjM : j ≤ M := by
      by_contra hgt
      push Not at hgt
      exact (lt_asymm hlt (hM j hgt.le)).elim
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hjM⟩, hlt⟩
    exact hS ⟨j, hjS⟩

private theorem Ioc_zero_succ (n : ℕ) :
    Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
  ext j
  simp only [Finset.mem_Ioc, Finset.mem_insert]
  omega

/-- Lower bound `v_{t,k} ≥ (∏_{j=1}^t θ_j) ε` (`sample.tex:1055`). -/
theorem adamV_ge_thetaProd_mul_eps {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    thetaProd θ t 0 * ε ≤ adamV θ ε g t k := by
  induction t with
  | zero => simp [adamV]
  | succ n ih =>
    have hprod : thetaProd θ (n + 1) 0 = thetaProd θ n 0 * θ (n + 1) := by
      rw [thetaProd_def, thetaProd_def, Ioc_zero_succ n, Finset.prod_insert (by simp)]
      ring
    rw [hprod, adamV_succ]
    have hθ_pos : 0 < θ (n + 1) := hθ0 (n + 1) (Nat.succ_pos n)
    have h1m : 0 ≤ (1 - θ (n + 1)) * (g (n + 1) k) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hθ1 (n + 1) (Nat.succ_pos n)).le) (sq_nonneg _)
    nlinarith

theorem adamV_pos {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    0 < adamV θ ε g t k := by
  have hprod_pos : 0 < thetaProd θ t 0 := by
    rw [thetaProd_def]
    exact Finset.prod_pos fun j hj => hθ0 j (Finset.mem_Ioc.mp hj).1
  exact lt_of_lt_of_le (mul_pos hprod_pos hε) (adamV_ge_thetaProd_mul_eps hθ0 hθ1 g t k)

theorem adamV_ge_theta_mul_prev {θ : ℕ → ℝ} {ε : ℝ}
    (hθ1 : ∀ t ≥ 1, θ t < 1) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    θ (t + 1) * adamV θ ε g t k ≤ adamV θ ε g (t + 1) k := by
  rw [adamV_succ]
  have h1m : 0 ≤ (1 - θ (t + 1)) * (g (t + 1) k) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hθ1 (t + 1) (Nat.succ_pos t)).le) (sq_nonneg _)
  linarith

theorem adamV_ge_one_sub_theta_mul_sq {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    (1 - θ t) * (g t k) ^ 2 ≤ adamV θ ε g t k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  rw [adamV_succ]
  have hv : 0 ≤ θ (n + 1) * adamV θ ε g n k :=
    mul_nonneg (hθ0 (n + 1) (Nat.succ_pos n)).le (adamV_pos hθ0 hθ1 hε g n k).le
  linarith

theorem vSeq_pos {Ω : Type*} {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    0 < vSeq θ ε g t ω k :=
  adamV_pos hθ0 hθ1 hε (fun s => g s ω) t k

theorem vHatSeq_ge_theta_mul_vSeq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) {θ : ℕ → ℝ} {ε : ℝ}
    (hθ1 : ∀ t ≥ 1, θ t < 1) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    θ t * vSeq θ ε g (t - 1) ω k ≤ vHatSeq ℱ μ θ ε g t ω k := by
  rw [vHatSeq_apply]
  have hnonneg : 0 ≤ (1 - θ t) * deltaSqSeq ℱ μ g t ω k :=
    mul_nonneg (sub_nonneg.mpr (hθ1 t ht).le) (le_max_left _ _)
  linarith

theorem vHatSeq_pos {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    0 < vHatSeq ℱ μ θ ε g t ω k :=
  lt_of_lt_of_le (mul_pos (hθ0 t ht) (vSeq_pos hθ0 hθ1 hε g (t - 1) ω k))
    (vHatSeq_ge_theta_mul_vSeq ℱ μ hθ1 g ht ω k)

theorem vHatSeq_ge_thetaProd_mul_eps {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    thetaProd θ t 0 * ε ≤ vHatSeq ℱ μ θ ε g t ω k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  have h1 : thetaProd θ (n + 1) 0 * ε = θ (n + 1) * (thetaProd θ n 0 * ε) := by
    rw [thetaProd_def, thetaProd_def, Ioc_zero_succ n, Finset.prod_insert (by simp)]
    ring
  rw [h1]
  refine le_trans (mul_le_mul_of_nonneg_left
    (adamV_ge_thetaProd_mul_eps hθ0 hθ1 (fun s => g s ω) n k) (hθ0 (n + 1) ht).le) ?_
  exact vHatSeq_ge_theta_mul_vSeq ℱ μ hθ1 g ht ω k

/-! ### Measurability and Adaptedness of Algorithm 1 Iterates -/

section Measurability

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private theorem stronglyMeasurable_toLp {m : MeasurableSpace Ω}
    (f : Fin d → Ω → ℝ) (hf : ∀ k, StronglyMeasurable[m] (f k)) :
    StronglyMeasurable[m] (fun ω => WithLp.toLp 2 (fun k => f k ω)) := by
  have heq : (fun ω => WithLp.toLp 2 (fun k => f k ω)) =
      fun ω => ∑ k : Fin d, f k ω • EuclideanSpace.single k (1 : ℝ) := by
    funext ω
    ext j
    simp [Pi.single_apply]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ =>
    (hf k).smul stronglyMeasurable_const

private theorem stronglyMeasurable_coord {m : MeasurableSpace Ω}
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u) (k : Fin d) :
    StronglyMeasurable[m] (fun ω => u ω k) :=
  (EuclideanSpace.proj k).continuous.comp_stronglyMeasurable hu

theorem stronglyMeasurable_vSeq {ℱ : Filtration ℕ m₀} {θ : ℕ → ℝ} {ε : ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (vSeq θ ε g t) := by
  induction t with
  | zero =>
    exact stronglyMeasurable_const
  | succ n ih =>
    apply stronglyMeasurable_toLp
    intro k
    have hv : StronglyMeasurable[ℱ (n + 1)] (fun ω => vSeq θ ε g n ω k) :=
      (stronglyMeasurable_coord ih k).mono (ℱ.mono (Nat.le_succ n))
    have hg_k : StronglyMeasurable[ℱ (n + 1)] (fun ω => g (n + 1) ω k) :=
      stronglyMeasurable_coord (hg (n + 1) (Nat.succ_pos n)) k
    exact (stronglyMeasurable_const.mul hv).add (stronglyMeasurable_const.mul (hg_k.pow 2))

theorem stronglyMeasurable_mSeq {ℱ : Filtration ℕ m₀} {β : ℕ → ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (mSeq β g t) := by
  induction t with
  | zero =>
    exact stronglyMeasurable_const
  | succ n ih =>
    apply stronglyMeasurable_toLp
    intro k
    have hm : StronglyMeasurable[ℱ (n + 1)] (fun ω => mSeq β g n ω k) :=
      (stronglyMeasurable_coord ih k).mono (ℱ.mono (Nat.le_succ n))
    have hg_k : StronglyMeasurable[ℱ (n + 1)] (fun ω => g (n + 1) ω k) :=
      stronglyMeasurable_coord (hg (n + 1) (Nat.succ_pos n)) k
    exact (stronglyMeasurable_const.mul hm).add (stronglyMeasurable_const.mul hg_k)

theorem stronglyMeasurable_deltaSeq {ℱ : Filtration ℕ m₀} {α β θ : ℕ → ℝ} {ε : ℝ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (deltaSeq α β θ ε g t) := by
  apply stronglyMeasurable_toLp
  intro k
  have hm : StronglyMeasurable[ℱ t] (fun ω => mSeq β g t ω k) :=
    stronglyMeasurable_coord (stronglyMeasurable_mSeq (β := β) hg t) k
  have hv : StronglyMeasurable[ℱ t] (fun ω => vSeq θ ε g t ω k) :=
    stronglyMeasurable_coord (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hg t) k
  have hdiv : StronglyMeasurable[ℱ t]
      (fun ω => α t * mSeq β g t ω k / Real.sqrt (vSeq θ ε g t ω k)) :=
    (stronglyMeasurable_const.mul hm).div (Real.continuous_sqrt.comp_stronglyMeasurable hv)
  exact hdiv.neg

theorem stronglyMeasurable_xSeq {ℱ : Filtration ℕ m₀} {α β θ : ℕ → ℝ} {ε : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ (t - 1)] (xSeq α β θ ε x₁ g t) := by
  induction t with
  | zero =>
    exact stronglyMeasurable_const
  | succ n ih =>
    cases n with
    | zero =>
      exact stronglyMeasurable_const
    | succ m =>
      have hEq : xSeq α β θ ε x₁ g (m + 2) =
          fun ω => xSeq α β θ ε x₁ g (m + 1) ω + deltaSeq α β θ ε g (m + 1) ω := by
        funext ω
        have hsub := xSeq_succ_sub_eq_deltaSeq α β θ ε x₁ g (Nat.succ_pos m) ω
        rw [← hsub]
        abel
      rw [hEq]
      have hx : StronglyMeasurable[ℱ (m + 1)] (xSeq α β θ ε x₁ g (m + 1)) :=
        ih.mono (ℱ.mono (Nat.sub_le (m + 1) 1))
      exact hx.add (stronglyMeasurable_deltaSeq (α := α) (β := β) (θ := θ) (ε := ε) hg (m + 1))

theorem stronglyMeasurable_deltaSqSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    StronglyMeasurable[ℱ (t - 1)] (deltaSqSeq ℱ μ g t) := by
  apply stronglyMeasurable_toLp
  intro k
  have hc : StronglyMeasurable[ℱ (t - 1)] (μ[fun ω' => (g t ω' k) ^ 2 | ℱ (t - 1)]) :=
    MeasureTheory.stronglyMeasurable_condExp
  exact (continuous_const.sup continuous_id).comp_stronglyMeasurable hc

theorem stronglyMeasurable_vHatSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    {θ : ℕ → ℝ} {ε : ℝ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ (t - 1)] (vHatSeq ℱ μ θ ε g t) := by
  apply stronglyMeasurable_toLp
  intro k
  have hv : StronglyMeasurable[ℱ (t - 1)] (fun ω => vSeq θ ε g (t - 1) ω k) :=
    stronglyMeasurable_coord (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hg (t - 1)) k
  have hδ : StronglyMeasurable[ℱ (t - 1)] (fun ω => deltaSqSeq ℱ μ g t ω k) :=
    stronglyMeasurable_coord (stronglyMeasurable_deltaSqSeq ℱ μ g t) k
  exact (stronglyMeasurable_const.mul hv).add (stronglyMeasurable_const.mul hδ)

theorem stronglyMeasurable_etaHatSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    {α θ : ℕ → ℝ} {ε : ℝ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) (t : ℕ) :
    StronglyMeasurable[ℱ (t - 1)] (etaHatSeq ℱ μ α θ ε g t) := by
  apply stronglyMeasurable_toLp
  intro k
  have hv : StronglyMeasurable[ℱ (t - 1)] (fun ω => vHatSeq ℱ μ θ ε g t ω k) :=
    stronglyMeasurable_coord (stronglyMeasurable_vHatSeq ℱ μ (θ := θ) (ε := ε) hg t) k
  exact stronglyMeasurable_const.div (Real.continuous_sqrt.comp_stronglyMeasurable hv)

end Measurability

end

end

end Papers.arxiv_2101_05471
