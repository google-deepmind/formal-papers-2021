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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Stochastic First-Order Oracle Complexity of Adaptive Methods

Core definitions, Algorithm 1 (the unified preconditioned adaptive optimizer), standing
assumptions `(S1)`--`(S3)`, `(A1)`--`(A2)`, `(L1)`--`(L2)`, `(U1)`--`(U3)`, and the expected
variational-inequality performance gap `expectedGap` for `arXiv:2112.07163v2`.

## Main declarations

* `weightedInner`, `weightedNormSq`: matrix-weighted inner product and squared norm on
  `EuclideanSpace ℝ (Fin d)`.
* `expectedLoss`, `empiricalLoss`, `viSet`: expected loss, empirical average loss, and
  variational inequality solution set, bridged to `GameTheory.IsVariationalInequalitySol`.
* `clip`, `hadamardSq`: coordinate-wise clipping and Hadamard square operators.
* `DeepLearningOptimizer`: unified adaptive stochastic first-order optimizer (Algorithm 1).
* `SatisfiesS1`, `SatisfiesS2`, `SatisfiesA1`, `SatisfiesA2`, `SatisfiesL1`, `SatisfiesL2`,
  `SatisfiesU1`, `SatisfiesU2`, `SatisfiesU3`: standing analytical and probabilistic assumptions.
* `expectedGap`: average expected variational inequality residual `V(K, θ)`.

## Source correspondence

* Section 2.1 (`iiduka2021.tex`, lines 179--206): `weightedInner`, `weightedNormSq`,
  `expectedLoss`, `empiricalLoss`, `viSet`, `mem_viSet_iff_isVariationalInequalitySol`.
* Section 2.2 (`iiduka2021.tex`, lines 207--356): `clip`, `hadamardSq`, `DeepLearningOptimizer`
  (`algo:1`), `SatisfiesS1`, `SatisfiesS2`, `SatisfiesA1`, `SatisfiesA2`, `expectedGap`.
* Section 3.1 (`iiduka2021.tex`, lines 380--386): `SatisfiesL1`, `SatisfiesL2`.
* Section 3.2 (`iiduka2021.tex`, lines 457--464): `SatisfiesU1`, `SatisfiesU2`, `SatisfiesU3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

section MatrixInner

variable {d : ℕ}

/-- Matrix-weighted inner product `⟨x, y⟩_S := xᵀ (S y)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weightedInner (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, x i * S i j * y j

/-- Unfolding lemma for `weightedInner`. -/
theorem weightedInner_def (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    weightedInner S x y = ∑ i : Fin d, ∑ j : Fin d, x i * S i j * y j := by
  unfold weightedInner
  rfl

/-- Matrix-weighted squared norm `‖x‖_S² := ⟨x, x⟩_S` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weightedNormSq (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  weightedInner S x x

/-- Unfolding lemma for `weightedNormSq`. -/
theorem weightedNormSq_def (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq S x = weightedInner S x x := by
  unfold weightedNormSq
  rfl

@[simp]
theorem weightedInner_diagonal (h : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    weightedInner (Matrix.diagonal h) x y = ∑ i : Fin d, h i * x i * y i := by
  simp only [weightedInner_def, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

@[simp]
theorem weightedNormSq_diagonal (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq (Matrix.diagonal h) x = ∑ i : Fin d, h i * (x i) ^ 2 := by
  simp only [weightedNormSq_def, weightedInner_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem weightedInner_symm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    weightedInner S x y = weightedInner S y x := by
  simp only [weightedInner_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : S j i = S i j := congrFun (congrFun hS i) j
  rw [hij]
  ring

theorem weightedInner_add_left (S : Matrix (Fin d) (Fin d) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    weightedInner S (x₁ + x₂) y = weightedInner S x₁ y + weightedInner S x₂ y := by
  simp only [weightedInner_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

theorem weightedInner_add_right (S : Matrix (Fin d) (Fin d) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    weightedInner S x (y₁ + y₂) = weightedInner S x y₁ + weightedInner S x y₂ := by
  simp only [weightedInner_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem weightedInner_smul_left (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    weightedInner S (c • x) y = c * weightedInner S x y := by
  simp only [weightedInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem weightedInner_smul_right (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    weightedInner S x (c • y) = c * weightedInner S x y := by
  simp only [weightedInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem weightedNormSq_add_smul {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x v : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    weightedNormSq S (x + α • v) =
      weightedNormSq S x + 2 * α * weightedInner S x v + α ^ 2 * weightedNormSq S v := by
  simp only [weightedNormSq_def, weightedInner_add_left, weightedInner_add_right,
    weightedInner_smul_left, weightedInner_smul_right]
  rw [weightedInner_symm hS v x]
  ring

theorem weightedNormSq_nonneg_of_diagonal {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedNormSq (Matrix.diagonal h) x := by
  rw [weightedNormSq_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i) (sq_nonneg _)

end MatrixInner

section LossAndVI

variable {d n : ℕ}

/-- Expected loss `L(θ) := 𝔼_{z ∼ 𝒟}[ℓ(θ; z)]` from `(2.1)`. -/
noncomputable def expectedLoss {Z : Type*} [MeasurableSpace Z] (𝒟 : Measure Z)
    (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ℓ z θ ∂𝒟

/-- Unfolding lemma for `expectedLoss`. -/
theorem expectedLoss_def {Z : Type*} [MeasurableSpace Z] (𝒟 : Measure Z)
    (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    expectedLoss 𝒟 ℓ θ = ∫ z, ℓ z θ ∂𝒟 := by
  unfold expectedLoss
  rfl

/-- Change-of-variables identity `𝔼_{z ∼ P.map ξ}[ℓ(θ; z)] = 𝔼[ℓ(θ; ξ)]` from `(2.1)`. -/
theorem expectedLoss_map_eq {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) {ξ : Ω → Z} (hξ : AEMeasurable ξ P)
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (θ : EuclideanSpace ℝ (Fin d))
    (hℓ : AEStronglyMeasurable (fun z ↦ ℓ z θ) (P.map ξ)) :
    expectedLoss (P.map ξ) ℓ θ = ∫ ω, ℓ (ξ ω) θ ∂P := by
  rw [expectedLoss_def, integral_map hξ hℓ]

/-- Empirical average loss `L(θ; S) = (1 / n) ∑_{i ∈ [n]} ℓ_i(θ)` from `(2.2)`. -/
noncomputable def empiricalLoss (ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ i θ

/-- Unfolding lemma for `empiricalLoss`. -/
theorem empiricalLoss_def (ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss ℓ θ = (1 / (n : ℝ)) * ∑ i : Fin n, ℓ i θ := by
  unfold empiricalLoss
  rfl

/-- Variational inequality solution set `VI(S, ∇L) = {θ⋆ ∈ S | ∀ θ ∈ S, ⟨θ⋆ - θ, ∇L(θ⋆)⟩ ≤ 0}`. -/
def viSet (S : Set (EuclideanSpace ℝ (Fin d)))
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θStar ∈ S | ∀ θ ∈ S, inner ℝ (θStar - θ) (gradL θStar) ≤ 0}

@[simp]
theorem mem_viSet_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} :
    θStar ∈ viSet S gradL ↔ θStar ∈ S ∧ ∀ θ ∈ S, inner ℝ (θStar - θ) (gradL θStar) ≤ 0 := by
  unfold viSet
  rfl

theorem mem_viSet_iff_isVariationalInequalitySol {S : Set (EuclideanSpace ℝ (Fin d))}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} :
    θStar ∈ viSet S gradL ↔ GameTheory.IsVariationalInequalitySol S gradL θStar := by
  rw [mem_viSet_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun θ _ ↦ ?_
  have hneg : θ - θStar = -(θStar - θ) := by abel
  rw [hneg, inner_neg_right, real_inner_comm]
  constructor
  · intro h; linarith
  · intro h; linarith

end LossAndVI

section OperatorsAndConstants

/-- Coordinate-wise clipping operator `C(x, l, u)` used in AMSBound. -/
noncomputable def clip (x l u : ℝ) : ℝ :=
  if x < l then l else if u < x then u else x

/-- Unfolding lemma for `clip`. -/
theorem clip_def (x l u : ℝ) :
    clip x l u = if x < l then l else if u < x then u else x := by
  unfold clip
  rfl

theorem clip_of_lt {x l u : ℝ} (h : x < l) : clip x l u = l := by
  simp [clip_def, h]

theorem clip_of_gt {x l u : ℝ} (hl : l ≤ u) (h : u < x) : clip x l u = u := by
  have hnl : ¬ x < l := not_lt.mpr (le_trans hl (le_of_lt h))
  simp [clip_def, hnl, h]

theorem clip_of_mem_Icc {x l u : ℝ} (h : x ∈ Set.Icc l u) : clip x l u = x := by
  have hnl : ¬ x < l := not_lt.mpr h.1
  have hnu : ¬ u < x := not_lt.mpr h.2
  simp [clip_def, hnl, hnu]

theorem clip_pos {x l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) : 0 < clip x l u := by
  by_cases h1 : x < l
  · rw [clip_of_lt h1]; exact hl
  · by_cases h2 : u < x
    · rw [clip_of_gt hlu h2]; exact lt_of_lt_of_le hl hlu
    · rw [clip_of_mem_Icc ⟨not_lt.mp h1, not_lt.mp h2⟩]
      exact lt_of_lt_of_le hl (not_lt.mp h1)

/-- Coordinate-wise Hadamard square `x ⊙ x := (x_i²)ᵢ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hadamardSq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i) ^ 2)

/-- Unfolding lemma for `hadamardSq`. -/
theorem hadamardSq_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hadamardSq x = WithLp.toLp 2 (fun i ↦ (x i) ^ 2) := by
  unfold hadamardSq
  rfl

@[simp]
theorem hadamardSq_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamardSq x i = (x i) ^ 2 := by
  unfold hadamardSq
  rfl

/-- Shorthand `β̃ := 1 - β`. -/
def betaTilde (β : ℝ) : ℝ := 1 - β

/-- Shorthand `γ̃ := 1 - γ`. -/
def gammaTilde (γ : ℝ) : ℝ := 1 - γ

/-- Shorthand `γ̃_k := 1 - γ^{k+1}`. -/
def gammaTildeSeq (γ : ℝ) (k : ℕ) : ℝ := 1 - γ ^ (k + 1)

theorem betaTilde_def (β : ℝ) : betaTilde β = 1 - β := by
  unfold betaTilde
  rfl

theorem gammaTilde_def (γ : ℝ) : gammaTilde γ = 1 - γ := by
  unfold gammaTilde
  rfl

theorem gammaTildeSeq_def (γ : ℝ) (k : ℕ) : gammaTildeSeq γ k = 1 - γ ^ (k + 1) := by
  unfold gammaTildeSeq
  rfl

theorem betaTilde_pos {β : ℝ} (hβ : β < 1) : 0 < betaTilde β :=
  sub_pos.mpr hβ

theorem betaTilde_le_one {β : ℝ} (hβ : 0 ≤ β) : betaTilde β ≤ 1 :=
  sub_le_self 1 hβ

theorem gammaTilde_pos {γ : ℝ} (hγ : γ < 1) : 0 < gammaTilde γ :=
  sub_pos.mpr hγ

theorem gammaTildeSeq_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (k : ℕ) :
    0 < gammaTildeSeq γ k := by
  rw [gammaTildeSeq_def]
  exact sub_pos.mpr (pow_lt_one₀ hγ₀ hγ₁ (Nat.succ_ne_zero k))

theorem gammaTilde_le_gammaTildeSeq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (k : ℕ) :
    gammaTilde γ ≤ gammaTildeSeq γ k := by
  rw [gammaTilde_def, gammaTildeSeq_def]
  have hpow : γ ^ (k + 1) ≤ γ := by
    calc
      γ ^ (k + 1) = γ ^ k * γ := pow_succ γ k
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right (pow_le_one₀ hγ₀ hγ₁) hγ₀
      _ = γ := one_mul γ
  linarith

theorem gammaTildeSeq_le_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (k : ℕ) :
    gammaTildeSeq γ k ≤ 1 := by
  rw [gammaTildeSeq_def]
  exact sub_le_self 1 (pow_nonneg hγ₀ _)

theorem gammaTildeSeq_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {j k : ℕ} (hjk : j ≤ k) :
    gammaTildeSeq γ j ≤ gammaTildeSeq γ k := by
  rw [gammaTildeSeq_def, gammaTildeSeq_def]
  have hpow : γ ^ (k + 1) ≤ γ ^ (j + 1) :=
    pow_le_pow_of_le_one hγ₀ hγ₁ (Nat.add_le_add_right hjk 1)
  linarith

/-- Minimum initial diagonal entry `h_0^* := min_{i ∈ [d]} h_{0,i}`. -/
noncomputable def h0Min {d : ℕ} [NeZero d] (h0 : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty h0

/-- Unfolding lemma for `h0Min`. -/
theorem h0Min_def {d : ℕ} [NeZero d] (h0 : Fin d → ℝ) :
    h0Min h0 = Finset.univ.inf' Finset.univ_nonempty h0 := by
  unfold h0Min
  rfl

/-- Maximum coordinate bound `H := max_{i ∈ [d]} H_i`. -/
noncomputable def hMax {d : ℕ} [NeZero d] (H : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty H

/-- Unfolding lemma for `hMax`. -/
theorem hMax_def {d : ℕ} [NeZero d] (H : Fin d → ℝ) :
    hMax H = Finset.univ.sup' Finset.univ_nonempty H := by
  unfold hMax
  rfl

theorem h0Min_le {d : ℕ} [NeZero d] (h0 : Fin d → ℝ) (i : Fin d) :
    h0Min h0 ≤ h0 i :=
  Finset.inf'_le h0 (Finset.mem_univ i)

theorem h0Min_pos {d : ℕ} [NeZero d] {h0 : Fin d → ℝ} (hh0 : ∀ i, 0 < h0 i) :
    0 < h0Min h0 := by
  rw [h0Min, Finset.lt_inf'_iff]
  intro i _
  exact hh0 i

theorem le_hMax {d : ℕ} [NeZero d] (H : Fin d → ℝ) (i : Fin d) :
    H i ≤ hMax H :=
  Finset.le_sup' H (Finset.mem_univ i)

theorem hMax_pos {d : ℕ} [NeZero d] {H : Fin d → ℝ} (hH : ∀ i, 0 < H i) :
    0 < hMax H := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin d))
  exact lt_of_lt_of_le (hH i) (le_hMax H i)

end OperatorsAndConstants

section Algorithm1

/-- Mini-batch stochastic gradient estimate
`∇L_{B_k}(θ_k) := (1 / b) ∑_{i ∈ [b]} G_{ξ_{k,i}}(θ_k)` from condition `(S3)`. -/
noncomputable def batchGrad {d b : ℕ} {Ω Ξ : Type*}
    (oracle : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin b → Ω → Ξ) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ((1 : ℝ) / (b : ℝ)) • ∑ i : Fin b, oracle (ξ k i ω) (θ k ω)

/-- Unfolding lemma for `batchGrad`. -/
theorem batchGrad_def {d b : ℕ} {Ω Ξ : Type*}
    (oracle : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin b → Ω → Ξ) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    batchGrad oracle ξ θ k ω = ((1 : ℝ) / (b : ℝ)) • ∑ i : Fin b, oracle (ξ k i ω) (θ k ω) := by
  unfold batchGrad
  rfl

/-- Unified stochastic adaptive optimization algorithm (Algorithm 1 in `arXiv:2112.07163v2`). -/
structure DeepLearningOptimizer (d b : ℕ) (Ω Ξ : Type*) where
  /-- Constant learning rate `α ∈ (0, +∞)`. -/
  α : ℝ
  /-- First-moment momentum parameter `β ∈ [0, 1)`. -/
  β : ℝ
  /-- Bias-correction decay parameter `γ ∈ [0, 1)`. -/
  γ : ℝ
  /-- Positivity of learning rate `α`. -/
  hα : 0 < α
  /-- Lower bound `0 ≤ β`. -/
  hβ₀ : 0 ≤ β
  /-- Upper bound `β < 1`. -/
  hβ₁ : β < 1
  /-- Lower bound `0 ≤ γ`. -/
  hγ₀ : 0 ≤ γ
  /-- Upper bound `γ < 1`. -/
  hγ₁ : γ < 1
  /-- Positive mini-batch size `b ≥ 1`. -/
  hb : 0 < b
  /-- Parameter domain `S ⊂ ℝ^d`. -/
  S : Set (EuclideanSpace ℝ (Fin d))
  /-- Expected objective function `L : ℝ^d → ℝ`. -/
  L : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Exact gradient `∇L : ℝ^d → ℝ^d`. -/
  gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Stochastic first-order oracle `G_ξ(θ)`. -/
  oracle : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Independent batch sample variables `ξ_{k,i}`. -/
  ξ : ℕ → Fin b → Ω → Ξ
  /-- Parameter iterate sequence `(θ_k)_{k ∈ ℕ}`. -/
  θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- First-moment buffer `(m_k)_{k ∈ ℕ}` (with `m_{-1} = 0`). -/
  m : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Bias-corrected first moment `(m̂_k)_{k ∈ ℕ}`. -/
  mHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Positive diagonal entries `(h_{k,i})` of `H_k = diag(h_{k,i}) ∈ S_{++}^d ∩ D^d`. -/
  hDiag : ℕ → Ω → Fin d → ℝ
  /-- Search direction `(d_k)_{k ∈ ℕ}` solving `H_k d_k = -m̂_k`. -/
  dir : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Feasibility `θ_k ∈ S` for all `k ∈ ℕ`. -/
  theta_mem : ∀ k ω, θ k ω ∈ S
  /-- Strict positivity of diagonal entries `h_{k,i} > 0`. -/
  hDiag_pos : ∀ k ω i, 0 < hDiag k ω i
  /-- Base step `m_0 = (1 - β) ∇L_{B_0}(θ_0)` since `m_{-1} = 0`. -/
  m_zero : ∀ ω, m 0 ω = (1 - β) • batchGrad oracle ξ θ 0 ω
  /-- Momentum recursion `m_{k+1} = β m_k + (1 - β) ∇L_{B_{k+1}}(θ_{k+1})`. -/
  m_succ : ∀ k ω, m (k + 1) ω = β • m k ω + (1 - β) • batchGrad oracle ξ θ (k + 1) ω
  /-- Bias correction `m̂_k = (1 - γ^{k+1})^{-1} m_k`. -/
  mHat_eq : ∀ k ω, mHat k ω = (1 - γ ^ (k + 1))⁻¹ • m k ω
  /-- Linear system `H_k d_k = -m̂_k`. -/
  dir_eq : ∀ k ω, Matrix.mulVec (Matrix.diagonal (hDiag k ω)) (dir k ω).ofLp = -(mHat k ω).ofLp
  /-- Parameter update `θ_{k+1} = θ_k + α d_k`. -/
  theta_succ : ∀ k ω, θ (k + 1) ω = θ k ω + α • dir k ω

namespace DeepLearningOptimizer

variable {d b : ℕ} {Ω Ξ : Type*} (opt : DeepLearningOptimizer d b Ω Ξ)

/-- Diagonal preconditioning matrix `H_k := diag(h_{k,i})`. -/
noncomputable def precondMatrix (k : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (opt.hDiag k ω)

/-- Unfolding lemma for `precondMatrix`. -/
@[simp]
theorem precondMatrix_def (k : ℕ) (ω : Ω) :
    opt.precondMatrix k ω = Matrix.diagonal (opt.hDiag k ω) := by
  unfold precondMatrix
  rfl

/-- Previous momentum vector `m_{k-1}`, defined as `0` for `k = 0` and `m_{k-1}` for `k ≥ 1`. -/
noncomputable def prevMomentum : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | k + 1, ω => opt.m k ω

@[simp]
theorem prevMomentum_zero (ω : Ω) : opt.prevMomentum 0 ω = 0 := by
  unfold prevMomentum
  rfl

@[simp]
theorem prevMomentum_succ (k : ℕ) (ω : Ω) : opt.prevMomentum (k + 1) ω = opt.m k ω := by
  unfold prevMomentum
  rfl

theorem m_eq_prevMomentum (k : ℕ) (ω : Ω) :
    opt.m k ω =
      opt.β • opt.prevMomentum k ω +
        (1 - opt.β) • batchGrad opt.oracle opt.ξ opt.θ k ω := by
  cases k with
  | zero =>
    simp [prevMomentum_zero, opt.m_zero ω]
  | succ k =>
    simp [prevMomentum_succ, opt.m_succ k ω]

theorem precondMatrix_isSymm (k : ℕ) (ω : Ω) : (opt.precondMatrix k ω).IsSymm :=
  Matrix.isSymm_diagonal (opt.hDiag k ω)

theorem precondMatrix_posDef (k : ℕ) (ω : Ω) : (opt.precondMatrix k ω).PosDef :=
  Matrix.PosDef.diagonal (opt.hDiag_pos k ω)

@[simp]
theorem dir_apply (k : ℕ) (ω : Ω) (i : Fin d) :
    opt.dir k ω i = -(opt.mHat k ω i) / opt.hDiag k ω i := by
  have hrow := congrFun (opt.dir_eq k ω) i
  rw [Matrix.mulVec_diagonal, mul_comm] at hrow
  have hpos : opt.hDiag k ω i ≠ 0 := ne_of_gt (opt.hDiag_pos k ω i)
  exact (eq_div_iff_mul_eq hpos).mpr hrow

/-- Standing condition `(S1)`: `L` is continuously differentiable with gradient `gradL`. -/
def SatisfiesS1 : Prop :=
  ContDiff ℝ 1 opt.L ∧ ∀ θ, HasGradientAt opt.L (opt.gradL θ) θ

@[simp]
theorem satisfiesS1_iff :
    opt.SatisfiesS1 ↔ ContDiff ℝ 1 opt.L ∧ ∀ θ, HasGradientAt opt.L (opt.gradL θ) θ :=
  Iff.rfl

/-- Standing condition `(S2)` (with `(S3)` batch estimator): adaptedness, integrability,
conditional unbiasedness `(2.4)`, variance bound `(2.5)`, and conditional batch orthogonality. -/
structure SatisfiesS2 [MeasurableSpace Ω] (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (σSq : ℝ) : Prop where
  /-- Nonnegative noise variance bound `σ² ≥ 0`. -/
  hσ : 0 ≤ σSq
  /-- Sub-σ-algebra bound `ℱ k ≤ mΩ`. -/
  hℱ_le : ∀ k, ℱ k ≤ ‹MeasurableSpace Ω›
  /-- Measurability of `θ_k` with respect to history `ℱ k`. -/
  θ_measurable : ∀ k, StronglyMeasurable[ℱ k] (opt.θ k)
  /-- Measurability of `m_{k-1}` with respect to history `ℱ k`. -/
  prevMomentum_measurable : ∀ k, StronglyMeasurable[ℱ k] (opt.prevMomentum k)
  /-- Integrability of `‖θ_k‖²`. -/
  θ_norm_sq_integrable : ∀ k, Integrable (fun ω ↦ ‖opt.θ k ω‖ ^ 2) μ
  /-- Integrability of `‖m_{k-1}‖²`. -/
  prevMomentum_norm_sq_integrable : ∀ k, Integrable (fun ω ↦ ‖opt.prevMomentum k ω‖ ^ 2) μ
  /-- Integrability of `‖∇L(θ_k)‖²`. -/
  gradL_norm_sq_integrable : ∀ k, Integrable (fun ω ↦ ‖opt.gradL (opt.θ k ω)‖ ^ 2) μ
  /-- A.e.-strong measurability of `G_{ξ_{k,i}}(θ_k)`. -/
  oracle_aestronglyMeasurable :
    ∀ k (i : Fin b), AEStronglyMeasurable (fun ω ↦ opt.oracle (opt.ξ k i ω) (opt.θ k ω)) μ
  /-- Integrability of `‖G_{ξ_{k,i}}(θ_k)‖²`. -/
  oracle_norm_sq_integrable :
    ∀ k (i : Fin b), Integrable (fun ω ↦ ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖ ^ 2) μ
  /-- Integrability of `‖θ_k - θ‖_{H_k}²`. -/
  weighted_curr_integrable :
    ∀ k (θ : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ω ↦ weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ)) μ
  /-- Integrability of `‖θ_{k+1} - θ‖_{H_k}²`. -/
  weighted_next_integrable :
    ∀ k (θ : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ω ↦ weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ)) μ
  /-- Integrability of `‖d_k‖_{H_k}²`. -/
  weighted_dir_integrable :
    ∀ k, Integrable (fun ω ↦ weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω)) μ
  /-- Conditional unbiasedness `𝔼[G_{ξ_{k,i}}(θ_k) | ℱ_k] = ∇L(θ_k)`. -/
  oracle_condExp_eq :
    ∀ k (i : Fin b) (j : Fin d),
      μ[fun ω ↦ opt.oracle (opt.ξ k i ω) (opt.θ k ω) j | ℱ k] =ᵐ[μ]
        fun ω ↦ opt.gradL (opt.θ k ω) j
  /-- Stochastic gradient variance bound `𝔼[‖G_{ξ_{k,i}}(θ_k) - ∇L(θ_k)‖²] ≤ σ²`. -/
  oracle_var_le :
    ∀ k (i : Fin b),
      ∫ ω, ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω) - opt.gradL (opt.θ k ω)‖ ^ 2 ∂μ ≤ σSq
  /-- Conditional orthogonality of distinct batch samples in `B_k`. -/
  oracle_batch_orth :
    ∀ k (i j : Fin b), i ≠ j →
      ∫ ω, inner ℝ (opt.oracle (opt.ξ k i ω) (opt.θ k ω) - opt.gradL (opt.θ k ω))
        (opt.oracle (opt.ξ k j ω) (opt.θ k ω) - opt.gradL (opt.θ k ω)) ∂μ = 0

/-- Standing condition `(A1)`: coordinate-wise monotonicity `h_{k+1,i} ≥ h_{k,i}`. -/
def SatisfiesA1 : Prop :=
  ∀ k ω i, opt.hDiag k ω i ≤ opt.hDiag (k + 1) ω i

@[simp]
theorem satisfiesA1_iff :
    opt.SatisfiesA1 ↔ ∀ k ω i, opt.hDiag k ω i ≤ opt.hDiag (k + 1) ω i :=
  Iff.rfl

/-- Standing condition `(A2)`: uniform expectation upper bound `sup_k 𝔼[h_{k,i}] ≤ H_i`. -/
def SatisfiesA2 [MeasurableSpace Ω] (μ : Measure Ω) (H : Fin d → ℝ) : Prop :=
  (∀ i, 0 < H i) ∧
    (∀ k i, Integrable (fun ω ↦ opt.hDiag k ω i) μ) ∧
    (∀ k i, ∫ ω, opt.hDiag k ω i ∂μ ≤ H i)

@[simp]
theorem satisfiesA2_iff [MeasurableSpace Ω] (μ : Measure Ω) (H : Fin d → ℝ) :
    opt.SatisfiesA2 μ H ↔
      (∀ i, 0 < H i) ∧
        (∀ k i, Integrable (fun ω ↦ opt.hDiag k ω i) μ) ∧
        (∀ k i, ∫ ω, opt.hDiag k ω i ∂μ ≤ H i) :=
  Iff.rfl

/-- Standing condition `(L1)`: bounded expected squared gradient norm `𝔼[‖∇L(θ_k)‖²] ≤ P²`. -/
def SatisfiesL1 [MeasurableSpace Ω] (μ : Measure Ω) (P : ℝ) : Prop :=
  0 < P ∧ ∀ k, ∫ ω, ‖opt.gradL (opt.θ k ω)‖ ^ 2 ∂μ ≤ P ^ 2

@[simp]
theorem satisfiesL1_iff [MeasurableSpace Ω] (μ : Measure Ω) (P : ℝ) :
    opt.SatisfiesL1 μ P ↔ 0 < P ∧ ∀ k, ∫ ω, ‖opt.gradL (opt.θ k ω)‖ ^ 2 ∂μ ≤ P ^ 2 :=
  Iff.rfl

/-- Standing condition `(L2)`: uniform coordinate-wise iterate bound
`(θ_{k,i} - θ_i)² ≤ Dist(θ)`. -/
def SatisfiesL2 (dist : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ θ ∈ opt.S, 0 < dist θ ∧ ∀ k ω i, (opt.θ k ω i - θ i) ^ 2 ≤ dist θ

@[simp]
theorem satisfiesL2_iff (dist : EuclideanSpace ℝ (Fin d) → ℝ) :
    opt.SatisfiesL2 dist ↔
      ∀ θ ∈ opt.S, 0 < dist θ ∧ ∀ k ω i, (opt.θ k ω i - θ i) ^ 2 ≤ dist θ :=
  Iff.rfl

/-- Standing condition `(U1)`: lower bound on expected preconditioned direction norm. -/
def SatisfiesU1 [MeasurableSpace Ω] (μ : Measure Ω) (σSq c1 : ℝ) : Prop :=
  0 ≤ c1 ∧ c1 ≤ 1 ∧
    ∀ k, c1 * σSq / (b : ℝ) ≤ ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ

@[simp]
theorem satisfiesU1_iff [MeasurableSpace Ω] (μ : Measure Ω) (σSq c1 : ℝ) :
    opt.SatisfiesU1 μ σSq c1 ↔
      0 ≤ c1 ∧ c1 ≤ 1 ∧
        ∀ k, c1 * σSq / (b : ℝ) ≤ ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ :=
  Iff.rfl

/-- Standing condition `(U2)`: lower bound on expected momentum alignment at `θ^* ∈ VI(S, ∇L)`. -/
def SatisfiesU2 [MeasurableSpace Ω] (μ : Measure Ω) (σSq P c2 : ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  θStar ∈ viSet opt.S opt.gradL ∧ 0 ≤ c2 ∧
    ∀ k, -(c2 * (σSq / (b : ℝ) + P ^ 2)) ≤
      ∫ ω, inner ℝ (θStar - opt.θ k ω) (opt.prevMomentum k ω) ∂μ

@[simp]
theorem satisfiesU2_iff [MeasurableSpace Ω] (μ : Measure Ω) (σSq P c2 : ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    opt.SatisfiesU2 μ σSq P c2 θStar ↔
      θStar ∈ viSet opt.S opt.gradL ∧ 0 ≤ c2 ∧
        ∀ k, -(c2 * (σSq / (b : ℝ) + P ^ 2)) ≤
          ∫ ω, inner ℝ (θStar - opt.θ k ω) (opt.prevMomentum k ω) ∂μ :=
  Iff.rfl

/-- Standing condition `(U3)`: weighted distance contraction gap `X(θ^*) > 0`. -/
def SatisfiesU3 [MeasurableSpace Ω] (μ : Measure Ω)
    (θStar : EuclideanSpace ℝ (Fin d)) (X : ℝ) : Prop :=
  θStar ∈ viSet opt.S opt.gradL ∧ 0 < X ∧
    ∀ k, 1 ≤ k →
      X ≤ (1 - opt.γ) * ∫ ω, weightedNormSq (opt.precondMatrix 1 ω) (opt.θ 1 ω - θStar) ∂μ -
        ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θStar) ∂μ

@[simp]
theorem satisfiesU3_iff [MeasurableSpace Ω] (μ : Measure Ω)
    (θStar : EuclideanSpace ℝ (Fin d)) (X : ℝ) :
    opt.SatisfiesU3 μ θStar X ↔
      θStar ∈ viSet opt.S opt.gradL ∧ 0 < X ∧
        ∀ k, 1 ≤ k →
          X ≤ (1 - opt.γ) * ∫ ω, weightedNormSq (opt.precondMatrix 1 ω) (opt.θ 1 ω - θStar) ∂μ -
            ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θStar) ∂μ :=
  Iff.rfl

/-- Expected variational inequality gap `V(K, θ) := (1 / K) ∑_{k=1}^K 𝔼[⟨θ_k - θ, ∇L(θ_k)⟩]`. -/
noncomputable def expectedGap [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 : ℝ) / (K : ℝ)) *
    ∑ k ∈ Finset.Icc 1 K, ∫ ω, inner ℝ (opt.θ k ω - θ) (opt.gradL (opt.θ k ω)) ∂μ

/-- Unfolding lemma for `expectedGap`. -/
theorem expectedGap_def [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    opt.expectedGap μ K θ =
      ((1 : ℝ) / (K : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, ∫ ω, inner ℝ (opt.θ k ω - θ) (opt.gradL (opt.θ k ω)) ∂μ := by
  unfold expectedGap
  rfl

end DeepLearningOptimizer

end Algorithm1

end Papers.arxiv_2112_07163
