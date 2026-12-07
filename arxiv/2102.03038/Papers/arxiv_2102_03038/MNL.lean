module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Papers.arxiv_2102_03038.Factors

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-Product Personalized Pricing: Latent Class Multinomial Logit (LC-MNL)

Formalization of Section 4.2 ("Latent Class MNL", lines 293–305) of Guillermo Gallego and
Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized Pricing"
(`arXiv:2102.03038v2`), proved under standard Lean axioms:

1. **LC-MNL choice probabilities (lines 295–296, 299)**: product choice probability
   `mnlSegmentDemand`, outside-option probability `mnlNoPurchaseProb`, multi-segment `lcMnlDemand`,
   positivity, and `(∑ i, mnlSegmentDemand a b i p) + mnlNoPurchaseProb a b p = 1`.
2. **Jacobian formula, `P1`, and `P2` characterization (lines 297–299)**: Fréchet derivative
   `hasFDerivAt_mnlSegmentDemand`, coordinate Jacobian `jacobianMatrix_mnlSegmentDemand`,
   transpose gradient-matrix identity `transpose_jacobianMatrix_mnlSegmentDemand` matching
   `diag(b^j)[d^j(p) d^j(p)' - diag(d^j(p))]`, global `P1` (`mnlSegmentDemand_isWeakSubstitutes`),
   exact `P2` characterizations `mnlSegmentDemand_isAggregateMonotoneAlong_iff` and
   `mnlSegmentDemand_isAggregateMonotoneAlongOn_nonneg_iff`, normalized reduction
   `mnl_weightedDemand_le_one_iff`, and unconditional `P2` for `f = e`
   (`mnlSegmentDemand_isAggregateMonotoneAlong_one`).
3. **Optimal personalized markup (line 299)**: `mnlMarkupProfit`, `IsMNLMarkupEq`, existence and
   uniqueness `existsUnique_isMNLMarkupEq`, positivity `mnlMarkup_pos`, global profit bound
   `mnlSegmentProfit_le_markup` at `p̄_i = 1 / b_i + m`, and `optPersonalizedSegmentProfit_mnl_eq`.
4. **Corollary 3 (lines 301–305)**: unconditional uniform-pricing guarantee
   `mnl_uniform_pricing_bound` (`R̄ ≤ β R^e ≤ β R^*`), product-independent sensitivity equivalences
   `mnl_economicFactor_eq_smul_one` and `mnl_robustFactor_eq_smul_one`, direct `A1` proof
   `mnl_filteredDemand_le_factorDemand_of_at_pBar`, and general factor bound
   `mnl_general_factor_bound` (`R̄ ≤ β R^f ≤ β R^*`) from `d^j(p̄^j)' f ≤ min_i f_i` at `p̄^j`.

## Notational note

In Section 4.2 (line 298), `∇d^j(p) = diag(b^j)[d^j(p) d^j(p)' - diag(d^j(p))]` uses the
column-gradient convention with `(k, i)` entry `∂d_{ij}(p) / ∂p_k`. Under the standard row-output
Jacobian `Complementarity.jacobianMatrix` with `(i, k)` entry
`(d_{ij}(p) d_{kj}(p) - δ_{ik} d_{ij}(p)) b_{kj}`, the paper's matrix equals the transpose
(`transpose_jacobianMatrix_mnlSegmentDemand`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03038

open Finset Matrix Set

/-! ### 1. LC-MNL Choice Probabilities and Basic Properties -/

section ChoiceProbabilities

variable {N M : Type*} [Fintype N]

private lemma mnlDenom_pos (a b p : N → ℝ) :
    0 < 1 + ∑ k : N, Real.exp (a k - b k * p k) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ ↦ (Real.exp_pos (a k - b k * p k)).le)

/-- Single-segment MNL expected demand (choice probability) for product `i` at price vector `p`:
`d_i(p) = exp(a_i - b_i p_i) / (1 + ∑_k exp(a_k - b_k p_k))`. -/
noncomputable def mnlSegmentDemand (a b : N → ℝ) (i : N) (p : N → ℝ) : ℝ :=
  Real.exp (a i - b i * p i) / (1 + ∑ k : N, Real.exp (a k - b k * p k))

/-- Definitional formula for `mnlSegmentDemand`. -/
theorem mnlSegmentDemand_def (a b : N → ℝ) (i : N) (p : N → ℝ) :
    mnlSegmentDemand a b i p =
      Real.exp (a i - b i * p i) / (1 + ∑ k : N, Real.exp (a k - b k * p k)) :=
  rfl

/-- Outside-option (no-purchase) MNL choice probability
`d_0(p) = 1 / (1 + ∑_k exp(a_k - b_k p_k))`. -/
noncomputable def mnlNoPurchaseProb (a b : N → ℝ) (p : N → ℝ) : ℝ :=
  1 / (1 + ∑ k : N, Real.exp (a k - b k * p k))

/-- Definitional formula for `mnlNoPurchaseProb`. -/
theorem mnlNoPurchaseProb_def (a b : N → ℝ) (p : N → ℝ) :
    mnlNoPurchaseProb a b p = 1 / (1 + ∑ k : N, Real.exp (a k - b k * p k)) :=
  rfl

/-- Multi-segment Latent Class MNL (LC-MNL) demand family `d_{ij}(p)` with intrinsic utilities
`a j : N → ℝ` and price sensitivities `b j : N → ℝ` for each segment `j : M`. -/
noncomputable def lcMnlDemand (a b : M → N → ℝ) (j : M) (i : N) (p : N → ℝ) : ℝ :=
  mnlSegmentDemand (a j) (b j) i p

/-- Definitional formula for `lcMnlDemand`. -/
theorem lcMnlDemand_def (a b : M → N → ℝ) (j : M) (i : N) (p : N → ℝ) :
    lcMnlDemand a b j i p = mnlSegmentDemand (a j) (b j) i p :=
  rfl

/-- Every product choice probability in an MNL model is strictly positive. -/
theorem mnlSegmentDemand_pos (a b : N → ℝ) (i : N) (p : N → ℝ) :
    0 < mnlSegmentDemand a b i p :=
  div_pos (Real.exp_pos _) (mnlDenom_pos a b p)

/-- Nonnegativity of `mnlSegmentDemand`. -/
theorem mnlSegmentDemand_nonneg (a b : N → ℝ) (i : N) (p : N → ℝ) :
    0 ≤ mnlSegmentDemand a b i p :=
  (mnlSegmentDemand_pos a b i p).le

/-- The no-purchase probability in an MNL model is strictly positive. -/
theorem mnlNoPurchaseProb_pos (a b : N → ℝ) (p : N → ℝ) :
    0 < mnlNoPurchaseProb a b p :=
  div_pos zero_lt_one (mnlDenom_pos a b p)

/-- Product choice probabilities plus the outside-option probability sum to `1`. -/
theorem sum_mnlSegmentDemand_add_noPurchase_eq_one (a b : N → ℝ) (p : N → ℝ) :
    (∑ i : N, mnlSegmentDemand a b i p) + mnlNoPurchaseProb a b p = 1 := by
  simp only [mnlSegmentDemand_def, mnlNoPurchaseProb_def, ← Finset.sum_div, ← add_div]
  rw [add_comm _ 1, div_self (mnlDenom_pos a b p).ne']

/-- Total purchase probability across all products equals `1 - mnlNoPurchaseProb a b p`. -/
theorem sum_mnlSegmentDemand_eq_one_sub_noPurchase (a b : N → ℝ) (p : N → ℝ) :
    ∑ i : N, mnlSegmentDemand a b i p = 1 - mnlNoPurchaseProb a b p :=
  eq_sub_of_add_eq (sum_mnlSegmentDemand_add_noPurchase_eq_one a b p)

/-- Total purchase probability across all products is strictly less than `1`. -/
theorem sum_mnlSegmentDemand_lt_one (a b : N → ℝ) (p : N → ℝ) :
    ∑ i : N, mnlSegmentDemand a b i p < 1 := by
  linarith [sum_mnlSegmentDemand_add_noPurchase_eq_one a b p, mnlNoPurchaseProb_pos a b p]

/-- Individual MNL choice probability `mnlSegmentDemand a b i p` is strictly less than `1`. -/
theorem mnlSegmentDemand_lt_one (a b : N → ℝ) (i : N) (p : N → ℝ) :
    mnlSegmentDemand a b i p < 1 := by
  have hle : mnlSegmentDemand a b i p ≤ ∑ k : N, mnlSegmentDemand a b k p :=
    Finset.single_le_sum (fun k _ ↦ mnlSegmentDemand_nonneg a b k p) (Finset.mem_univ i)
  exact hle.trans_lt (sum_mnlSegmentDemand_lt_one a b p)

end ChoiceProbabilities

/-! ### 2. Exact Jacobian Formula, Weak Substitutes (`P1`), and `P2` Characterization -/

section JacobianAndSubstitutes

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Explicit continuous linear Fréchet derivative of the MNL demand map
`p ↦ (fun i ↦ mnlSegmentDemand a b i p)` at `p`. -/
noncomputable def mnlSegmentDemandFDeriv (a b : N → ℝ) (p : N → ℝ) :
    (N → ℝ) →L[ℝ] (N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ k : N,
      ((mnlSegmentDemand a b i p * mnlSegmentDemand a b k p -
          if i = k then mnlSegmentDemand a b i p else 0) * b k) •
        ContinuousLinearMap.proj (R := ℝ) k

/-- Fréchet differentiability of the MNL demand vector `fun q i ↦ mnlSegmentDemand a b i q` at
every price vector `p : N → ℝ`. -/
theorem hasFDerivAt_mnlSegmentDemand (a b : N → ℝ) (p : N → ℝ) :
    HasFDerivAt (fun q : N → ℝ ↦ fun i : N ↦ mnlSegmentDemand a b i q)
      (mnlSegmentDemandFDeriv a b p) p := by
  have hexp : ∀ k : N, HasFDerivAt (fun q : N → ℝ ↦ Real.exp (a k - b k * q k))
      (-(Real.exp (a k - b k * p k) * b k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ ℝ) k) p := fun k ↦ by
    have hlin : HasFDerivAt (fun q : N → ℝ ↦ a k - b k * q k) _ p :=
      (hasFDerivAt_const (a k) p).sub
        ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : N ↦ ℝ) k p).const_mul (b k))
    refine hlin.exp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, sub_apply, zero_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [mnlSegmentDemandFDeriv, hasFDerivAt_pi]
  intro i
  set D : (N → ℝ) → ℝ := fun q ↦ 1 + ∑ k : N, Real.exp (a k - b k * q k)
  have hD_ne : D p ≠ 0 := (mnlDenom_pos a b p).ne'
  have hsum : HasFDerivAt (fun q : N → ℝ ↦ ∑ k : N, Real.exp (a k - b k * q k))
      (∑ k : N, -(Real.exp (a k - b k * p k) * b k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ ℝ) k) p := by
    have hfn : (fun q : N → ℝ ↦ ∑ k : N, Real.exp (a k - b k * q k)) =
        ∑ k ∈ (Finset.univ : Finset N), fun q : N → ℝ ↦ Real.exp (a k - b k * q k) := by
      ext q; simp
    exact hfn ▸ HasFDerivAt.sum fun k _ ↦ hexp k
  have hinv := (hasFDerivAt_inv hD_ne).comp p ((hasFDerivAt_const (1 : ℝ) p).add hsum)
  have hprod := (hexp i).mul hinv
  have hfun : mnlSegmentDemand a b i =
      (fun q : N → ℝ ↦ Real.exp (a i - b i * q i)) * (fun q : N → ℝ ↦ (D q)⁻¹) := by
    ext q; simp [mnlSegmentDemand_def, D, div_eq_mul_inv]
  rw [hfun]
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_add, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mnlSegmentDemand_def]
  change Real.exp (a i - b i * p i) *
      ((∑ k : N, -(Real.exp (a k - b k * p k) * b k) * v k) * -(D p ^ 2)⁻¹) +
      (D p)⁻¹ * (-(Real.exp (a i - b i * p i) * b i) * v i) =
    ∑ k : N,
      ((Real.exp (a i - b i * p i) / D p * (Real.exp (a k - b k * p k) / D p) -
          if i = k then Real.exp (a i - b i * p i) / D p else 0) * b k) * v k
  have hsplit :
      (∑ k : N, ((Real.exp (a i - b i * p i) / D p * (Real.exp (a k - b k * p k) / D p) -
          if i = k then Real.exp (a i - b i * p i) / D p else 0) * b k) * v k) =
      (Real.exp (a i - b i * p i) / (D p ^ 2)) *
        (∑ k : N, Real.exp (a k - b k * p k) * b k * v k) -
      ∑ k : N, if i = k then (Real.exp (a i - b i * p i) / D p * b k) * v k else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · field_simp [hD_ne]
    · field_simp [hD_ne]; ring
  have hneg_sum : (∑ k : N, -(Real.exp (a k - b k * p k) * b k) * v k) =
      -∑ k : N, Real.exp (a k - b k * p k) * b k * v k := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, Finset.sum_ite_eq Finset.univ i, hneg_sum]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hD_ne]
  ring

/-- Exact entrywise Jacobian formula for `mnlSegmentDemand`:
`∂d_i(p) / ∂p_k = (d_i(p) * d_k(p) - δ_{ik} d_i(p)) * b_k`. -/
theorem jacobianMatrix_mnlSegmentDemand (a b : N → ℝ) (p : N → ℝ) (i k : N) :
    Complementarity.jacobianMatrix (fun q r ↦ mnlSegmentDemand a b r q) p i k =
      (mnlSegmentDemand a b i p * mnlSegmentDemand a b k p -
        if i = k then mnlSegmentDemand a b i p else 0) * b k := by
  rw [Complementarity.jacobianMatrix_of_hasFDerivAt (hasFDerivAt_mnlSegmentDemand a b p)]
  simp only [Matrix.of_apply, mnlSegmentDemandFDeriv, ContinuousLinearMap.pi_apply,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Matrix form of the transposed Jacobian matching the paper's column-gradient formula
`∇d(p) = diag(b) [d(p) d(p)' - diag(d(p))]`. -/
theorem transpose_jacobianMatrix_mnlSegmentDemand (a b : N → ℝ) (p : N → ℝ) :
    (Complementarity.jacobianMatrix (fun q r ↦ mnlSegmentDemand a b r q) p)ᵀ =
      Matrix.diagonal b *
        (Matrix.vecMulVec (fun r ↦ mnlSegmentDemand a b r p)
          (fun r ↦ mnlSegmentDemand a b r p) -
          Matrix.diagonal (fun r ↦ mnlSegmentDemand a b r p)) := by
  ext k i
  rw [Matrix.transpose_apply, jacobianMatrix_mnlSegmentDemand, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]; ring
  · simp only [hki, Ne.symm hki, ↓reduceIte, sub_zero]; ring

/-- Weighted column sum of the MNL Jacobian:
`∑_i f_i ∂d_i(p)/∂p_k = b_k d_k(p) ((∑_i f_i d_i(p)) - f_k)`. -/
theorem sum_mul_jacobianMatrix_mnlSegmentDemand (a b f : N → ℝ) (p : N → ℝ) (k : N) :
    ∑ i : N, f i * Complementarity.jacobianMatrix (fun q r ↦ mnlSegmentDemand a b r q) p i k =
      b k * mnlSegmentDemand a b k p *
        ((∑ i : N, f i * mnlSegmentDemand a b i p) - f k) := by
  simp_rw [jacobianMatrix_mnlSegmentDemand]
  have hsplit :
      (∑ i : N, f i * ((mnlSegmentDemand a b i p * mnlSegmentDemand a b k p -
          if i = k then mnlSegmentDemand a b i p else 0) * b k)) =
      (∑ i : N, (f i * mnlSegmentDemand a b i p) * (b k * mnlSegmentDemand a b k p)) -
        ∑ i : N, if i = k then f i * mnlSegmentDemand a b i p * b k else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Global weak-substitutes property `P1` (`IsWeakSubstitutes`) for `mnlSegmentDemand` whenever all
price sensitivities are nonnegative (`0 ≤ b k`). -/
theorem mnlSegmentDemand_isWeakSubstitutes {a b : N → ℝ} (hb : ∀ k, 0 ≤ b k) :
    IsWeakSubstitutes (mnlSegmentDemand a b) := by
  rw [isWeakSubstitutes_iff]
  intro i k hki p t hpt
  set p' := Function.update p k t
  have hnum_eq : Real.exp (a i - b i * p' i) = Real.exp (a i - b i * p i) := by
    simp only [p', Function.update_of_ne hki.symm]
  have hden_le : 1 + ∑ r : N, Real.exp (a r - b r * p' r) ≤
      1 + ∑ r : N, Real.exp (a r - b r * p r) := by
    refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ ?_) 1
    by_cases hrk : r = k
    · subst hrk; simp only [p', Function.update_self]
      exact Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hpt (hb r)) _)
    · simp only [p', Function.update_of_ne hrk, le_rfl]
  rw [mnlSegmentDemand_def, mnlSegmentDemand_def, hnum_eq]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mnlDenom_pos a b p') hden_le

private lemma mnlWeightedDemand_update_diff (a b f : N → ℝ) (p : N → ℝ) (k : N) (t : ℝ) :
    let p' := Function.update p k t
    (1 + ∑ r : N, Real.exp (a r - b r * p' r)) *
      ((∑ l : N, f l * mnlSegmentDemand a b l p') -
        ∑ l : N, f l * mnlSegmentDemand a b l p) =
      (Real.exp (a k - b k * p k) - Real.exp (a k - b k * t)) *
        ((∑ l : N, f l * mnlSegmentDemand a b l p) - f k) := by
  intro p'
  set u : N → ℝ := fun r ↦ Real.exp (a r - b r * p r)
  set u' : N → ℝ := fun r ↦ Real.exp (a r - b r * p' r)
  set D := 1 + ∑ r : N, u r
  set D' := 1 + ∑ r : N, u' r
  set W := ∑ l : N, f l * mnlSegmentDemand a b l p
  set W' := ∑ l : N, f l * mnlSegmentDemand a b l p'
  have hDW : D * W = ∑ l : N, f l * u l := by
    change D * (∑ l : N, f l * (u l / D)) = ∑ l : N, f l * u l
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact mul_div_cancel_left₀ _ (mnlDenom_pos a b p).ne'
  have hD'W' : D' * W' = ∑ l : N, f l * u' l := by
    change D' * (∑ l : N, f l * (u' l / D')) = ∑ l : N, f l * u' l
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact mul_div_cancel_left₀ _ (mnlDenom_pos a b p').ne'
  have hD_diff : D' - D = u' k - u k := by
    simp only [D', D, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single k (fun r _ hrk ↦ by simp [u', u, p', Function.update_of_ne hrk])
      fun hk ↦ absurd (Finset.mem_univ k) hk
  have hnum_diff : (∑ l : N, f l * u' l) - ∑ l : N, f l * u l = f k * (u' k - u k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · ring
    · intro r _ hrk; simp [u', u, p', Function.update_of_ne hrk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hu'_k : u' k = Real.exp (a k - b k * t) := by simp [u', p']
  calc D' * (W' - W)
      = ((∑ l : N, f l * u' l) - ∑ l : N, f l * u l) - (D' - D) * W := by
          rw [← hD'W', ← hDW]; ring
    _ = (u k - Real.exp (a k - b k * t)) * (W - f k) := by
          rw [hnum_diff, hD_diff, hu'_k]; ring

private lemma mnlSegmentDemand_isAggregateMonotoneAlongOn_iff_of_closed [Nonempty N]
    {S : Set (N → ℝ)} (hS : ∀ p ∈ S, ∀ k : N, Function.update p k (p k + 1) ∈ S)
    {a b f : N → ℝ} (hb : ∀ k, 0 < b k) :
    IsAggregateMonotoneAlongOn S (mnlSegmentDemand a b) f ↔
      ∀ p ∈ S,
        ∑ i : N, f i * mnlSegmentDemand a b i p ≤ Finset.univ.inf' Finset.univ_nonempty f := by
  constructor
  · intro hP2 p hp
    refine (Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun k _ ↦ ?_
    have hle := hP2 k p hp (p k + 1) (by linarith) (hS p hp k)
    have hident := mnlWeightedDemand_update_diff a b f p k (p k + 1)
    have hD'_pos := mnlDenom_pos a b (Function.update p k (p k + 1))
    have hexp_lt : Real.exp (a k - b k * (p k + 1)) < Real.exp (a k - b k * p k) :=
      Real.exp_lt_exp.mpr (by linarith [hb k])
    have hprod_nonpos :
        (Real.exp (a k - b k * p k) - Real.exp (a k - b k * (p k + 1))) *
          ((∑ l : N, f l * mnlSegmentDemand a b l p) - f k) ≤ 0 := by
      rw [← hident]
      exact mul_nonpos_of_nonneg_of_nonpos hD'_pos.le (sub_nonpos.mpr hle)
    linarith [nonpos_of_mul_nonpos_right hprod_nonpos (sub_pos.mpr hexp_lt)]
  · intro hbound k p hp t hpt _
    have hident := mnlWeightedDemand_update_diff a b f p k t
    have hD'_pos := mnlDenom_pos a b (Function.update p k t)
    have hexp_le : Real.exp (a k - b k * t) ≤ Real.exp (a k - b k * p k) :=
      Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hpt (hb k).le) _)
    have hfk := (hbound p hp).trans (Finset.inf'_le f (Finset.mem_univ k))
    have hprod_nonpos :
        (1 + ∑ r : N, Real.exp (a r - b r * Function.update p k t r)) *
          ((∑ l : N, f l * mnlSegmentDemand a b l (Function.update p k t)) -
            ∑ l : N, f l * mnlSegmentDemand a b l p) ≤ 0 := by
      rw [hident]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp_le) (sub_nonpos.mpr hfk)
    linarith [nonpos_of_mul_nonpos_right hprod_nonpos hD'_pos]

/-- Exact characterization of global `P2` (`IsAggregateMonotoneAlong`) for MNL demand when
`0 < b k`: `f`-weighted demand is antitone in prices on `N → ℝ` if and only if
`∑ i, f i * d_i(p) ≤ min_i f_i` for all `p : N → ℝ`. -/
theorem mnlSegmentDemand_isAggregateMonotoneAlong_iff [Nonempty N] {a b f : N → ℝ}
    (hb : ∀ k, 0 < b k) :
    IsAggregateMonotoneAlong (mnlSegmentDemand a b) f ↔
      ∀ p : N → ℝ,
        ∑ i : N, f i * mnlSegmentDemand a b i p ≤ Finset.univ.inf' Finset.univ_nonempty f := by
  exact (mnlSegmentDemand_isAggregateMonotoneAlongOn_iff_of_closed (S := Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _) hb).trans
    ⟨fun H p ↦ H p (Set.mem_univ p), fun H p _ ↦ H p⟩

/-- Exact characterization of `P2` on the nonnegative price orthant `nonnegPriceSet N` when
`0 < b k`: `IsAggregateMonotoneAlongOn (nonnegPriceSet N) (mnlSegmentDemand a b) f` holds iff
`∑ i, f i * d_i(p) ≤ min_i f_i` for all `p ∈ nonnegPriceSet N`. -/
theorem mnlSegmentDemand_isAggregateMonotoneAlongOn_nonneg_iff [Nonempty N] {a b f : N → ℝ}
    (hb : ∀ k, 0 < b k) :
    IsAggregateMonotoneAlongOn (nonnegPriceSet N) (mnlSegmentDemand a b) f ↔
      ∀ p ∈ nonnegPriceSet N,
        ∑ i : N, f i * mnlSegmentDemand a b i p ≤ Finset.univ.inf' Finset.univ_nonempty f :=
  mnlSegmentDemand_isAggregateMonotoneAlongOn_iff_of_closed (fun p hp k r ↦ by
    by_cases hrk : r = k
    · subst hrk; simp only [Function.update_self]; linarith [hp r]
    · simp only [Function.update_of_ne hrk]; exact hp r) hb

omit [DecidableEq N] in
/-- Normalized exponential reduction: for `min_i f_i = 1` (or directly for any `f`),
`∑ i, f i * mnlSegmentDemand a b i p ≤ 1` holds iff `∑ i, (f i - 1) * exp(a i - b i * p i) ≤ 1`. -/
theorem mnl_weightedDemand_le_one_iff (a b f : N → ℝ) (p : N → ℝ) :
    ∑ i : N, f i * mnlSegmentDemand a b i p ≤ 1 ↔
      ∑ i : N, (f i - 1) * Real.exp (a i - b i * p i) ≤ 1 := by
  have hD_pos : 0 < 1 + ∑ k : N, Real.exp (a k - b k * p k) := mnlDenom_pos a b p
  simp only [mnlSegmentDemand_def, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_one hD_pos]
  have hsub : (∑ i : N, (f i - 1) * Real.exp (a i - b i * p i)) =
      (∑ i : N, f i * Real.exp (a i - b i * p i)) - ∑ i : N, Real.exp (a i - b i * p i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub]
  constructor <;> intro h <;> linarith

/-- Uniform pricing `f = e` (`fun _ ↦ 1`) satisfies `P2` (`IsAggregateMonotoneAlong`) for every
MNL model with nonnegative price sensitivities (`0 ≤ b k`). -/
theorem mnlSegmentDemand_isAggregateMonotoneAlong_one {a b : N → ℝ} (hb : ∀ k, 0 ≤ b k) :
    IsAggregateMonotoneAlong (mnlSegmentDemand a b) (fun _ ↦ 1) := by
  rw [isAggregateMonotoneAlong_iff]
  intro k p t hpt
  simp only [one_mul, sum_mnlSegmentDemand_eq_one_sub_noPurchase, sub_le_sub_iff_left,
    mnlNoPurchaseProb_def]
  refine div_le_div_of_nonneg_left zero_le_one (mnlDenom_pos a b (Function.update p k t)) ?_
  refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ ?_) 1
  by_cases hrk : r = k
  · subst hrk
    simp only [Function.update_self]
    exact Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hpt (hb r)) _)
  · simp only [Function.update_of_ne hrk, le_rfl]

end JacobianAndSubstitutes

/-! ### 3. Optimal Personalized Markup Formula `p̄_i = 1 / b_i + m` -/

section OptimalMarkup

variable {N M : Type*} [Fintype N]

/-- MNL adjusted-markup right-hand side `∑ i, exp(a_i - 1 - b_i * m) / b_i`. -/
noncomputable def mnlMarkupProfit (a b : N → ℝ) (m : ℝ) : ℝ :=
  ∑ i : N, Real.exp (a i - 1 - b i * m) / b i

/-- Definitional formula for `mnlMarkupProfit`. -/
theorem mnlMarkupProfit_def (a b : N → ℝ) (m : ℝ) :
    mnlMarkupProfit a b m = ∑ i : N, Real.exp (a i - 1 - b i * m) / b i :=
  rfl

/-- Fixed-point equation `m = ∑ i, exp(a_i - 1 - b_i * m) / b_i` characterizing the optimal
personalized MNL markup (and optimal segment profit) `m`. -/
def IsMNLMarkupEq (a b : N → ℝ) (m : ℝ) : Prop :=
  m = mnlMarkupProfit a b m

/-- Definitional characterization of `IsMNLMarkupEq`. -/
theorem isMNLMarkupEq_def (a b : N → ℝ) (m : ℝ) :
    IsMNLMarkupEq a b m ↔ m = mnlMarkupProfit a b m :=
  Iff.rfl

/-- Unfolding lemma for `IsMNLMarkupEq`. -/
@[simp, grind =]
theorem isMNLMarkupEq_iff {a b : N → ℝ} {m : ℝ} :
    IsMNLMarkupEq a b m ↔ m = mnlMarkupProfit a b m :=
  Iff.rfl

/-- Nonnegativity of any solution `m` to `IsMNLMarkupEq a b m` when `0 < b i`. -/
theorem mnlMarkup_nonneg {a b : N → ℝ} {m : ℝ} (hb : ∀ i, 0 < b i)
    (hm : IsMNLMarkupEq a b m) : 0 ≤ m := by
  rw [hm, mnlMarkupProfit_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.exp_pos _).le (hb i).le

/-- Strict positivity `0 < m` of the optimal MNL markup when `[Nonempty N]` and `0 < b i`. -/
theorem mnlMarkup_pos [Nonempty N] {a b : N → ℝ} {m : ℝ} (hb : ∀ i, 0 < b i)
    (hm : IsMNLMarkupEq a b m) : 0 < m := by
  rw [hm, mnlMarkupProfit_def]
  exact Finset.sum_pos (fun i _ ↦ div_pos (Real.exp_pos _) (hb i)) Finset.univ_nonempty

/-- Existence and uniqueness of the optimal MNL markup `m` solving `IsMNLMarkupEq a b m` whenever
`[Nonempty N]` and `0 < b i` for all `i : N`. -/
theorem existsUnique_isMNLMarkupEq [Nonempty N] {a b : N → ℝ} (hb : ∀ i, 0 < b i) :
    ∃! m : ℝ, IsMNLMarkupEq a b m := by
  let g : ℝ → ℝ := fun x ↦ x - mnlMarkupProfit a b x
  have hg_cont : Continuous g := by
    change Continuous fun x : ℝ ↦ x - ∑ i : N, Real.exp (a i - 1 - b i * x) / b i
    fun_prop
  have hg_strict : StrictMono g := by
    intro x y hxy
    have hanti : mnlMarkupProfit a b y ≤ mnlMarkupProfit a b x := by
      refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ (hb i).le
      refine Real.exp_le_exp.mpr ?_
      have hmul : b i * x < b i * y := mul_lt_mul_of_pos_left hxy (hb i)
      linarith
    dsimp [g]
    linarith
  let M₀ : ℝ := mnlMarkupProfit a b 0
  have hM₀_pos : 0 < M₀ :=
    Finset.sum_pos (fun i _ ↦ div_pos (Real.exp_pos _) (hb i)) Finset.univ_nonempty
  have hg0 : g 0 ≤ 0 := by
    dsimp [g, M₀]
    linarith
  have hgM₀ : 0 ≤ g M₀ := by
    have hle : mnlMarkupProfit a b M₀ ≤ M₀ := by
      refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ (hb i).le
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 < b i * M₀ := mul_pos (hb i) hM₀_pos
      linarith
    dsimp [g]
    linarith
  obtain ⟨m, _, hm_eq⟩ := intermediate_value_Icc hM₀_pos.le hg_cont.continuousOn ⟨hg0, hgM₀⟩
  refine ⟨m, sub_eq_zero.mp hm_eq, fun m' hm' ↦ hg_strict.injective ?_⟩
  have hm'_eq : g m' = 0 := sub_eq_zero.mpr hm'
  exact hm'_eq.trans hm_eq.symm

/-- Global numerator optimality inequality: for every price vector `p : N → ℝ`,
`∑ i, p i * exp(a_i - b_i p_i) ≤ m * (1 + ∑ i, exp(a_i - b_i p_i))` whenever `0 < b i` and
`IsMNLMarkupEq a b m`. -/
theorem mnlSegmentProfit_num_le_markup {a b : N → ℝ} {m : ℝ} (hb : ∀ i, 0 < b i)
    (hm : IsMNLMarkupEq a b m) (p : N → ℝ) :
    ∑ i : N, p i * Real.exp (a i - b i * p i) ≤
      m * (1 + ∑ i : N, Real.exp (a i - b i * p i)) := by
  have hterm : ∀ i : N,
      (p i - m) * Real.exp (a i - b i * p i) ≤ Real.exp (a i - 1 - b i * m) / b i := by
    intro i
    have hbi_pos : 0 < b i := hb i
    have hbi_ne : b i ≠ 0 := hbi_pos.ne'
    let pBar_i : ℝ := 1 / b i + m
    have hlin : p i - m = (1 / b i) * (b i * (p i - pBar_i) + 1) := by
      dsimp [pBar_i]
      field_simp [hbi_ne]
      ring
    have hexp_bound : p i - m ≤ (1 / b i) * Real.exp (b i * (p i - pBar_i)) := by
      rw [hlin]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (one_div_pos.mpr hbi_pos).le
    have hmul := mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos (a i - b i * p i)).le
    have hexp_arg : b i * (p i - pBar_i) + (a i - b i * p i) = a i - 1 - b i * m := by
      dsimp [pBar_i]
      field_simp [hbi_ne]
      ring
    calc (p i - m) * Real.exp (a i - b i * p i)
        ≤ (1 / b i) * Real.exp (b i * (p i - pBar_i)) * Real.exp (a i - b i * p i) := hmul
      _ = (1 / b i) * (Real.exp (b i * (p i - pBar_i)) * Real.exp (a i - b i * p i)) :=
          mul_assoc _ _ _
      _ = (1 / b i) * Real.exp (a i - 1 - b i * m) := by
          rw [← Real.exp_add, hexp_arg]
      _ = Real.exp (a i - 1 - b i * m) / b i := one_div_mul_eq_div _ _
  have hsum : ∑ i : N, (p i - m) * Real.exp (a i - b i * p i) ≤ m := by
    calc ∑ i : N, (p i - m) * Real.exp (a i - b i * p i)
        ≤ ∑ i : N, Real.exp (a i - 1 - b i * m) / b i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = m := hm.symm
  have hsplit : (∑ i : N, (p i - m) * Real.exp (a i - b i * p i)) =
      (∑ i : N, p i * Real.exp (a i - b i * p i)) -
        m * ∑ i : N, Real.exp (a i - b i * p i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Global MNL segment-profit bound: for every price vector `p : N → ℝ`,
`∑ i, p i * mnlSegmentDemand a b i p ≤ m` whenever `0 < b i` and `IsMNLMarkupEq a b m`. -/
theorem mnlSegmentProfit_le_markup {a b : N → ℝ} {m : ℝ} (hb : ∀ i, 0 < b i)
    (hm : IsMNLMarkupEq a b m) (p : N → ℝ) :
    ∑ i : N, p i * mnlSegmentDemand a b i p ≤ m := by
  simp only [mnlSegmentDemand_def, ← mul_div_assoc, ← Finset.sum_div]
  exact (div_le_iff₀ (mnlDenom_pos a b p)).mpr (mnlSegmentProfit_num_le_markup hb hm p)

/-- Exact attainment of the optimal MNL segment profit `m` at `p̄_i = 1 / b_i + m`. -/
theorem mnlSegmentProfit_at_markup_eq {a b : N → ℝ} {m : ℝ} (hb : ∀ i, 0 < b i)
    (hm : IsMNLMarkupEq a b m) :
    (∑ i : N, (1 / b i + m) * mnlSegmentDemand a b i (fun k ↦ 1 / b k + m)) = m := by
  have harg : ∀ k : N, a k - b k * (1 / b k + m) = a k - 1 - b k * m := fun k ↦ by
    have hbk_ne : b k ≠ 0 := (hb k).ne'
    field_simp [hbk_ne]
    ring
  set D := 1 + ∑ k : N, Real.exp (a k - b k * (1 / b k + m))
  have hD_pos : 0 < D := mnlDenom_pos a b _
  simp only [mnlSegmentDemand_def, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hD_pos.ne']
  have hnum :
      (∑ i : N, (1 / b i + m) * Real.exp (a i - b i * (1 / b i + m))) =
        (∑ i : N, Real.exp (a i - 1 - b i * m) / b i) +
          m * ∑ i : N, Real.exp (a i - b i * (1 / b i + m)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_mul, harg i, one_div_mul_eq_div]
  rw [hnum, ← mnlMarkupProfit_def, ← hm]
  dsimp [D]
  ring

/-- Global and nonnegative-orthant optimality of `p̄_i = 1 / b_i + m` for MNL segment profit. -/
theorem isMaxOn_mnlSegmentProfit {a b : M → N → ℝ} {m : M → ℝ} {j : M}
    (hb : ∀ i, 0 < b j i) (hm : IsMNLMarkupEq (a j) (b j) (m j)) :
    IsMaxOn (segmentProfit (lcMnlDemand a b) j) (nonnegPriceSet N)
      (fun i ↦ 1 / b j i + m j) := by
  intro p _
  change segmentProfit (lcMnlDemand a b) j p ≤
    segmentProfit (lcMnlDemand a b) j (fun i ↦ 1 / b j i + m j)
  rw [segmentProfit_def, segmentProfit_def]
  simp only [lcMnlDemand_def]
  rw [mnlSegmentProfit_at_markup_eq hb hm]
  exact mnlSegmentProfit_le_markup hb hm p

/-- Exact evaluation `optPersonalizedSegmentProfit = m j` for LC-MNL segment `j`. -/
theorem optPersonalizedSegmentProfit_mnl_eq {a b : M → N → ℝ} {m : M → ℝ} {j : M}
    (hb : ∀ i, 0 < b j i) (hm : IsMNLMarkupEq (a j) (b j) (m j)) :
    optPersonalizedSegmentProfit (fun j' i p ↦ mnlSegmentDemand (a j') (b j') i p) j = m j := by
  have hpBar_nonneg : (fun i : N ↦ 1 / b j i + m j) ∈ nonnegPriceSet N := fun i ↦
    add_nonneg (one_div_pos.mpr (hb i)).le (mnlMarkup_nonneg hb hm)
  change optPersonalizedSegmentProfit (lcMnlDemand a b) j = m j
  rw [optPersonalizedSegmentProfit_eq_of_isMaxOn hpBar_nonneg (isMaxOn_mnlSegmentProfit hb hm),
    segmentProfit_def]
  exact mnlSegmentProfit_at_markup_eq hb hm

end OptimalMarkup

/-! ### 4. Corollary 3: Single-Factor Guarantees for LC-MNL -/

section CorollaryThree

section ScaleInvarianceHelpers

variable {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]

private lemma minPriceRatio_smul_pos (pBar : M → N → ℝ) (f : N → ℝ) {c : ℝ} (hc : 0 < c) :
    minPriceRatio pBar (fun i ↦ c * f i) = minPriceRatio pBar f / c := by
  refine le_antisymm ?_ ?_
  · refine (le_div_iff₀ hc).mpr ?_
    refine (Finset.le_inf'_iff _ _).mpr fun ji _ ↦ ?_
    calc minPriceRatio pBar (fun i ↦ c * f i) * c
        ≤ (pBar ji.1 ji.2 / (c * f ji.2)) * c :=
          mul_le_mul_of_nonneg_right
            (minPriceRatio_le pBar (fun i ↦ c * f i) ji.1 ji.2) hc.le
      _ = pBar ji.1 ji.2 / f ji.2 := by
          have hc_ne : c ≠ 0 := hc.ne'
          rw [mul_comm c (f ji.2), ← div_div, div_mul_cancel₀ _ hc_ne]
  · refine (Finset.le_inf'_iff _ _).mpr fun ji _ ↦ ?_
    calc minPriceRatio pBar f / c
        ≤ (pBar ji.1 ji.2 / f ji.2) / c :=
          div_le_div_of_nonneg_right (minPriceRatio_le pBar f ji.1 ji.2) hc.le
      _ = pBar ji.1 ji.2 / (c * f ji.2) := by rw [div_div, mul_comm c (f ji.2)]

private lemma maxPriceRatio_smul_pos (pBar : M → N → ℝ) (f : N → ℝ) {c : ℝ} (hc : 0 < c) :
    maxPriceRatio pBar (fun i ↦ c * f i) = maxPriceRatio pBar f / c := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ji _ ↦ ?_
    calc pBar ji.1 ji.2 / (c * f ji.2)
        = (pBar ji.1 ji.2 / f ji.2) / c := by rw [div_div, mul_comm c (f ji.2)]
      _ ≤ maxPriceRatio pBar f / c :=
          div_le_div_of_nonneg_right (le_maxPriceRatio pBar f ji.1 ji.2) hc.le
  · refine (div_le_iff₀ hc).mpr ?_
    refine Finset.sup'_le _ _ fun ji _ ↦ ?_
    calc pBar ji.1 ji.2 / f ji.2
        = (pBar ji.1 ji.2 / (c * f ji.2)) * c := by
            have hc_ne : c ≠ 0 := hc.ne'
            rw [mul_comm c (f ji.2), ← div_div, div_mul_cancel₀ _ hc_ne]
      _ ≤ maxPriceRatio pBar (fun i ↦ c * f i) * c :=
          mul_le_mul_of_nonneg_right
            (le_maxPriceRatio pBar (fun i ↦ c * f i) ji.1 ji.2) hc.le

/-- Positive scalar invariance of `priceRatioSpread`. -/
theorem priceRatioSpread_smul_pos (pBar : M → N → ℝ) (f : N → ℝ) {c : ℝ} (hc : 0 < c) :
    priceRatioSpread pBar (fun i ↦ c * f i) = priceRatioSpread pBar f := by
  rw [priceRatioSpread_def, priceRatioSpread_def, minPriceRatio_smul_pos pBar f hc,
    maxPriceRatio_smul_pos pBar f hc, div_div_div_cancel_right₀ hc.ne']

/-- Positive scalar invariance of `singleFactorBoundFactor`. -/
theorem singleFactorBoundFactor_smul_pos (pBar : M → N → ℝ) (f : N → ℝ) {c : ℝ} (hc : 0 < c) :
    singleFactorBoundFactor pBar (fun i ↦ c * f i) = singleFactorBoundFactor pBar f := by
  rw [singleFactorBoundFactor_def, singleFactorBoundFactor_def,
    priceRatioSpread_smul_pos pBar f hc]

end ScaleInvarianceHelpers

section MNLBounds

variable {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]

omit [Nonempty N] [Nonempty M] in
private lemma bddAbove_lcMnl_aggregateProfit_nonneg {a b : M → N → ℝ} {θ m : M → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hb : ∀ j i, 0 < b j i)
    (hm : ∀ j, IsMNLMarkupEq (a j) (b j) (m j)) :
    BddAbove (aggregateProfit (lcMnlDemand a b) θ '' nonnegPriceSet N) := by
  refine ⟨∑ j : M, θ j * m j, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  rw [aggregateProfit_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (mnlSegmentProfit_le_markup (hb j) (hm j) p) (hθ j)

omit [Nonempty N] [Nonempty M] in
private lemma bddAbove_lcMnl_singleFactor {a b : M → N → ℝ} {θ m : M → ℝ} (f : N → ℝ)
    (hθ : ∀ j, 0 ≤ θ j) (hb : ∀ j i, 0 < b j i)
    (hm : ∀ j, IsMNLMarkupEq (a j) (b j) (m j)) :
    BddAbove ((fun q : ℝ ↦ aggregateProfit (lcMnlDemand a b) θ (fun i ↦ q * f i)) '' Ioi 0) := by
  refine ⟨∑ j : M, θ j * m j, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  dsimp only
  rw [aggregateProfit_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (mnlSegmentProfit_le_markup (hb j) (hm j) _) (hθ j)

private lemma mnl_filteredSegmentDemand_le_of_at_pBar {a b pBar f : N → ℝ}
    (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 ≤ b i)
    (hf_cond : ∑ i : N, f i * mnlSegmentDemand a b i pBar ≤
      Finset.univ.inf' Finset.univ_nonempty f)
    (q : ℝ) :
    (∑ i : N, f i * mnlSegmentDemand a b i pBar *
      (if q ≤ pBar i / f i then (1 : ℝ) else 0)) ≤
      ∑ i : N, f i * mnlSegmentDemand a b i (fun k ↦ q * f k) := by
  set fmin := Finset.univ.inf' Finset.univ_nonempty f
  set w : N → ℝ := fun i ↦ max (pBar i) (q * f i)
  set u : N → ℝ := fun i ↦ Real.exp (a i - b i * pBar i)
  set v : N → ℝ := fun i ↦ Real.exp (a i - b i * (q * f i))
  set z : N → ℝ := fun i ↦ Real.exp (a i - b i * w i)
  set δ : N → ℝ := fun i ↦ if q ≤ pBar i / f i then 1 else 0
  have hfmin_le : ∀ i, fmin ≤ f i := fun i ↦ Finset.inf'_le f (Finset.mem_univ i)
  have hzu : ∀ i, z i ≤ u i := fun i ↦
    Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (hb i)) _)
  have hzv : ∀ i, z i ≤ v i := fun i ↦
    Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (hb i)) _)
  have hz_cond : ∑ i : N, f i * z i ≤ fmin * (1 + ∑ i : N, z i) := by
    have hdiv : (∑ i : N, f i * u i) / (1 + ∑ k : N, u k) ≤ fmin := by
      simpa only [mnlSegmentDemand_def, ← mul_div_assoc, ← Finset.sum_div] using hf_cond
    have hmul := (div_le_iff₀ (mnlDenom_pos a b pBar)).mp hdiv
    have hmono : ∑ i : N, (f i - fmin) * z i ≤ ∑ i : N, (f i - fmin) * u i :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hzu i) (sub_nonneg.mpr (hfmin_le i))
    have hsub (x : N → ℝ) : (∑ i : N, (f i - fmin) * x i) =
        (∑ i : N, f i * x i) - fmin * ∑ i : N, x i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsub u, hsub z]
  have hw_le_qf :
      ∑ i : N, f i * mnlSegmentDemand a b i w ≤
        ∑ i : N, f i * mnlSegmentDemand a b i (fun k ↦ q * f k) := by
    set Sz := ∑ i : N, f i * z i
    set Dz := 1 + ∑ i : N, z i
    have hDz_pos : 0 < Dz := mnlDenom_pos a b w
    simp only [mnlSegmentDemand_def, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_le_div_iff₀ hDz_pos (mnlDenom_pos a b (fun k ↦ q * f k))]
    have hv_eq : 1 + ∑ k : N, v k = Dz + ∑ k : N, (v k - z k) := by
      have h : ∑ k : N, v k = ∑ k : N, z k + ∑ k : N, (v k - z k) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      dsimp [Dz]; linarith
    have hfv_eq : ∑ k : N, f k * v k = Sz + ∑ k : N, f k * (v k - z k) := by
      dsimp [Sz]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hdiff : Sz * (1 + ∑ k : N, v k) - (∑ k : N, f k * v k) * Dz =
        ∑ k : N, (v k - z k) * (Sz - f k * Dz) := by
      rw [hv_eq, hfv_eq]
      calc Sz * (Dz + ∑ k : N, (v k - z k)) - (Sz + ∑ k : N, f k * (v k - z k)) * Dz
          = (∑ k : N, (v k - z k)) * Sz - (∑ k : N, f k * (v k - z k)) * Dz := by ring
        _ = ∑ k : N, (v k - z k) * (Sz - f k * Dz) := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hnonpos : ∑ k : N, (v k - z k) * (Sz - f k * Dz) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hzv k))
        (sub_nonpos.mpr (hz_cond.trans (mul_le_mul_of_nonneg_right (hfmin_le k) hDz_pos.le)))
    linarith
  have hpBar_to_w : ∑ i : N, f i * mnlSegmentDemand a b i pBar * δ i ≤
      ∑ i : N, f i * mnlSegmentDemand a b i w * δ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp [δ]; split_ifs with hqi
    · rw [mul_one, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (hf i).le
      have hzi : z i = u i := by simp only [z, w, u, max_eq_left ((le_div_iff₀ (hf i)).mp hqi)]
      change u i / (1 + ∑ k : N, u k) ≤ z i / (1 + ∑ k : N, z k)
      rw [hzi]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mnlDenom_pos a b w)
        (add_le_add_right (Finset.sum_le_sum fun k _ ↦ hzu k) 1)
    · simp
  have hcomp : ∑ i : N, f i * mnlSegmentDemand a b i (fun k ↦ q * f k) * (1 - δ i) ≤
      ∑ i : N, f i * mnlSegmentDemand a b i w * (1 - δ i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp [δ]; split_ifs with hqi
    · simp
    · rw [sub_zero, mul_one, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (hf i).le
      have hzi : z i = v i := by
        simp only [z, w, v, max_eq_right ((div_lt_iff₀ (hf i)).mp (not_le.mp hqi)).le]
      change v i / (1 + ∑ k : N, v k) ≤ z i / (1 + ∑ k : N, z k)
      rw [hzi]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mnlDenom_pos a b w)
        (add_le_add_right (Finset.sum_le_sum fun k _ ↦ hzv k) 1)
  have hpart (p₀ : N → ℝ) :
      (∑ i : N, f i * mnlSegmentDemand a b i p₀ * δ i) +
        (∑ i : N, f i * mnlSegmentDemand a b i p₀ * (1 - δ i)) =
      ∑ i : N, f i * mnlSegmentDemand a b i p₀ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdrop : ∑ i : N, f i * mnlSegmentDemand a b i (fun k ↦ q * f k) * δ i ≤
      ∑ i : N, f i * mnlSegmentDemand a b i (fun k ↦ q * f k) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn := mul_nonneg (hf i).le (mnlSegmentDemand_nonneg a b i (fun k ↦ q * f k))
    dsimp [δ]; split_ifs
    · rw [mul_one]
    · simpa only [mul_zero] using hnn
  linarith [hpart w, hpart (fun k ↦ q * f k)]

omit [Nonempty M] in
/-- Direct proof of Assumption `A1` (`filteredDemand ≤ factorDemand`) for LC-MNL from the
pointwise condition `∑ i, f i * d_{ij}(p̄^j) ≤ min_i f_i` evaluated only at `p̄^j` (without
requiring `P2` at arbitrary prices). -/
theorem mnl_filteredDemand_le_factorDemand_of_at_pBar {a b : M → N → ℝ} {θ : M → ℝ}
    {pBar : M → N → ℝ} {f : N → ℝ} (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 ≤ θ j)
    (hb : ∀ j i, 0 ≤ b j i)
    (hf_cond : ∀ j, ∑ i : N, f i * mnlSegmentDemand (a j) (b j) i (pBar j) ≤
      Finset.univ.inf' Finset.univ_nonempty f)
    (q : ℝ) :
    filteredDemand (lcMnlDemand a b) pBar θ f q ≤
      factorDemand (lcMnlDemand a b) θ f q := by
  rw [filteredDemand_def, factorDemand_def]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
  simpa only [filteredSegmentDemand_def, filterIndicator_def, lcMnlDemand_def] using
    mnl_filteredSegmentDemand_le_of_at_pBar hf (hb j) (hf_cond j) q

/-- **Corollary 3 (Part 3 — General Positive Factor Bound)**: for any positive factor `f > 0`
satisfying `∑ i, f i * d_{ij}(p̄^j) ≤ min_{i ∈ N} f_i` at the personalized optimal prices
`p̄_{ij} = 1 / b_{ij} + m_j` for every segment `j ∈ M`, LC-MNL satisfies `R̄ ≤ β R^f ≤ β R^*`. -/
theorem mnl_general_factor_bound {a b : M → N → ℝ} {θ m : M → ℝ} {pBar : M → N → ℝ}
    {f : N → ℝ} (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 ≤ θ j) (hb : ∀ j i, 0 < b j i)
    (hm : ∀ j, IsMNLMarkupEq (a j) (b j) (m j))
    (hpBar : ∀ j i, pBar j i = 1 / b j i + m j)
    (hf_cond : ∀ j, ∑ i : N, f i * mnlSegmentDemand (a j) (b j) i (pBar j) ≤
      Finset.univ.inf' Finset.univ_nonempty f) :
    optPersonalizedProfit (lcMnlDemand a b) θ ≤
        singleFactorBoundFactor pBar f * singleFactorProfit (lcMnlDemand a b) θ f ∧
      singleFactorBoundFactor pBar f * singleFactorProfit (lcMnlDemand a b) θ f ≤
        singleFactorBoundFactor pBar f * optNonPersonalizedProfit (lcMnlDemand a b) θ := by
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ by
    rw [hpBar j i]
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr (hb j i)) (mnlMarkup_nonneg (hb j) (hm j))
  have hmax : ∀ j, IsMaxOn (segmentProfit (lcMnlDemand a b) j) (nonnegPriceSet N) (pBar j) :=
    fun j ↦ funext (hpBar j) ▸ isMaxOn_mnlSegmentProfit (hb j) (hm j)
  have hA1 : ∀ q, 0 ≤ q →
      filteredDemand (lcMnlDemand a b) pBar θ f q ≤
        factorDemand (lcMnlDemand a b) θ f q := fun q _ ↦
    mnl_filteredDemand_le_factorDemand_of_at_pBar hf hθ (fun j i ↦ (hb j i).le) hf_cond q
  refine ⟨optPersonalizedProfit_le_singleFactorBoundFactor_mul hf hpBar_pos hmax hA1
      (bddAbove_lcMnl_singleFactor f hθ hb hm),
    mul_le_mul_of_nonneg_left
      (singleFactorProfit_le_optNonPersonalizedProfit (fun i ↦ (hf i).le)
        (bddAbove_lcMnl_aggregateProfit_nonneg hθ hb hm))
      (zero_le_one.trans (one_le_singleFactorBoundFactor hpBar_pos hf))⟩

/-- **Corollary 3 (Part 1 — Uniform Pricing Bound)**: for any LC-MNL model with positive price
sensitivities `b j i > 0` and nonnegative segment weights `θ j ≥ 0`, uniform pricing `f = e`
satisfies `R̄ ≤ β R^e ≤ β R^*` without any further conditions, with `p̄_{ij} = 1 / b_{ij} + m_j`. -/
theorem mnl_uniform_pricing_bound {a b : M → N → ℝ} {θ m : M → ℝ} {pBar : M → N → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hb : ∀ j i, 0 < b j i)
    (hm : ∀ j, IsMNLMarkupEq (a j) (b j) (m j))
    (hpBar : ∀ j i, pBar j i = 1 / b j i + m j) :
    optPersonalizedProfit (lcMnlDemand a b) θ ≤
        singleFactorBoundFactor pBar (fun _ ↦ 1) *
          singleFactorProfit (lcMnlDemand a b) θ (fun _ ↦ 1) ∧
      singleFactorBoundFactor pBar (fun _ ↦ 1) *
          singleFactorProfit (lcMnlDemand a b) θ (fun _ ↦ 1) ≤
        singleFactorBoundFactor pBar (fun _ ↦ 1) *
          optNonPersonalizedProfit (lcMnlDemand a b) θ := by
  refine mnl_general_factor_bound (fun _ ↦ zero_lt_one) hθ hb hm hpBar fun j ↦ ?_
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : N ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary N)))
      ((Finset.le_inf'_iff _ _).mpr fun _ _ ↦ le_rfl)
  simpa only [one_mul, hinf] using (sum_mnlSegmentDemand_lt_one (a j) (b j) (pBar j)).le

/-- **Corollary 3 (Part 2a — Economic Factor Equivalence)**: if `b j i = bSeg j` is independent
of the product `i ∈ N` for each segment `j ∈ M`, then `economicFactor` is a positive scalar
multiple of `e = fun _ ↦ 1`, yielding `R^{economic} = R^e` and `β(f^{economic}) = β(e)`. -/
theorem mnl_economicFactor_eq_smul_one {a b : M → N → ℝ} {bSeg θ m : M → ℝ}
    {pBar : M → N → ℝ} (hθ : ∀ j, 0 < θ j) (hbSeg : ∀ j, 0 < bSeg j)
    (hb_eq : ∀ j i, b j i = bSeg j)
    (hm : ∀ j, IsMNLMarkupEq (a j) (b j) (m j))
    (hpBar : ∀ j i, pBar j i = 1 / b j i + m j) :
    ∃ c : ℝ, 0 < c ∧
      economicFactor (lcMnlDemand a b) θ pBar = (fun _ : N ↦ c * 1) ∧
      singleFactorProfit (lcMnlDemand a b) θ
          (economicFactor (lcMnlDemand a b) θ pBar) =
        singleFactorProfit (lcMnlDemand a b) θ (fun _ ↦ 1) ∧
      singleFactorBoundFactor pBar (economicFactor (lcMnlDemand a b) θ pBar) =
        singleFactorBoundFactor pBar (fun _ ↦ 1) := by
  have hb : ∀ j i, 0 < b j i := fun j i ↦ hb_eq j i ▸ hbSeg j
  have hR_pos : ∀ j, 0 < optPersonalizedSegmentProfit (lcMnlDemand a b) j := fun j ↦ by
    change 0 < optPersonalizedSegmentProfit (fun j' i p ↦ mnlSegmentDemand (a j') (b j') i p) j
    exact (optPersonalizedSegmentProfit_mnl_eq (hb j) (hm j)).symm ▸ mnlMarkup_pos (hb j) (hm j)
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ by
    rw [hpBar j i]; exact add_pos (one_div_pos.mpr (hb j i)) (mnlMarkup_pos (hb j) (hm j))
  obtain ⟨i₀⟩ := ‹Nonempty N›
  set c := economicFactor (lcMnlDemand a b) θ pBar i₀
  have hc_pos : 0 < c := economicFactor_pos hθ hR_pos hpBar_pos i₀
  have hecon_eq : economicFactor (lcMnlDemand a b) θ pBar = fun _ : N ↦ c * 1 := by
    ext i; simp only [c, economicFactor_def, hpBar, hb_eq, mul_one]
  exact ⟨c, hc_pos, hecon_eq,
    hecon_eq ▸ singleFactorProfit_smul_pos θ (fun _ ↦ 1) hc_pos,
    hecon_eq ▸ singleFactorBoundFactor_smul_pos pBar (fun _ ↦ 1) hc_pos⟩

/-- **Corollary 3 (Part 2b — Robust Factor Equivalence)**: if `b j i = bSeg j` is independent of
the product `i ∈ N` for each segment `j ∈ M`, then `robustFactor` is a positive scalar multiple of
`e = fun _ ↦ 1`, yielding `R^{robust} = R^e` and `β(f^{robust}) = β(e)`. -/
theorem mnl_robustFactor_eq_smul_one {a b : M → N → ℝ} {bSeg θ m : M → ℝ}
    {pBar : M → N → ℝ} (hbSeg : ∀ j, 0 < bSeg j)
    (hb_eq : ∀ j i, b j i = bSeg j)
    (hm : ∀ j, IsMNLMarkupEq (a j) (b j) (m j))
    (hpBar : ∀ j i, pBar j i = 1 / b j i + m j) :
    ∃ c : ℝ, 0 < c ∧
      robustFactor pBar = (fun _ : N ↦ c * 1) ∧
      singleFactorProfit (lcMnlDemand a b) θ (robustFactor pBar) =
        singleFactorProfit (lcMnlDemand a b) θ (fun _ ↦ 1) ∧
      singleFactorBoundFactor pBar (robustFactor pBar) =
        singleFactorBoundFactor pBar (fun _ ↦ 1) := by
  have hb : ∀ j i, 0 < b j i := fun j i ↦ hb_eq j i ▸ hbSeg j
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ by
    rw [hpBar j i]; exact add_pos (one_div_pos.mpr (hb j i)) (mnlMarkup_pos (hb j) (hm j))
  obtain ⟨i₀⟩ := ‹Nonempty N›
  set c := robustFactor pBar i₀
  have hc_pos : 0 < c := robustFactor_pos hpBar_pos i₀
  have hpBar_fun : pBar = fun j _ ↦ pBar j i₀ :=
    funext fun j ↦ funext fun i ↦ by rw [hpBar j i, hpBar j i₀, hb_eq j i, hb_eq j i₀]
  have hrob_eq : robustFactor pBar = fun _ : N ↦ c * 1 := by
    ext i
    simp only [c, mul_one]
    conv_lhs => rw [hpBar_fun]
    conv_rhs => rw [hpBar_fun]
    exact rfl
  exact ⟨c, hc_pos, hrob_eq,
    hrob_eq ▸ singleFactorProfit_smul_pos θ (fun _ ↦ 1) hc_pos,
    hrob_eq ▸ singleFactorBoundFactor_smul_pos pBar (fun _ ↦ 1) hc_pos⟩

end MNLBounds

end CorollaryThree

end Papers.arxiv_2102_03038
