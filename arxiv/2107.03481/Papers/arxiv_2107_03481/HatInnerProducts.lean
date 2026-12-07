module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2107_03481.Defs
public import Papers.arxiv_2107_03481.PeriodicShift
public import Papers.arxiv_2107_03481.Discretization
public import Papers.arxiv_2107_03481.HatBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Shifted Inner Products of Periodic Hat Functions

Shift-matrix difference reductions (Appendix A Lemma 1), grid-shift `q h` index reductions modulo
`n`, exact 5-branch closed-form shifted inner-product formulas (Appendix A Lemma 2 and Section 4
Example 3) under the sharp `4 ≤ n` support-separation condition, and an explicit `n = 3`
counterexample demonstrating sharpness of `4 ≤ n` from Black–Schulze–Unger (`arXiv:2107.03481v2`).
All results use standard Lean axioms.

## Main declarations

- `lemma1_pathDeriv_periodicShift`, `lemma1_massMatrix_eq_dataMassMatrix_sub`,
  `lemma1_derivCouplingMatrix_eq_dataDerivMatrix_sub`: Appendix A Lemma 1 reducing `M_{i,j}` and
  `N_{i,j}` to `F_i(p_i - p_j)` and `G_i(p_i - p_j)` for the periodic shift semigroup.
- `periodicShiftOp_hatMode_grid_add`, `inner_hatMode_periodicShift_grid_add`,
  `inner_hatMode_pathDerivOp_grid_add`: grid-shift `q h + p̃` index reductions modulo `n`.
- `lemma2MassFormula`, `lemma2DerivFormula`, `example3MassFormula`: exact 5-branch closed-form
  formulas from Appendix A Lemma 2 and Section 4 Example 3.
- `lemma2_hat_shift_inner`, `lemma2_hat_shift_deriv_inner`, `example3_hat_shift_inner`,
  `spatialDataMassMatrix_hatMode_eq`, `spatialDataDerivMatrix_hatMode_eq`: closed-form inner
  product and spatial matrix theorems for `4 ≤ n` and `p ∈ [0, 1 / n)`.
- `inner_hatMode_n3_eq`, `lemma2MassFormula_n3_eq`, `erratum3_lemma2_counterexample_n3`: explicit
  `n = 3` discrepancy (`1 / 72` vs `1 / 144`) showing `4 ≤ n` is sharp.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Section 4 Example 3 (`ex:innerProducts`,
  L698–719) and Appendix A (`sec:shiftedInnerProducts`, Lemma 1 and Lemma 2, L1121–1211).

## Formalization notes

- In Section 4 Example 3 (`BlaSU21c.tex` L698–719) and Appendix A Lemma 2
  (`BlaSU21c.tex` L1141–1163), the 5-branch closed-form formulas are stated for general `n ∈ ℕ`,
  treating `k - 2, k - 1, k, k + 1` as distinct modulo `n` with disjoint non-adjacent supports on
  `(0, 1)`. This requires `4 ≤ n` (`erratum3_lemma2_counterexample_n3` exhibits `1 / 72 ≠ 1 / 144`
  at `n = 3`, `k = 1`, `ℓ = 2`, `p = 1 / 6`).
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

section ShiftMatrixReductions

/-- Path derivative of `periodicShiftOp` on `φ_i ∈ H¹_per(0, L)` equals `-T_i(p_i)(∂_x φ_i)`. -/
theorem lemma1_pathDeriv_periodicShift (L : ℝ) (hL : 0 < L) (r : ℕ) (i : Fin r)
    (φ_i : H1Per L hL) (p_i : ℝ) :
    pathDerivOp (periodicShiftOp L hL r) (h1PerEmbed L hL) i φ_i p_i =
      -periodicShiftOp L hL r i p_i (TauCeti.W1p.gradient (φ_i : PathScalarSpace L)) := by
  rw [pathDerivOp_periodicShiftOp, periodicShiftOp_apply]

/-- Difference reduction `M_{i,j}(p_i, p_j) = F_i(p_i - p_j)` for the periodic shift operator
family. -/
theorem lemma1_massMatrix_eq_dataMassMatrix_sub (L : ℝ) (hL : 0 < L) {r n : ℕ}
    (ψ : Fin n → H1Per L hL) (i j : Fin r) (p_i p_j : ℝ) :
    spatialMassMatrix (h1PerEmbed L hL) (periodicShiftOp L hL r) ψ i j p_i p_j =
      spatialDataMassMatrix (h1PerEmbed L hL) (periodicShiftOp L hL r) ψ i (p_i - p_j) := by
  ext k l
  simp only [spatialMassMatrix_apply, spatialDataMassMatrix_apply, periodicShiftOp_apply]
  conv_lhs =>
    rw [show p_i = p_j + (p_i - p_j) by ring, periodicShiftL_add, inner_periodicShiftL]

/-- Difference reduction `N_{i,j}(p_i, p_j) = G_i(p_i - p_j)` for the periodic shift operator
family. -/
theorem lemma1_derivCouplingMatrix_eq_dataDerivMatrix_sub (L : ℝ) (hL : 0 < L) {r n : ℕ}
    (ψ : Fin n → H1Per L hL) (i j : Fin r) (p_i p_j : ℝ) :
    spatialDerivCouplingMatrix (h1PerEmbed L hL) (periodicShiftOp L hL r) ψ i j p_i p_j =
      spatialDataDerivMatrix (h1PerEmbed L hL) (periodicShiftOp L hL r) ψ i (p_i - p_j) := by
  ext k l
  simp only [spatialDerivCouplingMatrix_apply, spatialDataDerivMatrix_apply,
    periodicShiftOp_apply, pathDerivOp_periodicShiftOp, inner_neg_right]
  congr 1
  conv_lhs =>
    rw [show p_i = p_j + (p_i - p_j) by ring, periodicShiftL_add, inner_periodicShiftL]

/-- Operator-level decomposition `T_i(q h + p̃) ψ_ℓ = T_i(p̃) ψ_{ℓ + q}` for periodic hat
modes. -/
theorem periodicShiftOp_hatMode_grid_add {n r : ℕ} (hn : 2 ≤ n) (i : Fin r) (ℓ : ZMod n)
    (q : ℤ) (p_tilde : ℝ) :
    periodicShiftOp 1 zero_lt_one r i ((q : ℝ) * (n : ℝ)⁻¹ + p_tilde)
        (h1PerEmbed 1 zero_lt_one (hatMode hn ℓ)) =
      periodicShiftOp 1 zero_lt_one r i p_tilde
        (h1PerEmbed 1 zero_lt_one (hatMode hn (ℓ + (q : ZMod n)))) := by
  rw [periodicShiftOp_apply, periodicShiftOp_apply, add_comm, periodicShiftL_add,
    periodicShiftL_hatMode_grid]

/-- Grid-shift `q h` index reduction for shifted hat-mode inner products
`⟪ψ_k, T_i(q h + p̃) ψ_ℓ⟫ = ⟪ψ_k, T_i(p̃) ψ_{ℓ + q}⟫`. -/
theorem inner_hatMode_periodicShift_grid_add {n r : ℕ} (hn : 2 ≤ n) (i : Fin r)
    (k ℓ : ZMod n) (q : ℤ) (p_tilde : ℝ) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode hn k),
        periodicShiftOp 1 zero_lt_one r i ((q : ℝ) * (n : ℝ)⁻¹ + p_tilde)
          (h1PerEmbed 1 zero_lt_one (hatMode hn ℓ))⟫_ℝ =
      ⟪h1PerEmbed 1 zero_lt_one (hatMode hn k),
        periodicShiftOp 1 zero_lt_one r i p_tilde
          (h1PerEmbed 1 zero_lt_one (hatMode hn (ℓ + (q : ZMod n))))⟫_ℝ := by
  rw [periodicShiftOp_hatMode_grid_add]

/-- Grid-shift `q h` index reduction for path-derivative hat-mode inner products
`⟪ψ_k, ∂_{p_i} T_i(q h + p̃) ψ_ℓ⟫ = ⟪ψ_k, ∂_{p_i} T_i(p̃) ψ_{ℓ + q}⟫`. -/
theorem inner_hatMode_pathDerivOp_grid_add {n r : ℕ} (hn : 2 ≤ n) (i : Fin r)
    (k ℓ : ZMod n) (q : ℤ) (p_tilde : ℝ) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode hn k),
        pathDerivOp (periodicShiftOp 1 zero_lt_one r) (h1PerEmbed 1 zero_lt_one) i
          (hatMode hn ℓ) ((q : ℝ) * (n : ℝ)⁻¹ + p_tilde)⟫_ℝ =
      ⟪h1PerEmbed 1 zero_lt_one (hatMode hn k),
        pathDerivOp (periodicShiftOp 1 zero_lt_one r) (h1PerEmbed 1 zero_lt_one) i
          (hatMode hn (ℓ + (q : ZMod n))) p_tilde⟫_ℝ := by
  rw [pathDerivOp_periodicShiftOp, pathDerivOp_periodicShiftOp,
    add_comm ((q : ℝ) * (n : ℝ)⁻¹) p_tilde, periodicShiftL_add,
    periodicShiftL_gradient_hatMode_grid]

end ShiftMatrixReductions

section ClosedFormFormulas

/-- Five-branch closed-form mass inner-product formula for periodic hat functions (`h = 1 / n`). -/
noncomputable def lemma2MassFormula (n : ℕ) (k ℓ : ZMod n) (p : ℝ) : ℝ :=
  let h : ℝ := (n : ℝ)⁻¹
  if ℓ = k then
    1 / h ^ 2 * (2 / 3 * (h - p) ^ 3 + p * (h - p) ^ 2 + p * h * (h - p) + 1 / 6 * p ^ 3)
  else if ℓ = k + 1 then
    1 / (6 * h ^ 2) * (h - p) ^ 3
  else if ℓ = k - 1 then
    1 / h ^ 2 * (1 / 6 * (h - p) ^ 3 - 1 / 3 * p ^ 3 + h ^ 2 * p)
  else if ℓ = k - 2 then
    1 / (6 * h ^ 2) * p ^ 3
  else 0

/-- Unfolded definition of `lemma2MassFormula`. -/
theorem lemma2MassFormula_def (n : ℕ) (k ℓ : ZMod n) (p : ℝ) :
    lemma2MassFormula n k ℓ p =
      let h : ℝ := (n : ℝ)⁻¹
      if ℓ = k then
        1 / h ^ 2 * (2 / 3 * (h - p) ^ 3 + p * (h - p) ^ 2 + p * h * (h - p) + 1 / 6 * p ^ 3)
      else if ℓ = k + 1 then
        1 / (6 * h ^ 2) * (h - p) ^ 3
      else if ℓ = k - 1 then
        1 / h ^ 2 * (1 / 6 * (h - p) ^ 3 - 1 / 3 * p ^ 3 + h ^ 2 * p)
      else if ℓ = k - 2 then
        1 / (6 * h ^ 2) * p ^ 3
      else 0 := by rfl

/-- Five-branch closed-form path-derivative inner-product formula for periodic hat functions
(`h = 1 / n`). -/
noncomputable def lemma2DerivFormula (n : ℕ) (k ℓ : ZMod n) (p : ℝ) : ℝ :=
  let h : ℝ := (n : ℝ)⁻¹
  if ℓ = k then
    -(1 / h ^ 2) * (2 * p * h - 3 / 2 * p ^ 2)
  else if ℓ = k + 1 then
    -(1 / (2 * h ^ 2)) * (h - p) ^ 2
  else if ℓ = k - 1 then
    -(1 / h ^ 2) * (2 * p ^ 2 - 2 * h * p - 1 / 2 * (h - p) ^ 2)
  else if ℓ = k - 2 then
    1 / (2 * h ^ 2) * p ^ 2
  else 0

/-- Unfolded definition of `lemma2DerivFormula`. -/
theorem lemma2DerivFormula_def (n : ℕ) (k ℓ : ZMod n) (p : ℝ) :
    lemma2DerivFormula n k ℓ p =
      let h : ℝ := (n : ℝ)⁻¹
      if ℓ = k then
        -(1 / h ^ 2) * (2 * p * h - 3 / 2 * p ^ 2)
      else if ℓ = k + 1 then
        -(1 / (2 * h ^ 2)) * (h - p) ^ 2
      else if ℓ = k - 1 then
        -(1 / h ^ 2) * (2 * p ^ 2 - 2 * h * p - 1 / 2 * (h - p) ^ 2)
      else if ℓ = k - 2 then
        1 / (2 * h ^ 2) * p ^ 2
      else 0 := by rfl

/-- Five-branch closed-form shifted inner-product formula for decomposed shifts
`p_i = q h + p̃_i` (`h = 1 / n`). -/
noncomputable def example3MassFormula (n : ℕ) (k ℓ : ZMod n) (q : ℤ) (p_tilde : ℝ) : ℝ :=
  let h : ℝ := (n : ℝ)⁻¹
  if ℓ = k - (q : ZMod n) then
    1 / h ^ 2 * (2 / 3 * (h - p_tilde) ^ 3 + p_tilde * (h - p_tilde) ^ 2 +
      p_tilde * h * (h - p_tilde) + 1 / 6 * p_tilde ^ 3)
  else if ℓ = k - (q : ZMod n) + 1 then
    1 / (6 * h ^ 2) * (h - p_tilde) ^ 3
  else if ℓ = k - (q : ZMod n) - 1 then
    1 / h ^ 2 * (1 / 6 * (h - p_tilde) ^ 3 - 1 / 3 * p_tilde ^ 3 + h ^ 2 * p_tilde)
  else if ℓ = k - (q : ZMod n) - 2 then
    1 / (6 * h ^ 2) * p_tilde ^ 3
  else 0

/-- Unfolded definition of `example3MassFormula`. -/
theorem example3MassFormula_def (n : ℕ) (k ℓ : ZMod n) (q : ℤ) (p_tilde : ℝ) :
    example3MassFormula n k ℓ q p_tilde =
      let h : ℝ := (n : ℝ)⁻¹
      if ℓ = k - (q : ZMod n) then
        1 / h ^ 2 * (2 / 3 * (h - p_tilde) ^ 3 + p_tilde * (h - p_tilde) ^ 2 +
          p_tilde * h * (h - p_tilde) + 1 / 6 * p_tilde ^ 3)
      else if ℓ = k - (q : ZMod n) + 1 then
        1 / (6 * h ^ 2) * (h - p_tilde) ^ 3
      else if ℓ = k - (q : ZMod n) - 1 then
        1 / h ^ 2 * (1 / 6 * (h - p_tilde) ^ 3 - 1 / 3 * p_tilde ^ 3 + h ^ 2 * p_tilde)
      else if ℓ = k - (q : ZMod n) - 2 then
        1 / (6 * h ^ 2) * p_tilde ^ 3
      else 0 := by rfl

/-- Algebraic equivalence between `example3MassFormula` and `lemma2MassFormula` shifted by `q`. -/
theorem example3MassFormula_eq_lemma2MassFormula (n : ℕ) (k ℓ : ZMod n) (q : ℤ) (p_tilde : ℝ) :
    example3MassFormula n k ℓ q p_tilde = lemma2MassFormula n k (ℓ + (q : ZMod n)) p_tilde := by
  have h0 : (ℓ = k - (q : ZMod n)) ↔ (ℓ + (q : ZMod n) = k) := eq_sub_iff_add_eq
  have h1 : (ℓ = k - (q : ZMod n) + 1) ↔ (ℓ + (q : ZMod n) = k + 1) :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have h2 : (ℓ = k - (q : ZMod n) - 1) ↔ (ℓ + (q : ZMod n) = k - 1) :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have h3 : (ℓ = k - (q : ZMod n) - 2) ↔ (ℓ + (q : ZMod n) = k - 2) :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  simp only [example3MassFormula_def, lemma2MassFormula_def, h0, h1, h2, h3]

end ClosedFormFormulas

section Lemma2AndExample3

private lemma inner_hatMode_periodicShiftOp_eq_integral {n r : ℕ} (hn : 2 ≤ n) (i : Fin r)
    (k ℓ : ZMod n) (p : ℝ) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode hn k),
        periodicShiftOp 1 zero_lt_one r i p (h1PerEmbed 1 zero_lt_one (hatMode hn ℓ))⟫_ℝ =
      ∫ x in (0 : ℝ)..1, hatFun n k x * hatFun n ℓ (x - p) := by
  rw [periodicShiftOp_apply, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_hatMode_ae hn k, periodicShiftL_hatMode_ae hn ℓ p] with x hxk hxℓ
  rw [RCLike.inner_apply, conj_trivial, hxk, hxℓ, mul_comm]

private lemma intervalIntegrable_hatBase_mul_hatFun {n : ℕ} (hn : 2 ≤ n) (m : ZMod n)
    (p a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ hatBase n u * hatFun n m (u - p)) volume a b := by
  have hcont_base : Continuous (hatBase n) := by
    rw [← funext (hatFun_zero_index n)]
    exact continuous_hatFun hn 0
  have hcont : Continuous (fun u : ℝ ↦ hatBase n u * hatFun n m (u - p)) :=
    hcont_base.mul ((continuous_hatFun hn m).comp (continuous_id.sub continuous_const))
  exact hcont.intervalIntegrable a b

private lemma inner_hatMode_eq_centered_integral {n r : ℕ} (hn : 2 ≤ n) (i : Fin r)
    (k ℓ : ZMod n) (p : ℝ) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode hn k),
        periodicShiftOp 1 zero_lt_one r i p (h1PerEmbed 1 zero_lt_one (hatMode hn ℓ))⟫_ℝ =
      ∫ u in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹, hatBase n u * hatFun n (ℓ - k) (u - p) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have h2h : 2 * (n : ℝ)⁻¹ ≤ 1 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right h2n hh_pos.le
    rwa [mul_inv_cancel₀ hn_pos.ne'] at this
  rw [inner_hatMode_periodicShiftOp_eq_integral hn i k ℓ p]
  let f : ℝ → ℝ := fun x ↦ hatFun n k x * hatFun n ℓ (x - p)
  have hper : Function.Periodic f 1 := fun x ↦ by
    simp only [f]
    rw [hatFun_periodic, show x + 1 - p = (x - p) + 1 by ring, hatFun_periodic]
  let c : ℝ := (k.val : ℝ) / (n : ℝ)
  let h : ℝ := (n : ℝ)⁻¹
  have hshift : ∫ x in (0 : ℝ)..1, f x = ∫ x in (-h + c)..(1 - h + c), f x := by
    have h1 := (hper.intervalIntegral_add_eq (c - h) 0).symm
    rwa [zero_add, show c - h + 1 = 1 - h + c by ring, show c - h = -h + c by ring] at h1
  have hcomp : ∫ x in (-h + c)..(1 - h + c), f x =
      ∫ u in (-h)..(1 - h), hatBase n u * hatFun n (ℓ - k) (u - p) := by
    rw [← intervalIntegral.integral_comp_add_right f c (a := -h) (b := 1 - h)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [f, c, hatFun_add_node, hatFun_add_node_sub]
  have htail : ∫ u in h..(1 - h), hatBase n u * hatFun n (ℓ - k) (u - p) = 0 := by
    have hcongr : ∫ u in h..(1 - h), hatBase n u * hatFun n (ℓ - k) (u - p) =
        ∫ _ in h..(1 - h), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by linarith : h ≤ 1 - h)] at hu
      rw [hatBase_eq_zero_of_mem_Icc_right hn hu, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  change ∫ x in (0 : ℝ)..1, f x = _
  rw [hshift, hcomp, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hatBase_mul_hatFun hn (ℓ - k) p (-h) h)
    (intervalIntegrable_hatBase_mul_hatFun hn (ℓ - k) p h (1 - h)), htail, add_zero]

private lemma integral_eq_of_quadratic_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (c₀ c₁ c₂ : ℝ) (hpt : ∀ u ∈ Icc a b, f u = c₀ + c₁ * u + c₂ * u ^ 2) :
    ∫ u in a..b, f u =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3) -
        (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3) := by
  have hcongr : ∫ u in a..b, f u = ∫ u in a..b, (c₀ + c₁ * u + c₂ * u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hab] at hu
    exact hpt u hu
  let F : ℝ → ℝ := fun u ↦ c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F (c₀ + c₁ * u + c₂ * u ^ 2) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c₀ * x) c₀ u := by
      simpa using (hasDerivAt_id u).const_mul c₀
    have h2 : HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2) (c₁ * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (c₁ / 2) using 1; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ c₂ / 3 * x ^ 3) (c₂ * u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).const_mul (c₂ / 3) using 1; ring
    exact (h1.add h2).add h3
  rw [hcongr]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) a b)

private lemma integral_eq_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hpt : ∀ u ∈ Icc a b, f u = 0) :
    ∫ u in a..b, f u = 0 := by
  simpa using integral_eq_of_quadratic_on_Icc hab 0 0 0 fun u hu ↦ by simpa using hpt u hu

private lemma split_integral_four {f : ℝ → ℝ} (h : ∀ a b, IntervalIntegrable f volume a b)
    (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    ∫ u in x₀..x₄, f u =
      (∫ u in x₀..x₁, f u) + (∫ u in x₁..x₂, f u) + (∫ u in x₂..x₃, f u) +
        (∫ u in x₃..x₄, f u) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (h x₀ x₃) (h x₃ x₄),
    ← intervalIntegral.integral_add_adjacent_intervals (h x₀ x₂) (h x₂ x₃),
    ← intervalIntegral.integral_add_adjacent_intervals (h x₀ x₁) (h x₁ x₂)]

private lemma val_zmod_special {n : ℕ} (hn : 4 ≤ n) :
    (0 : ZMod n).val = 0 ∧ (1 : ZMod n).val = 1 ∧
      (-1 : ZMod n).val = n - 1 ∧ (-2 : ZMod n).val = n - 2 := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hm1 : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [eq_comm, ← add_eq_zero_iff_eq_neg]
    have hadd : (((n - 1 : ℕ) : ZMod n) + 1) = ((n - 1 + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [hadd, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have hm2 : (-2 : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
    rw [eq_comm, ← add_eq_zero_iff_eq_neg]
    have hadd : (((n - 2 : ℕ) : ZMod n) + 2) = ((n - 2 + 2 : ℕ) : ZMod n) := by push_cast; rfl
    rw [hadd, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  refine ⟨ZMod.val_zero, ZMod.val_one n, ?_, ?_⟩
  · rw [hm1, ZMod.val_natCast_of_lt (by omega)]
  · rw [hm2, ZMod.val_natCast_of_lt (by omega)]

private lemma step_facts_four {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ n ∧ (n : ℝ) ≠ 0 ∧ 0 < (n : ℝ)⁻¹ ∧ (n : ℝ) * (n : ℝ)⁻¹ = 1 ∧ 4 * (n : ℝ)⁻¹ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hnh : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have h4n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4h : 4 * (n : ℝ)⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h4n hh_pos.le
    rwa [hnh] at this
  exact ⟨by omega, hn_pos.ne', hh_pos, hnh, h4h⟩

private lemma centered_integral_case_zero {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ∫ u in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹, hatBase n u * hatFun n 0 (u - p) =
      let h : ℝ := (n : ℝ)⁻¹
      1 / h ^ 2 * (2 / 3 * (h - p) ^ 3 + p * (h - p) ^ 2 + p * h * (h - p) + 1 / 6 * p ^ 3) := by
  obtain ⟨hn2, hn_ne, _, _, h4h⟩ := step_facts_four hn
  set h : ℝ := (n : ℝ)⁻¹
  rw [split_integral_four (intervalIntegrable_hatBase_mul_hatFun hn2 0 p) (-h) (-h + p) 0 p h]
  have I1 : ∫ u in (-h)..(-h + p), hatBase n u * hatFun n 0 (u - p) = 0 :=
    integral_eq_zero_on_Icc (by linarith [hp.1]) fun u hu ↦ by
      rw [hatFun_zero_index,
        hatBase_eq_zero_of_mem_Icc_left hn2 (x := u - p)
          ⟨by linarith [hu.1, hp.2], by linarith [hu.2]⟩,
        mul_zero]
  have I2 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n 0 (u - p))
    (a := -h + p) (b := 0) (by linarith [hp.2])
    (1 - (n : ℝ) * p) (2 * (n : ℝ) - (n : ℝ) ^ 2 * p) ((n : ℝ) ^ 2) fun u hu ↦ by
      rw [hatFun_zero_index,
        hatBase_eq_of_mem_Icc_neg hn2 (x := u) ⟨by linarith [hu.1, hp.1], hu.2⟩,
        hatBase_eq_of_mem_Icc_neg hn2 (x := u - p) ⟨by linarith [hu.1], by linarith [hu.2, hp.1]⟩]
      ring
  have I3 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n 0 (u - p))
    (a := 0) (b := p) hp.1
    (1 - (n : ℝ) * p) ((n : ℝ) ^ 2 * p) (-(n : ℝ) ^ 2) fun u hu ↦ by
      rw [hatFun_zero_index,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u) ⟨hu.1, by linarith [hu.2, hp.2]⟩,
        hatBase_eq_of_mem_Icc_neg hn2 (x := u - p) ⟨by linarith [hu.1, hp.2], by linarith [hu.2]⟩]
      ring
  have I4 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n 0 (u - p))
    (a := p) (b := h) hp.2.le
    (1 + (n : ℝ) * p) (-(2 * (n : ℝ) + (n : ℝ) ^ 2 * p)) ((n : ℝ) ^ 2) fun u hu ↦ by
      rw [hatFun_zero_index,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u) ⟨by linarith [hu.1, hp.1], hu.2⟩,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u - p) ⟨by linarith [hu.1], by linarith [hu.2, hp.1]⟩]
      ring
  rw [I1, I2, I3, I4]
  dsimp only [h]
  field_simp [hn_ne]
  ring

private lemma centered_integral_case_one {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ∫ u in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹, hatBase n u * hatFun n 1 (u - p) =
      let h : ℝ := (n : ℝ)⁻¹
      1 / (6 * h ^ 2) * (h - p) ^ 3 := by
  obtain ⟨hn2, hn_ne, hh_pos, _, h4h⟩ := step_facts_four hn
  have hv1 : (1 : ZMod n).val = 1 := (val_zmod_special hn).2.1
  set h : ℝ := (n : ℝ)⁻¹
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hatBase_mul_hatFun hn2 1 p (-h) p)
    (intervalIntegrable_hatBase_mul_hatFun hn2 1 p p h)]
  have I1 : ∫ u in (-h)..p, hatBase n u * hatFun n 1 (u - p) = 0 :=
    integral_eq_zero_on_Icc (by linarith [hp.1, hh_pos]) fun u hu ↦ by
      rw [hatFun_def, hv1, Nat.cast_one, one_div,
        hatBase_eq_zero_of_mem_Icc_left hn2 (x := u - p - (n : ℝ)⁻¹)
          ⟨by linarith [hu.1, hp.2], by linarith [hu.2]⟩,
        mul_zero]
  have I2 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n 1 (u - p))
    (a := p) (b := h) hp.2.le
    (-(n : ℝ) * p) ((n : ℝ) + (n : ℝ) ^ 2 * p) (-(n : ℝ) ^ 2) fun u hu ↦ by
      rw [hatFun_def, hv1, Nat.cast_one, one_div,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u) ⟨by linarith [hu.1, hp.1], hu.2⟩,
        hatBase_eq_of_mem_Icc_neg hn2 (x := u - p - (n : ℝ)⁻¹)
          ⟨by linarith [hu.1], by linarith [hu.2, hp.1]⟩]
      field_simp [hn_ne]
      ring
  rw [I1, I2]
  dsimp only [h]
  field_simp [hn_ne]
  ring

private lemma centered_integral_case_neg_one {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ∫ u in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹, hatBase n u * hatFun n (-1) (u - p) =
      let h : ℝ := (n : ℝ)⁻¹
      1 / h ^ 2 * (1 / 6 * (h - p) ^ 3 - 1 / 3 * p ^ 3 + h ^ 2 * p) := by
  obtain ⟨hn2, hn_ne, _, hnh, h4h⟩ := step_facts_four hn
  have hshift_m1 : ∀ u : ℝ, hatFun n (-1) (u - p) = hatBase n (u - p + (n : ℝ)⁻¹) := fun u ↦ by
    rw [hatFun_def, (val_zmod_special hn).2.2.1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      div_eq_mul_inv, sub_mul, hnh, one_mul,
      show u - p - (1 - (n : ℝ)⁻¹) = (u - p + (n : ℝ)⁻¹) - 1 by ring]
    simpa [sub_add_cancel] using (hatBase_periodic n (u - p + (n : ℝ)⁻¹ - 1)).symm
  set h : ℝ := (n : ℝ)⁻¹
  rw [split_integral_four (intervalIntegrable_hatBase_mul_hatFun hn2 (-1) p) (-h) (-h + p) 0 p h]
  have I1 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n (-1) (u - p))
    (a := -h) (b := -h + p) (by linarith [hp.1])
    (2 - (n : ℝ) * p) (3 * (n : ℝ) - (n : ℝ) ^ 2 * p) ((n : ℝ) ^ 2) fun u hu ↦ by
      rw [hshift_m1, hatBase_eq_of_mem_Icc_neg hn2 (x := u) ⟨hu.1, by linarith [hu.2, hp.2]⟩,
        hatBase_eq_of_mem_Icc_neg hn2 (x := u - p + h)
          ⟨by linarith [hu.1, hp.2], by linarith [hu.2]⟩]
      dsimp only [h]; field_simp [hn_ne]; ring
  have I2 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n (-1) (u - p))
    (a := -h + p) (b := 0) (by linarith [hp.2])
    ((n : ℝ) * p) (-(n : ℝ) + (n : ℝ) ^ 2 * p) (-(n : ℝ) ^ 2) fun u hu ↦ by
      rw [hshift_m1, hatBase_eq_of_mem_Icc_neg hn2 (x := u) ⟨by linarith [hu.1, hp.1], hu.2⟩,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u - p + h)
          ⟨by linarith [hu.1], by linarith [hu.2, hp.1]⟩]
      dsimp only [h]; field_simp [hn_ne]; ring
  have I3 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n (-1) (u - p))
    (a := 0) (b := p) hp.1
    ((n : ℝ) * p) (-(n : ℝ) - (n : ℝ) ^ 2 * p) ((n : ℝ) ^ 2) fun u hu ↦ by
      rw [hshift_m1, hatBase_eq_of_mem_Icc_pos hn2 (x := u) ⟨hu.1, by linarith [hu.2, hp.2]⟩,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u - p + h)
          ⟨by linarith [hu.1, hp.2], by linarith [hu.2]⟩]
      dsimp only [h]; field_simp [hn_ne]; ring
  have I4 : ∫ u in p..h, hatBase n u * hatFun n (-1) (u - p) = 0 :=
    integral_eq_zero_on_Icc hp.2.le fun u hu ↦ by
      rw [hshift_m1,
        hatBase_eq_zero_of_mem_Icc_right hn2 (x := u - p + h)
          ⟨by linarith [hu.1], by linarith [hu.2, hp.1]⟩,
        mul_zero]
  rw [I1, I2, I3, I4]
  dsimp only [h]
  field_simp [hn_ne]
  ring

private lemma centered_integral_case_neg_two {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ∫ u in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹, hatBase n u * hatFun n (-2) (u - p) =
      let h : ℝ := (n : ℝ)⁻¹
      1 / (6 * h ^ 2) * p ^ 3 := by
  obtain ⟨hn2, hn_ne, hh_pos, hnh, h4h⟩ := step_facts_four hn
  have hshift_m2 :
      ∀ u : ℝ, hatFun n (-2) (u - p) = hatBase n (u - p + 2 * (n : ℝ)⁻¹) := fun u ↦ by
    rw [hatFun_def, (val_zmod_special hn).2.2.2, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
      div_eq_mul_inv, sub_mul, hnh,
      show u - p - (1 - 2 * (n : ℝ)⁻¹) = (u - p + 2 * (n : ℝ)⁻¹) - 1 by ring]
    simpa [sub_add_cancel] using (hatBase_periodic n (u - p + 2 * (n : ℝ)⁻¹ - 1)).symm
  set h : ℝ := (n : ℝ)⁻¹
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hatBase_mul_hatFun hn2 (-2) p (-h) (-h + p))
    (intervalIntegrable_hatBase_mul_hatFun hn2 (-2) p (-h + p) h)]
  have I1 := integral_eq_of_quadratic_on_Icc (f := fun u ↦ hatBase n u * hatFun n (-2) (u - p))
    (a := -h) (b := -h + p) (by linarith [hp.1])
    (-1 + (n : ℝ) * p) (-(2 * (n : ℝ)) + (n : ℝ) ^ 2 * p) (-(n : ℝ) ^ 2) fun u hu ↦ by
      rw [hshift_m2, hatBase_eq_of_mem_Icc_neg hn2 (x := u) ⟨hu.1, by linarith [hu.2, hp.2]⟩,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u - p + 2 * h)
          ⟨by linarith [hu.1, hp.2], by linarith [hu.2]⟩]
      dsimp only [h]; field_simp [hn_ne]; ring
  have I2 : ∫ u in (-h + p)..h, hatBase n u * hatFun n (-2) (u - p) = 0 :=
    integral_eq_zero_on_Icc (by linarith [hp.2, hh_pos]) fun u hu ↦ by
      rw [hshift_m2,
        hatBase_eq_zero_of_mem_Icc_right hn2 (x := u - p + 2 * h)
          ⟨by linarith [hu.1], by linarith [hu.2, hp.1]⟩,
        mul_zero]
  rw [I1, I2]
  dsimp only [h]
  field_simp [hn_ne]
  ring

private lemma centered_integral_case_other {n : ℕ} (hn : 4 ≤ n) {m : ZMod n}
    (h0 : m ≠ 0) (h1 : m ≠ 1) (hm1 : m ≠ -1) (hm2 : m ≠ -2) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ∫ u in (-(n : ℝ)⁻¹)..(n : ℝ)⁻¹, hatBase n u * hatFun n m (u - p) = 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hn2, _, hh_pos, hnh, _⟩ := step_facts_four hn
  obtain ⟨hv0, hv1, hvm1, hvm2⟩ := val_zmod_special hn
  have hm_lt : m.val < n := ZMod.val_lt m
  have hne0 : m.val ≠ 0 := fun h ↦ h0 (ZMod.val_injective n (h.trans hv0.symm))
  have hne1 : m.val ≠ 1 := fun h ↦ h1 (ZMod.val_injective n (h.trans hv1.symm))
  have hnem1 : m.val ≠ n - 1 := fun h ↦ hm1 (ZMod.val_injective n (h.trans hvm1.symm))
  have hnem2 : m.val ≠ n - 2 := fun h ↦ hm2 (ZMod.val_injective n (h.trans hvm2.symm))
  have hm_ge : 2 ≤ m.val := by omega
  have hm_le : m.val + 3 ≤ n := by omega
  have hge_real : 2 * (n : ℝ)⁻¹ ≤ (m.val : ℝ) * (n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge) hh_pos.le
  have hle_real : ((m.val : ℝ) + 3) * (n : ℝ)⁻¹ ≤ 1 := by
    calc ((m.val : ℝ) + 3) * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hh_pos.le
      _ = 1 := hnh
  refine integral_eq_zero_on_Icc (by linarith) fun u hu ↦ ?_
  rw [hatFun_def, div_eq_mul_inv, ← hatBase_periodic n (u - p - (m.val : ℝ) * (n : ℝ)⁻¹),
    hatBase_eq_zero_of_mem_Icc_right hn2 (x := u - p - (m.val : ℝ) * (n : ℝ)⁻¹ + 1)
      ⟨by linarith [hu.1, hp.2, hle_real], by linarith [hu.2, hp.1, hge_real]⟩,
    mul_zero]

/-- Closed-form shifted hat-mode inner product `⟪ψ_k, T_i(p) ψ_ℓ⟫ = lemma2MassFormula n k ℓ p`
for `4 ≤ n` and `p ∈ [0, 1 / n)`. -/
theorem lemma2_hat_shift_inner {n r : ℕ} (hn : 4 ≤ n) (i : Fin r) (k ℓ : ZMod n) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode (by omega : 2 ≤ n) k),
        periodicShiftOp 1 zero_lt_one r i p
          (h1PerEmbed 1 zero_lt_one (hatMode (by omega : 2 ≤ n) ℓ))⟫_ℝ =
      lemma2MassFormula n k ℓ p := by
  have hn2 : 2 ≤ n := by omega
  rw [inner_hatMode_eq_centered_integral hn2 i k ℓ p, lemma2MassFormula_def]
  have hc0 : (ℓ = k) ↔ (ℓ - k = 0) := sub_eq_zero.symm
  have hc1 : (ℓ = k + 1) ↔ (ℓ - k = 1) := by rw [add_comm, ← sub_eq_iff_eq_add]
  have hcm1 : (ℓ = k - 1) ↔ (ℓ - k = -1) := by
    rw [sub_eq_add_neg k 1, add_comm, ← sub_eq_iff_eq_add]
  have hcm2 : (ℓ = k - 2) ↔ (ℓ - k = -2) := by
    rw [sub_eq_add_neg k 2, add_comm, ← sub_eq_iff_eq_add]
  simp only [hc0, hc1, hcm1, hcm2]
  set m : ZMod n := ℓ - k
  by_cases h0 : m = 0
  · rw [h0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact centered_integral_case_zero hn hp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    by_cases h1 : m = 1
    · rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact centered_integral_case_one hn hp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases hm1 : m = -1
      · rw [hm1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact centered_integral_case_neg_one hn hp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
        by_cases hm2 : m = -2
        · rw [hm2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact centered_integral_case_neg_two hn hp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm2]
          exact centered_integral_case_other hn h0 h1 hm1 hm2 hp

private lemma hasDerivAt_cubic (c₀ c₁ c₂ c₃ q : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)
      (c₁ + 2 * c₂ * q + 3 * c₃ * q ^ 2) q := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 q := hasDerivAt_const q c₀
  have h1 : HasDerivAt (fun s : ℝ ↦ c₁ * s) c₁ q := by
    simpa using (hasDerivAt_id q).const_mul c₁
  have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (2 * c₂ * q) q := by
    convert (hasDerivAt_pow 2 q).const_mul c₂ using 1; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ c₃ * s ^ 3) (3 * c₃ * q ^ 2) q := by
    convert (hasDerivAt_pow 3 q).const_mul c₃ using 1; ring
  convert ((h0.add h1).add h2).add h3 using 1
  ring

private lemma hasDerivAt_lemma2MassFormula (n : ℕ) (k ℓ : ZMod n) (q : ℝ) :
    HasDerivAt (lemma2MassFormula n k ℓ) (lemma2DerivFormula n k ℓ q) q := by
  rw [funext (lemma2MassFormula_def n k ℓ), lemma2DerivFormula_def]
  dsimp only
  set h : ℝ := (n : ℝ)⁻¹
  split_ifs
  · rw [show (fun p : ℝ ↦ 1 / h ^ 2 * (2 / 3 * (h - p) ^ 3 + p * (h - p) ^ 2 +
        p * h * (h - p) + 1 / 6 * p ^ 3)) =
      (fun s : ℝ ↦ 1 / h ^ 2 * (2 / 3 * h ^ 3) + 0 * s +
        (-(1 / h ^ 2 * h)) * s ^ 2 + (1 / h ^ 2 * (1 / 2)) * s ^ 3) by ext s; ring]
    convert hasDerivAt_cubic (1 / h ^ 2 * (2 / 3 * h ^ 3)) 0 (-(1 / h ^ 2 * h))
      (1 / h ^ 2 * (1 / 2)) q using 1
    ring
  · rw [show (fun p : ℝ ↦ 1 / (6 * h ^ 2) * (h - p) ^ 3) =
      (fun s : ℝ ↦ 1 / (6 * h ^ 2) * h ^ 3 + (-(1 / (6 * h ^ 2) * (3 * h ^ 2))) * s +
        (1 / (6 * h ^ 2) * (3 * h)) * s ^ 2 + (-(1 / (6 * h ^ 2))) * s ^ 3) by ext s; ring]
    convert hasDerivAt_cubic (1 / (6 * h ^ 2) * h ^ 3) (-(1 / (6 * h ^ 2) * (3 * h ^ 2)))
      (1 / (6 * h ^ 2) * (3 * h)) (-(1 / (6 * h ^ 2))) q using 1
    ring
  · rw [show (fun p : ℝ ↦ 1 / h ^ 2 * (1 / 6 * (h - p) ^ 3 - 1 / 3 * p ^ 3 + h ^ 2 * p)) =
      (fun s : ℝ ↦ 1 / h ^ 2 * (1 / 6 * h ^ 3) + (1 / h ^ 2 * (1 / 2 * h ^ 2)) * s +
        (1 / h ^ 2 * (1 / 2 * h)) * s ^ 2 + (-(1 / h ^ 2 * (1 / 2))) * s ^ 3) by ext s; ring]
    convert hasDerivAt_cubic (1 / h ^ 2 * (1 / 6 * h ^ 3)) (1 / h ^ 2 * (1 / 2 * h ^ 2))
      (1 / h ^ 2 * (1 / 2 * h)) (-(1 / h ^ 2 * (1 / 2))) q using 1
    ring
  · rw [show (fun p : ℝ ↦ 1 / (6 * h ^ 2) * p ^ 3) =
      (fun s : ℝ ↦ 0 + 0 * s + 0 * s ^ 2 + 1 / (6 * h ^ 2) * s ^ 3) by ext s; ring]
    convert hasDerivAt_cubic 0 0 0 (1 / (6 * h ^ 2)) q using 1
    ring
  · exact hasDerivAt_const q 0

private lemma continuous_lemma2DerivFormula (n : ℕ) (k ℓ : ZMod n) :
    Continuous (lemma2DerivFormula n k ℓ) := by
  rw [funext (lemma2DerivFormula_def n k ℓ)]
  dsimp only
  split_ifs <;> continuity

/-- Closed-form shifted hat-mode path-derivative inner product
`⟪ψ_k, ∂_{p_i} T_i(p) ψ_ℓ⟫ = lemma2DerivFormula n k ℓ p` for `4 ≤ n` and `p ∈ [0, 1 / n)`. -/
theorem lemma2_hat_shift_deriv_inner {n r : ℕ} (hn : 4 ≤ n) (i : Fin r) (k ℓ : ZMod n) {p : ℝ}
    (hp : p ∈ Ico 0 (n : ℝ)⁻¹) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode (by omega : 2 ≤ n) k),
        pathDerivOp (periodicShiftOp 1 zero_lt_one r) (h1PerEmbed 1 zero_lt_one) i
          (hatMode (by omega : 2 ≤ n) ℓ) p⟫_ℝ =
      lemma2DerivFormula n k ℓ p := by
  have hn2 : 2 ≤ n := by omega
  have hh_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  let F : ℝ → ℝ := fun q ↦
    ⟪h1PerEmbed 1 zero_lt_one (hatMode hn2 k),
      periodicShiftOp 1 zero_lt_one r i q (h1PerEmbed 1 zero_lt_one (hatMode hn2 ℓ))⟫_ℝ
  let G : ℝ → ℝ := fun q ↦
    ⟪h1PerEmbed 1 zero_lt_one (hatMode hn2 k),
      pathDerivOp (periodicShiftOp 1 zero_lt_one r) (h1PerEmbed 1 zero_lt_one) i
        (hatMode hn2 ℓ) q⟫_ℝ
  have hF_deriv : ∀ q : ℝ, HasDerivAt F (G q) q := fun q ↦ by
    have hshift : HasDerivAt
        (fun s ↦ periodicShiftOp 1 zero_lt_one r i s (h1PerEmbed 1 zero_lt_one (hatMode hn2 ℓ)))
        (pathDerivOp (periodicShiftOp 1 zero_lt_one r) (h1PerEmbed 1 zero_lt_one) i
          (hatMode hn2 ℓ) q) q := by
      rw [pathDerivOp_periodicShiftOp]
      simpa only [periodicShiftOp_apply] using
        hasDerivAt_periodicShiftL_h1Per 1 zero_lt_one (hatMode hn2 ℓ) q
    simpa [F, G] using
      (hasDerivAt_const q (h1PerEmbed 1 zero_lt_one (hatMode hn2 k))).inner ℝ hshift
  have hEqOn_open : EqOn G (lemma2DerivFormula n k ℓ) (Ioo 0 (n : ℝ)⁻¹) := fun q hq ↦ by
    have hev : F =ᶠ[𝓝 q] lemma2MassFormula n k ℓ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq) fun s hs ↦
        lemma2_hat_shift_inner hn i k ℓ ⟨hs.1.le, hs.2⟩
    exact (hF_deriv q).unique ((hasDerivAt_lemma2MassFormula n k ℓ q).congr_of_eventuallyEq hev)
  have hcont_G : Continuous G := by
    have heq : G = fun q ↦ ⟪h1PerEmbed 1 zero_lt_one (hatMode hn2 k),
        -periodicShiftL 1 zero_lt_one q
          (TauCeti.W1p.gradient (hatMode hn2 ℓ : PathScalarSpace 1))⟫_ℝ := by
      ext q; simp only [G, pathDerivOp_periodicShiftOp]
    rw [heq]
    exact continuous_const.inner
      ((continuous_periodicShiftL 1 zero_lt_one
        (TauCeti.W1p.gradient (hatMode hn2 ℓ : PathScalarSpace 1))).neg)
  have hEqOn_closed : EqOn G (lemma2DerivFormula n k ℓ) (Icc 0 (n : ℝ)⁻¹) := by
    rw [← closure_Ioo hh_pos.ne]
    exact hEqOn_open.closure hcont_G (continuous_lemma2DerivFormula n k ℓ)
  exact hEqOn_closed (Ico_subset_Icc_self hp)

/-- Closed-form shifted hat-mode inner product for `p_i = q h + p̃` with `q ∈ ℤ` and
`p̃ ∈ [0, 1 / n)` when `4 ≤ n`. -/
theorem example3_hat_shift_inner {n r : ℕ} (hn : 4 ≤ n) (i : Fin r) (k ℓ : ZMod n) (q : ℤ)
    {p_tilde : ℝ} (hp : p_tilde ∈ Ico 0 (n : ℝ)⁻¹) :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode (by omega : 2 ≤ n) k),
        periodicShiftOp 1 zero_lt_one r i ((q : ℝ) * (n : ℝ)⁻¹ + p_tilde)
          (h1PerEmbed 1 zero_lt_one (hatMode (by omega : 2 ≤ n) ℓ))⟫_ℝ =
      example3MassFormula n k ℓ q p_tilde := by
  rw [inner_hatMode_periodicShift_grid_add (by omega : 2 ≤ n) i k ℓ q p_tilde,
    lemma2_hat_shift_inner hn i k (ℓ + (q : ZMod n)) hp,
    example3MassFormula_eq_lemma2MassFormula]

/-- Entrywise closed-form evaluation of `spatialDataMassMatrix` (`F_i(q h + p̃)`) on the `Fin n`
periodic hat basis for `4 ≤ n` and `p̃ ∈ [0, 1 / n)`. -/
theorem spatialDataMassMatrix_hatMode_eq {n r : ℕ} (hn : 4 ≤ n) (i : Fin r) (q : ℤ)
    {p_tilde : ℝ} (hp : p_tilde ∈ Ico 0 (n : ℝ)⁻¹) (k ℓ : Fin n) :
    spatialDataMassMatrix (h1PerEmbed 1 zero_lt_one) (periodicShiftOp 1 zero_lt_one r)
        (fun j : Fin n ↦ hatMode (by omega : 2 ≤ n) (finToZMod j)) i
        ((q : ℝ) * (n : ℝ)⁻¹ + p_tilde) k ℓ =
      example3MassFormula n (finToZMod k) (finToZMod ℓ) q p_tilde := by
  rw [spatialDataMassMatrix_apply]
  exact example3_hat_shift_inner hn i (finToZMod k) (finToZMod ℓ) q hp

/-- Entrywise closed-form evaluation of `spatialDataDerivMatrix` (`G_i(q h + p̃)`) on the `Fin n`
periodic hat basis for `4 ≤ n` and `p̃ ∈ [0, 1 / n)`. -/
theorem spatialDataDerivMatrix_hatMode_eq {n r : ℕ} (hn : 4 ≤ n) (i : Fin r) (q : ℤ)
    {p_tilde : ℝ} (hp : p_tilde ∈ Ico 0 (n : ℝ)⁻¹) (k ℓ : Fin n) :
    spatialDataDerivMatrix (h1PerEmbed 1 zero_lt_one) (periodicShiftOp 1 zero_lt_one r)
        (fun j : Fin n ↦ hatMode (by omega : 2 ≤ n) (finToZMod j)) i
        ((q : ℝ) * (n : ℝ)⁻¹ + p_tilde) k ℓ =
      lemma2DerivFormula n (finToZMod k) (finToZMod ℓ + (q : ZMod n)) p_tilde := by
  rw [spatialDataDerivMatrix_apply,
    inner_hatMode_pathDerivOp_grid_add (by omega : 2 ≤ n) i (finToZMod k) (finToZMod ℓ) q p_tilde]
  exact lemma2_hat_shift_deriv_inner hn i (finToZMod k) (finToZMod ℓ + (q : ZMod n)) hp

end Lemma2AndExample3

section SharpnessCounterexample

/-- True shifted inner product at `n = 3`, `k = 1`, `ℓ = 2`, `p = 1 / 6 ∈ [0, 1 / 3)`: periodic
wrap-around produces two overlapping tent segments totaling `1 / 72`. -/
theorem inner_hatMode_n3_eq :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode (by decide : 2 ≤ 3) 1),
        periodicShiftOp 1 zero_lt_one 1 0 (1 / 6)
          (h1PerEmbed 1 zero_lt_one (hatMode (by decide : 2 ≤ 3) 2))⟫_ℝ = 1 / 72 := by
  have hn2 : 2 ≤ 3 := by decide
  rw [inner_hatMode_eq_centered_integral hn2 0 1 2 (1 / 6)]
  have hsub : ((2 : ZMod 3) - 1) = (1 : ZMod 3) := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  rw [hsub, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hatBase_mul_hatFun hn2 1 (1 / 6) (-((3 : ℕ) : ℝ)⁻¹) (-1 / 6))
      (intervalIntegrable_hatBase_mul_hatFun hn2 1 (1 / 6) (-1 / 6) ((3 : ℕ) : ℝ)⁻¹),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hatBase_mul_hatFun hn2 1 (1 / 6) (-1 / 6) (1 / 6))
      (intervalIntegrable_hatBase_mul_hatFun hn2 1 (1 / 6) (1 / 6) ((3 : ℕ) : ℝ)⁻¹)]
  have I1 := integral_eq_of_quadratic_on_Icc
    (f := fun u ↦ hatBase 3 u * hatFun 3 1 (u - 1 / 6))
    (a := -((3 : ℕ) : ℝ)⁻¹) (b := -1 / 6) (by norm_num)
    (-1 / 2) (-9 / 2) (-9) fun u hu ↦ by
      have harg : hatFun 3 1 (u - 1 / 6) = hatBase 3 (u + 1 / 2) := by
        rw [hatFun_def, hv1]
        norm_num
        rw [show u - 1 / 6 - 1 / 3 = (u + 1 / 2) - 1 by ring]
        simpa [sub_add_cancel] using (hatBase_periodic 3 (u + 1 / 2 - 1)).symm
      rw [harg, hatBase_eq_of_mem_Icc_neg hn2 (x := u) ⟨hu.1, by linarith [hu.2]⟩,
        hatBase_eq_of_mem_Icc_pos hn2 (x := u + 1 / 2)
          ⟨by norm_num at hu; linarith [hu.1], by norm_num; linarith [hu.2]⟩]
      norm_num
      ring
  have I2 : ∫ u in (-1 / 6 : ℝ)..(1 / 6), hatBase 3 u * hatFun 3 1 (u - 1 / 6) = 0 :=
    integral_eq_zero_on_Icc (by norm_num) fun u hu ↦ by
      rw [hatFun_def, hv1]
      have harg : u - 1 / 6 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ∈
          Icc (-(1 - ((3 : ℕ) : ℝ)⁻¹)) (-((3 : ℕ) : ℝ)⁻¹) :=
        ⟨by norm_num; linarith [hu.1], by norm_num; linarith [hu.2]⟩
      rw [hatBase_eq_zero_of_mem_Icc_left hn2
          (x := u - 1 / 6 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) harg,
        mul_zero]
  have I3 := integral_eq_of_quadratic_on_Icc
    (f := fun u ↦ hatBase 3 u * hatFun 3 1 (u - 1 / 6))
    (a := 1 / 6) (b := ((3 : ℕ) : ℝ)⁻¹) (by norm_num)
    (-1 / 2) (9 / 2) (-9) fun u hu ↦ by
      rw [hatFun_def, hv1]
      have harg : u - 1 / 6 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ∈ Icc (-((3 : ℕ) : ℝ)⁻¹) 0 :=
        ⟨by norm_num; linarith [hu.1], by norm_num at hu; linarith [hu.2]⟩
      rw [hatBase_eq_of_mem_Icc_pos hn2 (x := u) ⟨by linarith [hu.1], hu.2⟩,
        hatBase_eq_of_mem_Icc_neg hn2 (x := u - 1 / 6 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) harg]
      norm_num
      ring
  rw [I1, I2, I3]
  norm_num

/-- Evaluation of the literal 5-branch formula `lemma2MassFormula 3 1 2 (1 / 6) = 1 / 144` (the
single `ℓ = k + 1` branch, missing the `ℓ = k - 2` wrap-around contribution in `ZMod 3`). -/
theorem lemma2MassFormula_n3_eq :
    lemma2MassFormula 3 1 2 (1 / 6) = 1 / 144 := by
  rw [lemma2MassFormula_def]
  have hne : ((2 : ZMod 3) = 1) ↔ False := by decide
  have heq : ((2 : ZMod 3) = 1 + 1) ↔ True := by decide
  simp only [hne, heq, ↓reduceIte]
  norm_num

/-- Sharpness witness (`n = 3 < 4`): for `k = 1`, `ℓ = 2` in `ZMod 3` (`ℓ = k + 1` and `ℓ = k - 2`
simultaneously) and `p = 1 / 6 ∈ [0, 1 / 3)`, the true shifted inner product `1 / 72` differs from
`lemma2MassFormula 3 1 2 (1 / 6) = 1 / 144`. -/
theorem erratum3_lemma2_counterexample_n3 :
    ⟪h1PerEmbed 1 zero_lt_one (hatMode (by decide : 2 ≤ 3) 1),
        periodicShiftOp 1 zero_lt_one 1 0 (1 / 6)
          (h1PerEmbed 1 zero_lt_one (hatMode (by decide : 2 ≤ 3) 2))⟫_ℝ ≠
      lemma2MassFormula 3 1 2 (1 / 6) := by
  rw [inner_hatMode_n3_eq, lemma2MassFormula_n3_eq]
  norm_num

end SharpnessCounterexample

end Papers.arxiv_2107_03481
