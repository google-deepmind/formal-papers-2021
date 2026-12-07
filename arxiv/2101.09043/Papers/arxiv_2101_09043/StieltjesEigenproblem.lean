module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2101_09043.Discretization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Positive Ground States of Irreducible Stieltjes Nonlinear Eigenproblems

This module formalizes the nonlinear Perron–Frobenius theory and positive-solution existence and
uniqueness results from Section 2.2 (Lemmas 2.2 and 2.3, Remark 2.4, and Theorem 2.5) of Xuping
Zhang and Haimei Huo, *Homotopy Methods for Eigenvector-Dependent Nonlinear Eigenvalue Problems*
(`arXiv:2101.09043v1`).

## Main declarations

* `Papers.«arxiv-2101.09043».minEigenvalue`: smallest eigenvalue `μ > 0` of an irreducible
  Stieltjes matrix `A`, with strictly positive eigenvector `w` (`A *ᵥ w = μ • w`) and Rayleigh
  quotient bound `μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)`.
* `Papers.«arxiv-2101.09043».exists_pos_solution_stieltjes`,
  `Papers.«arxiv-2101.09043».unique_pos_solution_stieltjes`: Lemma 2.2 establishing existence and
  uniqueness of a strictly positive solution `x` to `A *ᵥ x + F(x) = λ • x` for `λ > μ`.
* `Papers.«arxiv-2101.09043».posSolution`, `Papers.«arxiv-2101.09043».posSolution_strictMono`,
  `Papers.«arxiv-2101.09043».continuousOn_posSolution`,
  `Papers.«arxiv-2101.09043».tendsto_posSolution_atTop`,
  `Papers.«arxiv-2101.09043».tendsto_posSolution_nhdsGT`: Lemma 2.3 establishing strict
  monotonicity, continuity on `(μ, ∞)`, blow-up as `λ → ∞`, and vanishing as `λ → μ⁺`.
* `Papers.«arxiv-2101.09043».existsUnique_pos_normalized_stieltjes`: Remark 2.4 proving existence
  and uniqueness of a normalized positive eigenpair `(x, λ)` with `x ⬝ᵥ x = r ^ 2` for `r > 0`.
* `Papers.«arxiv-2101.09043».existsUnique_pos_nonlinearEigenpair1D`,
  `Papers.«arxiv-2101.09043».existsUnique_pos_nonlinearEigenpair2D`: Theorem 2.5 proving existence
  and uniqueness of positive ground-state solutions for the 1D and 2D discrete Gross–Pitaevskii
  eigenproblems.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Lemma 2.2: `minEigenvalue`, `exists_pos_solution_stieltjes`, `unique_pos_solution_stieltjes`
  * Lemma 2.3: `posSolution`, `posSolution_strictMono`, `continuousOn_posSolution`,
    `tendsto_posSolution_atTop`, `tendsto_posSolution_nhdsGT`
  * Remark 2.4: `existsUnique_pos_normalized_stieltjes`
  * Theorem 2.5: `existsUnique_pos_nonlinearEigenpair1D`, `existsUnique_pos_nonlinearEigenpair2D`

## Formalization notes

None.
-/

public section

open Matrix Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2101_09043

/-! ### 1. Symmetric Irreducible Perron–Frobenius Ground State -/

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hpos : 0 < x i * x i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j))
    (Finset.mem_univ i))

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    dotProduct x x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (dotProduct_self_pos_of_ne_zero hx).ne' h

private lemma isCompact_unitSphere_dotProduct {ι : Type*} [Fintype ι] :
    IsCompact {x : ι → ℝ | dotProduct x x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hcont : Continuous (fun x : ι → ℝ ↦ dotProduct x x) := by
      unfold dotProduct
      fun_prop
    exact isClosed_singleton.preimage hcont
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : x i * x i ≤ 1 := by
      have hle : x i * x i ≤ dotProduct x x :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      linarith [show dotProduct x x = 1 from hx]
    nlinarith [abs_nonneg (x i), sq_abs (x i)]

private lemma mulVec_eq_zero_of_isSymm_of_quad_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM_symm : M.IsSymm) (hM_nn : ∀ x : ι → ℝ, 0 ≤ dotProduct x (M *ᵥ x))
    {w : ι → ℝ} (hw : dotProduct w (M *ᵥ w) = 0) :
    M *ᵥ w = 0 := by
  let y : ι → ℝ := M *ᵥ w
  let a : ℝ := dotProduct y y
  let b : ℝ := dotProduct y (M *ᵥ y)
  have ha_nn : 0 ≤ a := dotProduct_self_nonneg y
  have hb_nn : 0 ≤ b := hM_nn y
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := fun t ↦ by
    have h0 := hM_nn (w + t • y)
    have hwy : dotProduct w (M *ᵥ y) = a := by
      rw [hM_symm.dotProduct_mulVec_comm]
    have hexp : dotProduct (w + t • y) (M *ᵥ (w + t • y)) =
        dotProduct w (M *ᵥ w) + 2 * t * a + t ^ 2 * b := by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hwy]
      dsimp [a, b, y]
      ring
    linarith [hw]
  have ha0 : a = 0 := by
    by_contra ha_ne
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha_ne)
    let c : ℝ := b + 1
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hneg := hquad (-a / c)
    have hcalc : 2 * (-a / c) * a + (-a / c) ^ 2 * b = -(a ^ 2 * (b + 2)) / c ^ 2 := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      dsimp [c] at hc_ne ⊢
      field_simp
      ring
    rw [hcalc] at hneg
    have hnum : 0 < a ^ 2 * (b + 2) := by positivity
    have hden : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hlt : -(a ^ 2 * (b + 2)) / c ^ 2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    linarith
  exact (dotProduct_self_eq_zero_iff y).mp ha0

/-- Spectral existence for an irreducible Stieltjes matrix `A`: there exist a smallest eigenvalue
`μ > 0`, a strictly positive eigenvector `w` (`A *ᵥ w = μ • w`), and the variational lower bound
`μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` for all `x`. -/
theorem exists_minEigenvalue_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) :
    ∃ μ : ℝ, 0 < μ ∧
      (∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ A *ᵥ w = μ • w) ∧
      (∀ x : ι → ℝ, μ * dotProduct x x ≤ dotProduct x (A *ᵥ x)) := by
  obtain ⟨c, _, hB_irr⟩ := hA.exists_shift_isIrreducible
  let B : Matrix ι ι ℝ := c • (1 : Matrix ι ι ℝ) - A
  have hB_symm : B.IsSymm := (isSymm_one.smul c).sub hA.isSymm
  let S : Set (ι → ℝ) := {x | dotProduct x x = 1}
  have hS_ne : S.Nonempty := by
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨Pi.single i₀ 1, ?_⟩
    change dotProduct (Pi.single i₀ 1) (Pi.single i₀ 1) = 1
    rw [dotProduct, Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  let Q : (ι → ℝ) → ℝ := fun x ↦ dotProduct x (B *ᵥ x)
  have hQ_cont : Continuous Q := by
    unfold Q dotProduct mulVec
    fun_prop
  obtain ⟨v, hvS, hv_max⟩ :=
    isCompact_unitSphere_dotProduct.exists_isMaxOn hS_ne hQ_cont.continuousOn
  let w : ι → ℝ := fun i ↦ |v i|
  have hwS : w ∈ S := by
    change dotProduct w w = 1
    calc dotProduct w w = ∑ i : ι, |v i| * |v i| := rfl
      _ = ∑ i : ι, v i * v i := Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs, sq]
      _ = dotProduct v v := rfl
      _ = 1 := hvS
  have hQv_le_Qw : Q v ≤ Q w := by
    simp only [Q, dotProduct, mulVec]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc v i * (B i j * v j) ≤ |v i * (B i j * v j)| := le_abs_self _
      _ = |v i| * (|B i j| * |v j|) := by rw [abs_mul, abs_mul]
      _ = w i * (B i j * w j) := by rw [abs_of_nonneg (hB_irr.nonneg i j)]
  have hw_max : ∀ x ∈ S, Q x ≤ Q w := fun x hx ↦ (hv_max hx).trans hQv_le_Qw
  let r : ℝ := Q w
  have hrayleigh_B : ∀ x : ι → ℝ, dotProduct x (B *ᵥ x) ≤ r * dotProduct x x := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < dotProduct x x := dotProduct_self_pos_of_ne_zero hx0
      let s : ℝ := Real.sqrt (dotProduct x x)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
      have hs_sq : s * s = dotProduct x x := Real.mul_self_sqrt hx_pos.le
      let y : ι → ℝ := s⁻¹ • x
      have hyS : y ∈ S := by
        change dotProduct y y = 1
        simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hs_ne : s ≠ 0 := hs_pos.ne'
        rw [← mul_assoc, ← hs_sq]
        field_simp
      have hy_le : Q y ≤ r := hw_max y hyS
      have hQy : Q y = (s⁻¹ * s⁻¹) * dotProduct x (B *ᵥ x) := by
        dsimp [Q, y]
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hQy] at hy_le
      have hmul := mul_le_mul_of_nonneg_left hy_le (mul_nonneg hs_pos.le hs_pos.le)
      have hleft : (s * s) * ((s⁻¹ * s⁻¹) * dotProduct x (B *ᵥ x)) = dotProduct x (B *ᵥ x) := by
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp
      rw [hleft, hs_sq, mul_comm (dotProduct x x) r] at hmul
      exact hmul
  let M : Matrix ι ι ℝ := r • (1 : Matrix ι ι ℝ) - B
  have hM_symm : M.IsSymm := (isSymm_one.smul r).sub hB_symm
  have hM_nn : ∀ x : ι → ℝ, 0 ≤ dotProduct x (M *ᵥ x) := fun x ↦ by
    have hexp : dotProduct x (M *ᵥ x) = r * dotProduct x x - dotProduct x (B *ᵥ x) := by
      simp [M, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub]
    linarith [hrayleigh_B x]
  have hw_null : dotProduct w (M *ᵥ w) = 0 := by
    have hexp : dotProduct w (M *ᵥ w) = r * dotProduct w w - Q w := by
      simp [M, Q, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub]
    rw [hexp, show dotProduct w w = 1 from hwS]
    dsimp [r]
    ring
  have hMw : M *ᵥ w = 0 := mulVec_eq_zero_of_isSymm_of_quad_nonneg hM_symm hM_nn hw_null
  have hBw : B *ᵥ w = r • w := by
    have hsub : r • w - B *ᵥ w = 0 := by
      simpa [M, sub_mulVec, smul_mulVec, one_mulVec] using hMw
    exact (sub_eq_zero.mp hsub).symm
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have : dotProduct w w = 0 := by simp [h0]
    linarith [show dotProduct w w = 1 from hwS]
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hw_ne
  have hj₀_pos : 0 < w j₀ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj₀_ne)
  have hB_pow_w : ∀ k : ℕ, (B ^ k) *ᵥ w = (r ^ k) • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, hBw, mulVec_smul, ih, smul_smul, mul_comm r (r ^ k),
        ← pow_succ]
  have hw_pos_and_r_pos : (∀ i, 0 < w i) ∧ 0 < r := by
    have hstep : ∀ i : ι, 0 < w i ∧ 0 < r := fun i ↦ by
      obtain ⟨k, hk_pos, hBk_pos⟩ :=
        (Matrix.isIrreducible_iff_exists_pow_pos hB_irr.nonneg).mp hB_irr i j₀
      have hsum_pos : 0 < ((B ^ k) *ᵥ w) i := by
        rw [mulVec, dotProduct]
        have hterm : 0 < (B ^ k) i j₀ * w j₀ := mul_pos hBk_pos hj₀_pos
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun l _ ↦ mul_nonneg (pow_apply_nonneg hB_irr.nonneg k i l) (abs_nonneg _))
          (Finset.mem_univ j₀))
      rw [hB_pow_w k, Pi.smul_apply, smul_eq_mul] at hsum_pos
      have hwi : 0 < w i := by
        by_contra hle
        have hwi0 : w i = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
        simp [hwi0] at hsum_pos
      have hr_nn : 0 ≤ r := Finset.sum_nonneg fun a _ ↦
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hB_irr.nonneg a b) (abs_nonneg _))
      have hr : 0 < r := by
        by_contra hle
        have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr_nn
        rw [hr0, zero_pow hk_pos.ne', zero_mul] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      exact ⟨hwi, hr⟩
    exact ⟨fun i ↦ (hstep i).1, (hstep j₀).2⟩
  let μ : ℝ := c - r
  have hAw : A *ᵥ w = μ • w := by
    have hA_eq : A = c • (1 : Matrix ι ι ℝ) - B := by simp [B]
    rw [hA_eq, sub_mulVec, smul_mulVec, one_mulVec, hBw, sub_smul]
  have hμ_pos : 0 < μ := by
    have hpos := (posDef_iff_dotProduct_mulVec.mp hA.posDef).2 hw_ne
    rw [star_trivial, hAw, dotProduct_smul, smul_eq_mul, show dotProduct w w = 1 from hwS,
      mul_one] at hpos
    exact hpos
  have hrayleigh_A : ∀ x : ι → ℝ, μ * dotProduct x x ≤ dotProduct x (A *ᵥ x) := fun x ↦ by
    have hA_eq : A = c • (1 : Matrix ι ι ℝ) - B := by simp [B]
    have hexp : dotProduct x (A *ᵥ x) = c * dotProduct x x - dotProduct x (B *ᵥ x) := by
      rw [hA_eq]
      simp [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub]
    have hsub : μ * dotProduct x x = c * dotProduct x x - r * dotProduct x x := by
      dsimp [μ]; ring
    linarith [hrayleigh_B x]
  exact ⟨μ, hμ_pos, ⟨w, hw_pos_and_r_pos.1, hAw⟩, hrayleigh_A⟩

/-- Smallest positive eigenvalue `μ > 0` of an irreducible Stieltjes matrix `A`. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) : ℝ :=
  Classical.choose (exists_minEigenvalue_spec hA)

/-- The smallest eigenvalue of an irreducible Stieltjes matrix is strictly positive. -/
theorem minEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) :
    0 < minEigenvalue hA :=
  (Classical.choose_spec (exists_minEigenvalue_spec hA)).1

/-- An irreducible Stieltjes matrix admits a strictly positive eigenvector
for `minEigenvalue hA`. -/
theorem exists_pos_eigenvector_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ A *ᵥ w = minEigenvalue hA • w :=
  (Classical.choose_spec (exists_minEigenvalue_spec hA)).2.1

/-- Variational Rayleigh-quotient lower bound `minEigenvalue hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)`. -/
theorem minEigenvalue_mul_dotProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (x : ι → ℝ) :
    minEigenvalue hA * dotProduct x x ≤ dotProduct x (A *ᵥ x) :=
  (Classical.choose_spec (exists_minEigenvalue_spec hA)).2.2 x

/-! ### 2. Lemma 2.2: Existence and Uniqueness of Positive Solutions -/

private lemma posDef_add_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    (A + s • (1 : Matrix ι ι ℝ)).PosDef := by
  have := Fintype.ofFinite ι
  exact hA.add_posSemidef (PosSemidef.one.smul hs)

private lemma stieltjes_shift_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) {s : ℝ} (hs : 0 ≤ s)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ z) i) :
    ∀ i, 0 ≤ z i := by
  let zNeg : ι → ℝ := fun i ↦ min (z i) 0
  let zPos : ι → ℝ := fun i ↦ max (z i) 0
  have hz_decomp : z = zPos + zNeg := funext fun i ↦ by
    dsimp [zPos, zNeg]
    linarith [min_add_max (z i) 0]
  have h1 : dotProduct zNeg ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ z) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hz i)
  have h2 : 0 ≤ dotProduct zNeg ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ zPos) := by
    unfold dotProduct mulVec
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have horth : zNeg i * zPos i = 0 := by
        dsimp [zNeg, zPos]
        rcases le_total (z i) 0 with hle | hge
        · simp [min_eq_left hle, max_eq_right hle]
        · simp [min_eq_right hge, max_eq_left hge]
      have hzero : zNeg i * ((A + s • (1 : Matrix ι ι ℝ)) i i * zPos i) = 0 := by
        calc zNeg i * ((A + s • (1 : Matrix ι ι ℝ)) i i * zPos i)
            = ((A + s • (1 : Matrix ι ι ℝ)) i i) * (zNeg i * zPos i) := by ring
          _ = 0 := by rw [horth, mul_zero]
      exact hzero.ge
    · have hoff : (A + s • (1 : Matrix ι ι ℝ)) i j ≤ 0 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
          mul_zero, add_zero]
        exact hA.offDiag_nonpos i j hij
      exact mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _)
        (mul_nonpos_of_nonpos_of_nonneg hoff (le_max_right _ _))
  have h3 : dotProduct zNeg ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ zNeg) ≤ 0 := by
    have hlin : dotProduct zNeg ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ z) =
        dotProduct zNeg ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ zPos) +
          dotProduct zNeg ((A + s • (1 : Matrix ι ι ℝ)) *ᵥ zNeg) := by
      rw [hz_decomp, mulVec_add, dotProduct_add]
    linarith
  have hzNeg0 : zNeg = 0 := by
    by_contra hne
    have hpos := (posDef_iff_dotProduct_mulVec.mp (posDef_add_smul_one hA.posDef hs)).2 hne
    rw [star_trivial] at hpos
    linarith
  intro i
  have hi : zNeg i = 0 := congr_fun hzNeg0 i
  dsimp [zNeg] at hi
  exact min_eq_right_iff.mp hi

private lemma monotoneOn_linear_sub_of_contDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Set.Ici 0))
    {U : ℝ} (hU : 0 < U) :
    ∃ L ≥ 0, ∀ c : ℝ, L ≤ c → MonotoneOn (fun t ↦ c * t - g t) (Set.Icc 0 U) := by
  have hg_fderiv : ContinuousOn (fun t ↦ fderivWithin ℝ g (Set.Ici 0) t 1) (Set.Ici 0) :=
    ((hg.fderivWithin (uniqueDiffOn_Ici 0) (m := 0) le_rfl).continuousOn).clm_apply
      continuousOn_const
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hU.le)
    (hg_fderiv.mono Set.Icc_subset_Ici_self)
  let L : ℝ := max 0 (fderivWithin ℝ g (Set.Ici 0) t₀ 1)
  refine ⟨L, le_max_left _ _, fun c hc ↦ ?_⟩
  have hdiff_Ioi : DifferentiableOn ℝ g (Set.Ioi 0) :=
    (hg.mono Set.Ioi_subset_Ici_self).differentiableOn one_ne_zero
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 U) ?_ ?_ ?_
  · exact (continuousOn_const.mul continuousOn_id).sub
      (hg.continuousOn.mono Set.Icc_subset_Ici_self)
  · rw [interior_Icc]
    exact (differentiableOn_const c |>.mul differentiableOn_id).sub
      (hdiff_Ioi.mono Set.Ioo_subset_Ioi_self)
  · rw [interior_Icc]
    intro t ht
    have hderiv_sub : deriv (fun x ↦ c * x - g x) t = c - deriv g t := by
      have hg_diff : DifferentiableAt ℝ g t := hdiff_Ioi.differentiableAt (Ioi_mem_nhds ht.1)
      rw [deriv_fun_sub (by fun_prop) hg_diff,
        deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rw [hderiv_sub]
    have hderiv_eq : deriv g t = fderivWithin ℝ g (Set.Ici 0) t 1 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht.1), derivWithin]
    have hle_L : deriv g t ≤ L := by
      rw [hderiv_eq]
      exact (ht₀_max ⟨ht.1.le, ht.2.le⟩).trans (le_max_right _ _)
    linarith

/-- Extremal-ratio comparison helper for an irreducible Stieltjes matrix `A`:
if `u, v > 0` and `(A *ᵥ (α • u - v)) i₁ > 0` whenever `v ≤ α • u` with `v i₁ = α * u i₁`
(`α > 1`), then `v ≤ u` componentwise. -/
private lemma stieltjes_le_of_extremal_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) {u v : ι → ℝ}
    (hu_pos : ∀ i, 0 < u i)
    (hcontra : ∀ (α : ℝ) (i₁ : ι), 1 < α → v i₁ = α * u i₁ →
      0 < α * (A *ᵥ u) i₁ - (A *ᵥ v) i₁) :
    ∀ i, v i ≤ u i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  let α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i / u i)
  obtain ⟨i₁, _, hi₁_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ v i / u i)
  have hα_gt_one : 1 < α := lt_of_lt_of_le ((one_lt_div (hu_pos i₀)).mpr hi₀)
    (Finset.le_sup' (fun i ↦ v i / u i) (Finset.mem_univ i₀))
  have hvi₁ : v i₁ = α * u i₁ := by
    have hu1_ne : u i₁ ≠ 0 := (hu_pos i₁).ne'
    have hα_def : α = v i₁ / u i₁ := hi₁_eq
    rw [hα_def]
    field_simp
  have hv_le_αu : ∀ j : ι, v j ≤ α * u j := fun j ↦
    (div_le_iff₀ (hu_pos j)).mp (Finset.le_sup' (fun i ↦ v i / u i) (Finset.mem_univ j))
  let z : ι → ℝ := α • u - v
  have hz_nn : ∀ j, 0 ≤ z j := fun j ↦ by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hv_le_αu j]
  have hzi₁ : z i₁ = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi₁, sub_self]
  have hAz_le : (A *ᵥ z) i₁ ≤ 0 := by
    rw [mulVec, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hij : i₁ = j
    · subst hij; simp [hzi₁]
    · exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos i₁ j hij) (hz_nn j)
  have hAz_gt : 0 < (A *ᵥ z) i₁ := by
    dsimp [z]
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hcontra α i₁ hα_gt_one hvi₁
  linarith

/-- **Lemma 2.2 (Existence)**: for an irreducible Stieltjes matrix `A` with smallest eigenvalue
`μ = minEigenvalue hA`, any `λ > μ`, and `C¹` functions `f_i : [0, ∞) → [0, ∞)` satisfying
`lim_{t → 0⁺} f_i(t)/t = 0` and `lim_{t → ∞} f_i(t)/t = ∞`, the nonlinear eigenvalue problem
`A *ᵥ x + F(x) = λ • x` admits a strictly positive solution `x`. -/
theorem exists_pos_solution_stieltjes {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A)
    {lam : ℝ} (hlam : minEigenvalue hA < lam)
    {f : ι → ℝ → ℝ}
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x + (fun i ↦ f i (x i)) = lam • x := by
  let μ : ℝ := minEigenvalue hA
  have hμ_pos : 0 < μ := minEigenvalue_pos hA
  have hdiff_pos : 0 < lam - μ := sub_pos.mpr hlam
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_eigenvector_minEigenvalue hA
  have hdelta_zero : ∀ i : ι, ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, f i t ≤ (lam - μ) * t := fun i ↦ by
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f i t / t < lam - μ :=
      (hf_zero i) (Iio_mem_nhds hdiff_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hdiv : f i t / t < lam - μ :=
      hδ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2) ht.1
    exact (div_le_iff₀ ht.1).mp hdiv.le
  choose δ hδ_pos hδ_le using hdelta_zero
  let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwMax_pos : 0 < wMax := lt_of_lt_of_le (hw_pos (Classical.arbitrary ι))
    (Finset.le_sup' w (Finset.mem_univ _))
  let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδMin_pos : 0 < δMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
  let eps : ℝ := δMin / (2 * wMax)
  have heps_pos : 0 < eps := by positivity
  have heps_sub : ∀ i, f i (eps * w i) ≤ (lam - μ) * (eps * w i) := fun i ↦ by
    have ht_pos : 0 < eps * w i := mul_pos heps_pos (hw_pos i)
    have hwi_le : w i ≤ wMax := Finset.le_sup' w (Finset.mem_univ i)
    have hδ_le_i : δMin ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    have ht_lt : eps * w i < δ i := by
      have h1 : eps * w i ≤ (δMin / (2 * wMax)) * wMax :=
        mul_le_mul_of_nonneg_left hwi_le heps_pos.le
      have hwMax_ne : wMax ≠ 0 := hwMax_pos.ne'
      have h2 : (δMin / (2 * wMax)) * wMax = δMin / 2 := by field_simp
      linarith
    have hstep := hδ_le i (eps * w i) ⟨ht_pos, ht_lt⟩
    have hnonneg : 0 ≤ (lam - μ) * (eps * w i) :=
      (hf_nonneg i (eps * w i) ht_pos.le).trans hstep
    exact le_of_eq_of_le rfl hstep
  have hR_top : ∀ i : ι, ∃ R > 0, ∀ t ≥ R, (lam - μ) * t ≤ f i t := fun i ↦ by
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      ((hf_top i).eventually (Filter.eventually_ge_atTop (lam - μ)))
    refine ⟨max R₀ 1, by positivity, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right R₀ 1]
    exact (le_div_iff₀ ht0).mp (hR₀ t ((le_max_left R₀ 1).trans ht))
  choose R hR_pos hR_ge using hR_top
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hw_pos i
  let RMax : ℝ := Finset.univ.sup' Finset.univ_nonempty R
  have hRMax_pos : 0 < RMax := lt_of_lt_of_le (hR_pos (Classical.arbitrary ι))
    (Finset.le_sup' R (Finset.mem_univ _))
  let M : ℝ := max eps (RMax / wMin)
  have hM_ge_eps : eps ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le heps_pos hM_ge_eps
  have hM_sup : ∀ i, (lam - μ) * (M * w i) ≤ f i (M * w i) := fun i ↦ by
    have hwi_ge : wMin ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
    have hRi_le : R i ≤ RMax := Finset.le_sup' R (Finset.mem_univ i)
    have hM_ge : RMax / wMin ≤ M := le_max_right _ _
    have ht_ge : R i ≤ M * w i := by
      have h1 : (RMax / wMin) * wMin ≤ M * w i :=
        mul_le_mul hM_ge hwi_ge hwMin_pos.le hM_pos.le
      have hwMin_ne : wMin ≠ 0 := hwMin_pos.ne'
      have h2 : (RMax / wMin) * wMin = RMax := by field_simp
      linarith
    exact hR_ge i (M * w i) ht_ge
  let U : ℝ := M * wMax
  have hU_pos : 0 < U := mul_pos hM_pos hwMax_pos
  choose L hL_nn hL_mono using fun i ↦ monotoneOn_linear_sub_of_contDiffOn (hf_c1 i) hU_pos
  let s : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hs_nn : 0 ≤ s := le_trans (hL_nn (Classical.arbitrary ι))
    (Finset.le_sup' L (Finset.mem_univ _))
  have hg_mono : ∀ i : ι, MonotoneOn (fun t ↦ (lam + s) * t - f i t) (Set.Icc 0 U) := fun i ↦ by
    have hLi : L i ≤ s := Finset.le_sup' L (Finset.mem_univ i)
    exact hL_mono i (lam + s) (by linarith [show μ < lam from hlam])
  let As : Matrix ι ι ℝ := A + s • (1 : Matrix ι ι ℝ)
  have hAs_unit : IsUnit As.det :=
    (Matrix.isUnit_iff_isUnit_det As).mp (posDef_add_smul_one hA.posDef hs_nn).isUnit
  let T : (ι → ℝ) → (ι → ℝ) := fun x ↦ As⁻¹ *ᵥ ((lam + s) • x - fun i ↦ f i (x i))
  have hAs_mul_T : ∀ x, As *ᵥ T x = (lam + s) • x - fun i ↦ f i (x i) := fun x ↦ by
    dsimp [T]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hAs_unit, one_mulVec]
  have hT_mono : ∀ x y : ι → ℝ,
      (∀ i, 0 ≤ x i) → (∀ i, y i ≤ U) → (∀ i, x i ≤ y i) → ∀ i, T x i ≤ T y i := by
    intro x y hx0 hyU hxy
    have hdiff : ∀ i, 0 ≤ (As *ᵥ (T y - T x)) i := fun i ↦ by
      rw [mulVec_sub, hAs_mul_T, hAs_mul_T, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linarith [hg_mono i ⟨hx0 i, (hxy i).trans (hyU i)⟩ ⟨(hx0 i).trans (hxy i), hyU i⟩ (hxy i)]
    intro i
    have hnn := stieltjes_shift_inv_nonneg hA hs_nn hdiff i
    rw [Pi.sub_apply] at hnn
    linarith
  let x₀ : ι → ℝ := eps • w
  let y₀ : ι → ℝ := M • w
  have hx₀_le_y₀ : ∀ i, x₀ i ≤ y₀ i := fun i ↦
    mul_le_mul_of_nonneg_right hM_ge_eps (hw_pos i).le
  have hy₀_le_U : ∀ i, y₀ i ≤ U := fun i ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ i)) hM_pos.le
  have hx₀_le_Tx₀ : ∀ i, x₀ i ≤ T x₀ i := by
    have hdiff : ∀ i, 0 ≤ (As *ᵥ (T x₀ - x₀)) i := fun i ↦ by
      rw [mulVec_sub, hAs_mul_T]
      have hAs_x₀ : As *ᵥ x₀ = (μ + s) • x₀ := by
        ext j
        have hj := congr_fun hw_eig j
        simp only [As, x₀, add_mulVec, mulVec_smul, smul_mulVec, one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj]
        ring
      rw [hAs_x₀]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x₀]
      linarith [heps_sub i]
    intro i
    have hnn := stieltjes_shift_inv_nonneg hA hs_nn hdiff i
    rw [Pi.sub_apply] at hnn
    linarith
  have hTy₀_le_y₀ : ∀ i, T y₀ i ≤ y₀ i := by
    have hdiff : ∀ i, 0 ≤ (As *ᵥ (y₀ - T y₀)) i := fun i ↦ by
      rw [mulVec_sub, hAs_mul_T]
      have hAs_y₀ : As *ᵥ y₀ = (μ + s) • y₀ := by
        ext j
        have hj := congr_fun hw_eig j
        simp only [As, y₀, add_mulVec, mulVec_smul, smul_mulVec, one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj]
        ring
      rw [hAs_y₀]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, y₀]
      linarith [hM_sup i]
    intro i
    have hnn := stieltjes_shift_inv_nonneg hA hs_nn hdiff i
    rw [Pi.sub_apply] at hnn
    linarith
  let seq : ℕ → (ι → ℝ) := Nat.rec x₀ (fun _ prev ↦ T prev)
  have hseq_bounds : ∀ k : ℕ,
      (∀ i, x₀ i ≤ seq k i) ∧ (∀ i, seq k i ≤ seq (k + 1) i) ∧ (∀ i, seq k i ≤ y₀ i) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ ↦ le_rfl, hx₀_le_Tx₀, hx₀_le_y₀⟩
    | succ k ih =>
      obtain ⟨hk_lo, hk_step, hk_hi⟩ := ih
      have hk_nn : ∀ i, 0 ≤ seq k i := fun i ↦
        le_trans (mul_nonneg heps_pos.le (hw_pos i).le) (hk_lo i)
      have hk1_nn : ∀ i, 0 ≤ seq (k + 1) i := fun i ↦ (hk_nn i).trans (hk_step i)
      have hk_le_U : ∀ i, seq k i ≤ U := fun i ↦ (hk_hi i).trans (hy₀_le_U i)
      have hk1_hi : ∀ i, seq (k + 1) i ≤ y₀ i := fun i ↦
        (hT_mono (seq k) y₀ hk_nn hy₀_le_U hk_hi i).trans (hTy₀_le_y₀ i)
      have hk1_le_U : ∀ i, seq (k + 1) i ≤ U := fun i ↦ (hk1_hi i).trans (hy₀_le_U i)
      exact ⟨fun i ↦ (hk_lo i).trans (hk_step i),
        fun i ↦ hT_mono (seq k) (seq (k + 1)) hk_nn hk1_le_U hk_step i, hk1_hi⟩
  let xLim : ι → ℝ := fun i ↦ ⨆ k : ℕ, seq k i
  have hxLim_tendsto : Filter.Tendsto seq Filter.atTop (nhds xLim) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ (hseq_bounds k).2.1 i)
      ⟨y₀ i, Set.forall_mem_range.mpr fun k ↦ (hseq_bounds k).2.2 i⟩
  have hxLim_pos : ∀ i, 0 < xLim i := fun i ↦
    lt_of_lt_of_le (mul_pos heps_pos (hw_pos i))
      (le_ciSup ⟨y₀ i, Set.forall_mem_range.mpr fun k ↦ (hseq_bounds k).2.2 i⟩ 0)
  have hT_cont : ContinuousOn T {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
    have hf_cont : ContinuousOn (fun x : ι → ℝ ↦ fun i ↦ f i (x i)) {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
      rw [continuousOn_pi]
      intro i
      exact (hf_c1 i).continuousOn.comp (continuous_apply i).continuousOn fun x hx ↦ hx i
    have hmulVec_cont : Continuous (fun v : ι → ℝ ↦ As⁻¹ *ᵥ v) := by
      unfold mulVec dotProduct
      fun_prop
    exact hmulVec_cont.comp_continuousOn
      (((continuous_const (y := lam + s)).smul continuous_id).continuousOn.sub hf_cont)
  have hTxLim : T xLim = xLim := tendsto_nhds_unique
    ((hT_cont xLim fun i ↦ (hxLim_pos i).le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxLim_tendsto
        (Filter.Eventually.of_forall fun k i ↦
          (mul_nonneg heps_pos.le (hw_pos i).le).trans ((hseq_bounds k).1 i))))
    (hxLim_tendsto.comp (tendsto_add_atTop_nat 1))
  refine ⟨xLim, hxLim_pos, ?_⟩
  have hAs_eq := hAs_mul_T xLim
  rw [hTxLim] at hAs_eq
  ext i
  have hi := congr_fun hAs_eq i
  dsimp [As] at hi
  rw [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- **Lemma 2.2 (Uniqueness)**: if in addition `t ↦ f_i(t) / t` is strictly increasing on `(0, ∞)`
for every `i`, then the positive solution of `A *ᵥ x + F(x) = λ • x` is unique. -/
theorem unique_pos_solution_stieltjes {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (lam : ℝ)
    {f : ι → ℝ → ℝ}
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t)
    {x y : ι → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eq : A *ᵥ x + (fun i ↦ f i (x i)) = lam • x)
    (hy_pos : ∀ i, 0 < y i) (hy_eq : A *ᵥ y + (fun i ↦ f i (y i)) = lam • y) :
    x = y := by
  have hle_both : ∀ u v : ι → ℝ,
      (∀ i, 0 < u i) → A *ᵥ u + (fun i ↦ f i (u i)) = lam • u →
      A *ᵥ v + (fun i ↦ f i (v i)) = lam • v →
      ∀ i, v i ≤ u i := by
    intro u v hu_pos hu_eq hv_eq
    refine stieltjes_le_of_extremal_ratio hA hu_pos fun α i₁ hα hvi₁ ↦ ?_
    have hAu : (A *ᵥ u) i₁ = lam * u i₁ - f i₁ (u i₁) := by
      have h := congr_fun hu_eq i₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hAv : (A *ᵥ v) i₁ = lam * v i₁ - f i₁ (v i₁) := by
      have h := congr_fun hv_eq i₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have heq : α * (A *ᵥ u) i₁ - (A *ᵥ v) i₁ = f i₁ (α * u i₁) - α * f i₁ (u i₁) := by
      rw [hAu, hAv, hvi₁]
      ring
    rw [heq]
    have hu1_pos : 0 < u i₁ := hu_pos i₁
    have hdiv_lt := hmono i₁ (u i₁) (α * u i₁) hu1_pos (by nlinarith)
    have hmul_lt := (div_lt_div_iff₀ hu1_pos (mul_pos (by linarith) hu1_pos)).mp hdiv_lt
    nlinarith
  ext i
  exact le_antisymm (hle_both y x hy_pos hy_eq hx_eq i) (hle_both x y hx_pos hx_eq hy_eq i)

/-! ### 3. Lemma 2.3: Monotonicity, Continuity, and Asymptotics in `λ` -/

/-- The unique positive solution `x(λ)` of `A *ᵥ x + F(x) = λ • x` for `λ > minEigenvalue hA`
(and `0` for `λ ≤ minEigenvalue hA`). -/
noncomputable def posSolution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (lam : ℝ) : ι → ℝ :=
  if hlam : minEigenvalue hA < lam then
    Classical.choose (exists_pos_solution_stieltjes hA hlam hf_c1 hf_nonneg hf_zero hf_top)
  else 0

theorem posSolution_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    {lam : ℝ} (hlam : minEigenvalue hA < lam) (i : ι) :
    0 < posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam i := by
  simp only [posSolution]
  split_ifs
  exact (Classical.choose_spec
    (exists_pos_solution_stieltjes hA hlam hf_c1 hf_nonneg hf_zero hf_top)).1 i

theorem posSolution_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    {lam : ℝ} (hlam : minEigenvalue hA < lam) :
    A *ᵥ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam +
      (fun i ↦ f i (posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam i)) =
      lam • posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam := by
  simp only [posSolution]
  split_ifs
  exact (Classical.choose_spec
    (exists_pos_solution_stieltjes hA hlam hf_c1 hf_nonneg hf_zero hf_top)).2

/-- **Lemma 2.3(i)**: for `minEigenvalue hA < λ₁ < λ₂`, the positive solution is strictly
increasing componentwise: `x(λ₁) i < x(λ₂) i` for every `i`. -/
theorem posSolution_strictMono {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t)
    {lam₁ lam₂ : ℝ} (hlam₁ : minEigenvalue hA < lam₁) (hlam₁₂ : lam₁ < lam₂) (i : ι) :
    posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam₁ i <
      posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam₂ i := by
  have hlam₂ : minEigenvalue hA < lam₂ := hlam₁.trans hlam₁₂
  let x := posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam₁
  let y := posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam₂
  have hx_pos : ∀ j, 0 < x j := posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam₁
  have hy_pos : ∀ j, 0 < y j := posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam₂
  have hx_eq : A *ᵥ x + (fun j ↦ f j (x j)) = lam₁ • x :=
    posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam₁
  have hy_eq : A *ᵥ y + (fun j ↦ f j (y j)) = lam₂ • y :=
    posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam₂
  have hx_le_y : ∀ j, x j ≤ y j := by
    refine stieltjes_le_of_extremal_ratio hA hy_pos fun α i₁ hα hxi₁ ↦ ?_
    have hAx : (A *ᵥ x) i₁ = lam₁ * x i₁ - f i₁ (x i₁) := by
      have h := congr_fun hx_eq i₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hAy : (A *ᵥ y) i₁ = lam₂ * y i₁ - f i₁ (y i₁) := by
      have h := congr_fun hy_eq i₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have heq : α * (A *ᵥ y) i₁ - (A *ᵥ x) i₁ =
        (lam₂ - lam₁) * x i₁ + (f i₁ (α * y i₁) - α * f i₁ (y i₁)) := by
      rw [hAx, hAy, hxi₁]
      ring
    rw [heq]
    have hy1_pos : 0 < y i₁ := hy_pos i₁
    have hdiv_lt := hmono i₁ (y i₁) (α * y i₁) hy1_pos (by nlinarith)
    have hmul_lt := (div_lt_div_iff₀ hy1_pos (mul_pos (by linarith) hy1_pos)).mp hdiv_lt
    have hterm1 : 0 < (lam₂ - lam₁) * x i₁ := mul_pos (sub_pos.mpr hlam₁₂) (hx_pos i₁)
    nlinarith
  by_contra hnot_lt
  have hxy_eq : x i = y i := le_antisymm (hx_le_y i) (not_lt.mp hnot_lt)
  have hAx_i : (A *ᵥ x) i = lam₁ * x i - f i (x i) := by
    have h := congr_fun hx_eq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  have hAy_i : (A *ᵥ y) i = lam₂ * y i - f i (y i) := by
    have h := congr_fun hy_eq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  have hAu_le : (A *ᵥ (y - x)) i ≤ 0 := by
    rw [mulVec, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hxy_eq]
    · exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos i j hij)
        (sub_nonneg.mpr (hx_le_y j))
  have hAu_gt : 0 < (A *ᵥ (y - x)) i := by
    rw [mulVec_sub, Pi.sub_apply, hAy_i, hAx_i, hxy_eq]
    have hpos : 0 < (lam₂ - lam₁) * y i := mul_pos (sub_pos.mpr hlam₁₂) (hy_pos i)
    linarith
  linarith

private lemma posSolution_monotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t) (i : ι) :
    MonotoneOn (fun lam ↦ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam i)
      (Set.Ioi (minEigenvalue hA)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (posSolution_strictMono hA f hf_c1 hf_nonneg hf_zero hf_top hmono hlam₁ hlt i).le

private lemma posSolution_eq_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t)
    {l : ℕ → ℝ} (hl_gt : ∀ k : ℕ, minEigenvalue hA < l k)
    {lam₀ : ℝ} (hlam₀ : minEigenvalue hA < lam₀)
    (hl_lim : Filter.Tendsto l Filter.atTop (nhds lam₀))
    {y : ι → ℝ} (hy_pos : ∀ j, 0 < y j)
    (hy_lim : Filter.Tendsto (fun k ↦ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k))
      Filter.atTop (nhds y)) :
    y = posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam₀ := by
  have hA_cont : Continuous (fun v : ι → ℝ ↦ A *ᵥ v) := by
    unfold mulVec dotProduct
    fun_prop
  have hf_cont : ContinuousOn (fun v : ι → ℝ ↦ fun j ↦ f j (v j)) {v : ι → ℝ | ∀ j, 0 ≤ v j} := by
    rw [continuousOn_pi]
    intro j
    exact (hf_c1 j).continuousOn.comp (continuous_apply j).continuousOn fun v hv ↦ hv j
  have hlhs : Filter.Tendsto
      (fun k ↦ A *ᵥ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k) +
        fun j ↦ f j (posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k) j))
      Filter.atTop (nhds (A *ᵥ y + fun j ↦ f j (y j))) := by
    refine (hA_cont.continuousAt.tendsto.comp hy_lim).add ?_
    exact (hf_cont y fun j ↦ (hy_pos j).le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Filter.Eventually.of_forall fun k j ↦
          (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top (hl_gt k) j).le))
  have hrhs : Filter.Tendsto
      (fun k ↦ l k • posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k))
      Filter.atTop (nhds (lam₀ • y)) := hl_lim.smul hy_lim
  have heq_seq :
      (fun k ↦ A *ᵥ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k) +
        fun j ↦ f j (posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k) j)) =
      fun k ↦ l k • posSolution hA f hf_c1 hf_nonneg hf_zero hf_top (l k) :=
    funext fun k ↦ posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top (hl_gt k)
  rw [heq_seq] at hlhs
  exact unique_pos_solution_stieltjes hA lam₀ hmono hy_pos (tendsto_nhds_unique hlhs hrhs)
    (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam₀)
    (posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam₀)

/-- **Lemma 2.3(ii)**: `lam ↦ posSolution ... lam` is continuous on `(minEigenvalue hA, ∞)`. -/
theorem continuousOn_posSolution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t) :
    ContinuousOn (posSolution hA f hf_c1 hf_nonneg hf_zero hf_top)
      (Set.Ioi (minEigenvalue hA)) := by
  let x := posSolution hA f hf_c1 hf_nonneg hf_zero hf_top
  let μ := minEigenvalue hA
  have hmono_x := posSolution_monotoneOn hA f hf_c1 hf_nonneg hf_zero hf_top hmono
  rw [continuousOn_pi]
  intro i lam₀ hlam₀
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  have hright_lim : Filter.Tendsto (fun k : ℕ ↦ x (lam₀ + 1 / ((k : ℝ) + 1)))
      Filter.atTop (nhds (x lam₀)) := by
    let l : ℕ → ℝ := fun k ↦ lam₀ + 1 / ((k : ℝ) + 1)
    have hl_gt : ∀ k : ℕ, μ < l k := fun k ↦ by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [show μ < lam₀ from hlam₀]
    let y : ι → ℝ := fun j ↦ ⨅ k : ℕ, x (l k) j
    have hy_tendsto : Filter.Tendsto (fun k ↦ x (l k)) Filter.atTop (nhds y) :=
      tendsto_pi_nhds.mpr fun j ↦ tendsto_atTop_ciInf
        (fun a b hab ↦ hmono_x j (hl_gt b) (hl_gt a) (by
          dsimp [l]
          have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
          have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
          linarith [one_div_le_one_div_of_le hpos hle]))
        ⟨x lam₀ j, Set.forall_mem_range.mpr fun k ↦
          hmono_x j hlam₀ (hl_gt k)
            (by dsimp [l]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
    have hy_pos : ∀ j : ι, 0 < y j := fun j ↦ lt_of_lt_of_le
      (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam₀ j)
      (le_ciInf fun k ↦ hmono_x j hlam₀ (hl_gt k)
        (by dsimp [l]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
    have hl_lim : Filter.Tendsto l Filter.atTop (nhds lam₀) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [l] using tendsto_const_nhds.add h0
    have hy_uniq := posSolution_eq_of_tendsto hA f hf_c1 hf_nonneg hf_zero hf_top hmono
      hl_gt hlam₀ hl_lim hy_pos hy_tendsto
    simpa [l, hy_uniq] using hy_tendsto
  have hleft_lim : Filter.Tendsto (fun k : ℕ ↦ x (lam₀ - (lam₀ - μ) / ((k : ℝ) + 2)))
      Filter.atTop (nhds (x lam₀)) := by
    let l : ℕ → ℝ := fun k ↦ lam₀ - (lam₀ - μ) / ((k : ℝ) + 2)
    have hdiff_pos : 0 < lam₀ - μ := sub_pos.mpr hlam₀
    have hl_gt : ∀ k : ℕ, μ < l k := fun k ↦ by
      dsimp [l]
      have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by
        linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      linarith [div_lt_self hdiff_pos hgt1]
    have hl_lt : ∀ k : ℕ, l k < lam₀ := fun k ↦ by
      dsimp [l]
      have : 0 < (lam₀ - μ) / ((k : ℝ) + 2) := by positivity
      linarith
    let y : ι → ℝ := fun j ↦ ⨆ k : ℕ, x (l k) j
    have hy_tendsto : Filter.Tendsto (fun k ↦ x (l k)) Filter.atTop (nhds y) :=
      tendsto_pi_nhds.mpr fun j ↦ tendsto_atTop_ciSup
        (fun a b hab ↦ hmono_x j (hl_gt a) (hl_gt b) (by
          dsimp [l]
          have hpos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
          have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
          linarith [div_le_div_of_nonneg_left hdiff_pos.le hpos hle]))
        ⟨x lam₀ j, Set.forall_mem_range.mpr fun k ↦ hmono_x j (hl_gt k) hlam₀ (hl_lt k).le⟩
    have hy_pos : ∀ j : ι, 0 < y j := fun j ↦ lt_of_lt_of_le
      (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top (hl_gt 0) j)
      (le_ciSup
        ⟨x lam₀ j, Set.forall_mem_range.mpr fun k ↦ hmono_x j (hl_gt k) hlam₀ (hl_lt k).le⟩ 0)
    have hl_lim : Filter.Tendsto l Filter.atTop (nhds lam₀) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp [Function.comp_def]
          push_cast
          ring
      have hmul : Filter.Tendsto (fun k : ℕ ↦ (lam₀ - μ) * ((1 : ℝ) / ((k : ℝ) + 2)))
          Filter.atTop (nhds ((lam₀ - μ) * 0)) := tendsto_const_nhds.mul h0
      rw [mul_zero] at hmul
      have hsub := tendsto_const_nhds (x := lam₀).sub hmul
      rw [sub_zero] at hsub
      exact hsub.congr fun k ↦ by dsimp [l]; ring
    have hy_uniq := posSolution_eq_of_tendsto hA f hf_c1 hf_nonneg hf_zero hf_top hmono
      hl_gt hlam₀ hl_lim hy_pos hy_tendsto
    simpa [l, hy_uniq] using hy_tendsto
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_pi_nhds.mp hright_lim) i) (Metric.ball_mem_nhds _ heps))
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp
    (((tendsto_pi_nhds.mp hleft_lim) i) (Metric.ball_mem_nhds _ heps))
  have hdiff_pos : 0 < lam₀ - μ := sub_pos.mpr hlam₀
  let δ : ℝ := min (1 / ((k₁ : ℝ) + 1)) ((lam₀ - μ) / ((k₂ : ℝ) + 2))
  refine ⟨δ, by positivity, fun lam hlam_mem hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlam_lo : lam₀ - (lam₀ - μ) / ((k₂ : ℝ) + 2) ≤ lam := by
    linarith [min_le_right (1 / ((k₁ : ℝ) + 1)) ((lam₀ - μ) / ((k₂ : ℝ) + 2)), (abs_lt.mp hdist).1]
  have hlam_hi : lam ≤ lam₀ + 1 / ((k₁ : ℝ) + 1) := by
    linarith [min_le_left (1 / ((k₁ : ℝ) + 1)) ((lam₀ - μ) / ((k₂ : ℝ) + 2)), (abs_lt.mp hdist).2]
  have hlo_gt : μ < lam₀ - (lam₀ - μ) / ((k₂ : ℝ) + 2) := by
    have hgt1 : (1 : ℝ) < (k₂ : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (k₂ : ℝ) from Nat.cast_nonneg k₂]
    linarith [div_lt_self hdiff_pos hgt1]
  have hhi_gt : μ < lam₀ + 1 / ((k₁ : ℝ) + 1) := by
    have : (0 : ℝ) < 1 / ((k₁ : ℝ) + 1) := by positivity
    linarith [show μ < lam₀ from hlam₀]
  have hx_lo : x (lam₀ - (lam₀ - μ) / ((k₂ : ℝ) + 2)) i ≤ x lam i :=
    hmono_x i hlo_gt hlam_mem hlam_lo
  have hx_hi : x lam i ≤ x (lam₀ + 1 / ((k₁ : ℝ) + 1)) i :=
    hmono_x i hlam_mem hhi_gt hlam_hi
  simp only [one_div] at hx_hi
  have hb1 := abs_lt.mp (by simpa [Real.dist_eq] using hk₂ k₂ le_rfl)
  have hb2 := abs_lt.mp (by simpa [Real.dist_eq] using hk₁ k₁ le_rfl)
  change |x lam i - x lam₀ i| < eps
  rw [abs_lt]
  constructor <;> linarith

/-- **Lemma 2.3(iii)**: every coordinate `x_i(λ)` diverges to `+∞` as `λ → +∞`. -/
theorem tendsto_posSolution_atTop {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t) (i : ι) :
    Filter.Tendsto (fun lam ↦ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam i)
      Filter.atTop Filter.atTop := by
  let x := posSolution hA f hf_c1 hf_nonneg hf_zero hf_top
  let μ := minEigenvalue hA
  have hμ_pos : 0 < μ := minEigenvalue_pos hA
  have hmono_x := posSolution_monotoneOn hA f hf_c1 hf_nonneg hf_zero hf_top hmono
  have hsum_top : Filter.Tendsto (fun lam ↦ ∑ j : ι, x lam j) Filter.atTop Filter.atTop := by
    by_contra hnot
    have hmono_S : MonotoneOn (fun lam ↦ ∑ j : ι, x lam j) (Set.Ioi μ) := fun a ha b hb hab ↦
      Finset.sum_le_sum fun j _ ↦ hmono_x j ha hb hab
    have hbdd : ∃ M > 0, ∀ lam > μ, ∑ j : ι, x lam j ≤ M := by
      by_contra hnb
      push Not at hnb
      apply hnot
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨lam₀, hlam₀_gt, hlam₀_B⟩ := hnb (max B 1) (by positivity)
      rw [Filter.eventually_atTop]
      refine ⟨lam₀, fun lam hlam ↦ ?_⟩
      exact (le_max_left B 1).trans
        (hlam₀_B.le.trans (hmono_S hlam₀_gt (hlam₀_gt.trans_le hlam) hlam))
    obtain ⟨M, hM_pos, hM⟩ := hbdd
    have hx_le_M : ∀ (j : ι) {lam : ℝ}, μ < lam → x lam j ≤ M := fun j {lam} hlam ↦
      (Finset.single_le_sum
        (fun k _ ↦ (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam k).le)
        (Finset.mem_univ j)).trans (hM lam hlam)
    have hex_C : ∀ j : ι, ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) M, f j t ≤ C := fun j ↦ by
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hM_pos.le)
        ((hf_c1 j).continuousOn.mono Set.Icc_subset_Ici_self)
      exact ⟨max 0 (f j t₀), le_max_left _ _, fun t ht ↦ (ht₀ ht).trans (le_max_right _ _)⟩
    choose C _ hC_le using hex_C
    let S₁ : ℝ := ∑ j : ι, x (μ + 1) j
    have hS₁_pos : 0 < S₁ := Finset.sum_pos
      (fun j _ ↦ posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top (by linarith) j)
      Finset.univ_nonempty
    let K : ℝ := ∑ j : ι, ((∑ k : ι, |A j k| * M) + C j)
    let lamTest : ℝ := max (μ + 1) ((K + 1) / S₁)
    have hlam_gt : μ < lamTest := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hlhs : lamTest * S₁ ≤ ∑ j : ι, lamTest * x lamTest j := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmono_S (lt_add_one μ) hlam_gt (le_max_left _ _))
        (hμ_pos.trans hlam_gt).le
    have hrhs : ∑ j : ι, lamTest * x lamTest j ≤ K := by
      have heq := posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := congr_fun heq j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hj
      have hAx : ∑ k : ι, A j k * x lamTest k ≤ ∑ k : ι, |A j k| * M := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc A j k * x lamTest k ≤ |A j k| * |x lamTest k| := by rw [← abs_mul]; exact le_abs_self _
          _ = |A j k| * x lamTest k := by
              rw [abs_of_pos (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt k)]
          _ ≤ |A j k| * M := mul_le_mul_of_nonneg_left (hx_le_M k hlam_gt) (abs_nonneg _)
      have hfx : f j (x lamTest j) ≤ C j := hC_le j _
        ⟨(posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt j).le, hx_le_M j hlam_gt⟩
      linarith
    have hK_lt : K < lamTest * S₁ := by
      have h2 := (div_le_iff₀ hS₁_pos).mp (le_max_right (μ + 1) ((K + 1) / S₁))
      linarith
    linarith
  have h_exists_top : ∃ j₀ : ι, Filter.Tendsto (fun lam ↦ x lam j₀) Filter.atTop Filter.atTop := by
    by_contra hnone
    push Not at hnone
    have hbdd_all : ∀ j : ι, ∃ Mj > 0, ∀ lam > μ, x lam j ≤ Mj := fun j ↦ by
      by_contra hnb
      push Not at hnb
      apply hnone j
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨lam₀, hlam₀_gt, hlam₀_B⟩ := hnb (max B 1) (by positivity)
      rw [Filter.eventually_atTop]
      exact ⟨lam₀, fun lam hlam ↦ (le_max_left B 1).trans
        (hlam₀_B.le.trans (hmono_x j hlam₀_gt (hlam₀_gt.trans_le hlam) hlam))⟩
    choose M _ hM_le using hbdd_all
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
      (hsum_top.eventually (Filter.eventually_ge_atTop ((∑ j : ι, M j) + 1)))
    let lamTest : ℝ := max L₀ (μ + 1)
    have hge := hL₀ lamTest (le_max_left _ _)
    have hle : ∑ j : ι, x lamTest j ≤ ∑ j : ι, M j :=
      Finset.sum_le_sum fun j _ ↦ hM_le j lamTest (by linarith [le_max_right L₀ (μ + 1)])
    linarith
  obtain ⟨j₀, hj₀_top⟩ := h_exists_top
  obtain ⟨c, _, hB_irr⟩ := hA.exists_shift_isIrreducible
  let B : Matrix ι ι ℝ := c • (1 : Matrix ι ι ℝ) - A
  have hstep : ∀ u v : ι, 0 < B u v →
      Filter.Tendsto (fun lam ↦ x lam v) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun lam ↦ x lam u) Filter.atTop Filter.atTop := by
    intro u v huv hv_top
    by_cases huv_eq : u = v
    · subst huv_eq; exact hv_top
    · have hAuv_neg : A u v < 0 := by
        have hB_eq : B u v = -A u v := by simp [B, Matrix.one_apply_ne huv_eq]
        linarith
      by_contra hu_not
      have hbdd_u : ∃ Mu > 0, ∀ lam > μ, x lam u ≤ Mu := by
        by_contra hnb
        push Not at hnb
        apply hu_not
        rw [Filter.tendsto_atTop]
        intro Bd
        obtain ⟨lam₀, hlam₀_gt, hlam₀_B⟩ := hnb (max Bd 1) (by positivity)
        rw [Filter.eventually_atTop]
        exact ⟨lam₀, fun lam hlam ↦ (le_max_left Bd 1).trans
          (hlam₀_B.le.trans (hmono_x u hlam₀_gt (hlam₀_gt.trans_le hlam) hlam))⟩
      obtain ⟨Mu, hMu_pos, hMu_le⟩ := hbdd_u
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hMu_pos.le)
        ((hf_c1 u).continuousOn.mono Set.Icc_subset_Ici_self)
      let Cu : ℝ := max 0 (f u t₀)
      have hfu_le : ∀ lam > μ, f u (x lam u) ≤ Cu := fun lam hlam ↦
        (ht₀ ⟨(posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam u).le,
          hMu_le lam hlam⟩).trans (le_max_right _ _)
      have hbound_v : ∀ lam > μ, (-A u v) * x lam v ≤ |A u u| * Mu + Cu := fun lam hlam ↦ by
        have heq := congr_fun (posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam) u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at heq
        have hsplit : ∑ k : ι, A u k * x lam k =
            A u u * x lam u + ∑ k ∈ Finset.univ.erase u, A u k * x lam k :=
          (Finset.add_sum_erase Finset.univ (fun k ↦ A u k * x lam k) (Finset.mem_univ u)).symm
        have hterm_le : (-A u v) * x lam v ≤ ∑ k ∈ Finset.univ.erase u, (-A u k) * x lam k :=
          Finset.single_le_sum (fun k hk ↦ mul_nonneg
            (neg_nonneg.mpr (hA.offDiag_nonpos u k (Finset.mem_erase.mp hk).1.symm))
            (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam k).le)
            (Finset.mem_erase.mpr ⟨Ne.symm huv_eq, Finset.mem_univ v⟩)
        have hsum_neg : (∑ k ∈ Finset.univ.erase u, (-A u k) * x lam k) =
            -(∑ k ∈ Finset.univ.erase u, A u k * x lam k) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hlam_xu_pos : 0 < lam * x lam u := mul_pos (hμ_pos.trans hlam)
          (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam u)
        have hAuu_le : A u u * x lam u ≤ |A u u| * Mu := by
          calc A u u * x lam u ≤ |A u u| * |x lam u| := by rw [← abs_mul]; exact le_abs_self _
            _ = |A u u| * x lam u := by
                rw [abs_of_pos (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam u)]
            _ ≤ |A u u| * Mu := mul_le_mul_of_nonneg_left (hMu_le lam hlam) (abs_nonneg _)
        have hfu := hfu_le lam hlam
        linarith
      obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
        (hv_top.eventually (Filter.eventually_ge_atTop ((|A u u| * Mu + Cu + 1) / (-A u v))))
      let lamTest : ℝ := max L₀ (μ + 1)
      have hAuv_pos : 0 < -A u v := by linarith
      have hge := hL₀ lamTest (le_max_left _ _)
      have hmul := (div_le_iff₀ hAuv_pos).mp hge
      have hle := hbound_v lamTest (by linarith [le_max_right L₀ (μ + 1)])
      linarith
  obtain ⟨p, _⟩ := hB_irr.connected i j₀
  have hpath : ∀ {a b : ι} (q : @Quiver.Path ι B.toQuiver a b),
      Filter.Tendsto (fun lam ↦ x lam b) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun lam ↦ x lam a) Filter.atTop Filter.atTop := by
    intro a b q hb
    induction q with
    | nil => exact hb
    | @cons u v _ e ih => exact ih (hstep u v e.down hb)
  exact hpath p hj₀_top

/-- **Lemma 2.3(iv)**: every coordinate `x_i(λ)` tends to `0` as `λ → (minEigenvalue hA)⁺`. -/
theorem tendsto_posSolution_nhdsGT {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) (f : ι → ℝ → ℝ)
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t) (i : ι) :
    Filter.Tendsto (fun lam ↦ posSolution hA f hf_c1 hf_nonneg hf_zero hf_top lam i)
      (nhdsWithin (minEigenvalue hA) (Set.Ioi (minEigenvalue hA))) (nhds 0) := by
  let x := posSolution hA f hf_c1 hf_nonneg hf_zero hf_top
  let μ := minEigenvalue hA
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_eigenvector_minEigenvalue hA
  let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwMax_pos : 0 < wMax := lt_of_lt_of_le (hw_pos (Classical.arbitrary ι))
    (Finset.le_sup' w (Finset.mem_univ _))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro eps heps
  let eps₀ : ℝ := eps / (2 * wMax)
  have heps₀_pos : 0 < eps₀ := by positivity
  have hf_ratio_pos : ∀ j : ι, 0 < f j (eps₀ * w j) / (eps₀ * w j) := fun j ↦ by
    have ht_pos : 0 < eps₀ * w j := mul_pos heps₀_pos (hw_pos j)
    have hhalf_pos : 0 < (eps₀ * w j) / 2 := half_pos ht_pos
    have hnn : 0 ≤ f j ((eps₀ * w j) / 2) / ((eps₀ * w j) / 2) :=
      div_nonneg (hf_nonneg j _ hhalf_pos.le) hhalf_pos.le
    exact lt_of_le_of_lt hnn (hmono j _ _ hhalf_pos (half_lt_self ht_pos))
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j (eps₀ * w j) / (eps₀ * w j))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hf_ratio_pos j
  refine ⟨δ, hδ_pos, fun lam hlam_gt hdist ↦ ?_⟩
  rw [Set.mem_Ioi] at hlam_gt
  have hlam_lt : lam - μ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlam_gt)] at hdist
    exact hdist
  have hx_le_w : ∀ j : ι, x lam j ≤ eps₀ * w j := by
    let y : ι → ℝ := eps₀ • w
    refine stieltjes_le_of_extremal_ratio hA (fun j ↦ mul_pos heps₀_pos (hw_pos j))
      fun α i₁ hα hxi₁ ↦ ?_
    have hAy : (A *ᵥ y) i₁ = μ * (eps₀ * w i₁) := by
      dsimp [y]
      rw [mulVec_smul, hw_eig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hAx : (A *ᵥ x lam) i₁ = lam * x lam i₁ - f i₁ (x lam i₁) := by
      have h := congr_fun (posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt) i₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have heq : α * (A *ᵥ y) i₁ - (A *ᵥ x lam) i₁ = f i₁ (x lam i₁) - (lam - μ) * x lam i₁ := by
      rw [hAy, hAx, hxi₁]
      ring
    change 0 < α * (A *ᵥ y) i₁ - (A *ᵥ x lam) i₁
    rw [heq]
    have hy1_pos : 0 < eps₀ * w i₁ := mul_pos heps₀_pos (hw_pos i₁)
    have hx1_pos : 0 < x lam i₁ := posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt i₁
    have hdiv_lt := hmono i₁ (eps₀ * w i₁) (x lam i₁) hy1_pos (by rw [hxi₁]; nlinarith)
    have hδ_le : δ ≤ f i₁ (eps₀ * w i₁) / (eps₀ * w i₁) :=
      Finset.inf'_le (fun j ↦ f j (eps₀ * w j) / (eps₀ * w j)) (Finset.mem_univ i₁)
    have hmul := (lt_div_iff₀ hx1_pos).mp (lt_of_lt_of_le (hlam_lt.trans_le hδ_le) hdiv_lt.le)
    linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_pos (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt i)]
  have h1 : eps₀ * w i ≤ (eps / (2 * wMax)) * wMax :=
    mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ i)) heps₀_pos.le
  have hwMax_ne : wMax ≠ 0 := hwMax_pos.ne'
  have h2 : (eps / (2 * wMax)) * wMax = eps / 2 := by field_simp
  linarith [hx_le_w i]

/-! ### 4. Remark 2.4: Unique Normalized Positive Solution -/

/-- **Remark 2.4**: for any target norm `r > 0`, there exists a unique pair `(x, λ)` with
`x_i > 0`, `λ > minEigenvalue hA`, `A *ᵥ x + F(x) = λ • x`, and `x ⬝ᵥ x = r ^ 2`. -/
theorem existsUnique_pos_normalized_stieltjes {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A)
    {f : ι → ℝ → ℝ}
    (hf_c1 : ∀ i, ContDiffOn ℝ 1 (f i) (Set.Ici 0))
    (hf_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ f i t)
    (hf_zero : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hf_top : ∀ i, Filter.Tendsto (fun t ↦ f i t / t) Filter.atTop Filter.atTop)
    (hmono : ∀ i, ∀ s t, 0 < s → s < t → f i s / s < f i t / t)
    {r : ℝ} (hr : 0 < r) :
    ∃! p : (ι → ℝ) × ℝ,
      (∀ i, 0 < p.1 i) ∧ minEigenvalue hA < p.2 ∧
      A *ᵥ p.1 + (fun i ↦ f i (p.1 i)) = p.2 • p.1 ∧ dotProduct p.1 p.1 = r ^ 2 := by
  let x := posSolution hA f hf_c1 hf_nonneg hf_zero hf_top
  let μ := minEigenvalue hA
  let N : ℝ → ℝ := fun lam ↦ Real.sqrt (dotProduct (x lam) (x lam))
  have hcont_x := continuousOn_posSolution hA f hf_c1 hf_nonneg hf_zero hf_top hmono
  have hN_cont : ContinuousOn N (Set.Ioi μ) := by
    have hsum_cont : ∀ s : Finset ι,
        ContinuousOn (fun lam ↦ ∑ i ∈ s, x lam i * x lam i) (Set.Ioi μ) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have hterm : ContinuousOn (fun lam ↦ x lam a * x lam a) (Set.Ioi μ) :=
          ((continuous_apply a).comp_continuousOn hcont_x).mul
            ((continuous_apply a).comp_continuousOn hcont_x)
        have hadd : ContinuousOn (fun lam ↦ x lam a * x lam a + ∑ i ∈ s, x lam i * x lam i)
            (Set.Ioi μ) := hterm.add ih
        simpa [Finset.sum_insert ha] using hadd
    exact Real.continuous_sqrt.comp_continuousOn (hsum_cont Finset.univ)
  have hN_nhdsGT : Filter.Tendsto N (nhdsWithin μ (Set.Ioi μ)) (nhds 0) := by
    have hsum0 : ∀ s : Finset ι,
        Filter.Tendsto (fun lam ↦ ∑ i ∈ s, x lam i * x lam i)
          (nhdsWithin μ (Set.Ioi μ)) (nhds 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha0 := (tendsto_posSolution_nhdsGT hA f hf_c1 hf_nonneg hf_zero hf_top hmono a).mul
          (tendsto_posSolution_nhdsGT hA f hf_c1 hf_nonneg hf_zero hf_top hmono a)
        rw [mul_zero] at ha0
        simpa [Finset.sum_insert ha] using ha0.add ih
    have hsqrt0 := Real.continuous_sqrt.continuousAt.tendsto.comp (hsum0 Finset.univ)
    rw [Real.sqrt_zero] at hsqrt0
    exact hsqrt0
  have hN_atTop : Filter.Tendsto N Filter.atTop Filter.atTop := by
    let i₀ : ι := Classical.arbitrary ι
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (tendsto_posSolution_atTop hA f hf_c1 hf_nonneg hf_zero hf_top hmono i₀)
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨μ + 1, fun lam hlam ↦ ?_⟩
    have hlam_gt : μ < lam := by linarith
    have hxi_pos : 0 < x lam i₀ := posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt i₀
    have hle : x lam i₀ * x lam i₀ ≤ dotProduct (x lam) (x lam) :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x lam j)) (Finset.mem_univ i₀)
    calc x lam i₀ = Real.sqrt (x lam i₀ * x lam i₀) := (Real.sqrt_mul_self hxi_pos.le).symm
      _ ≤ N lam := Real.sqrt_le_sqrt hle
  obtain ⟨lam₁, hN₁_lt, hlam₁_gt⟩ :=
    ((hN_nhdsGT.eventually (Iio_mem_nhds hr)).and self_mem_nhdsWithin).exists
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (hN_atTop (Filter.eventually_gt_atTop r))
  let lam₂ : ℝ := max (lam₁ + 1) M₂
  have hlam₁₂ : lam₁ < lam₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨lam, hlam_Icc, hNlam⟩ := intermediate_value_Icc hlam₁₂.le
    (hN_cont.mono fun t ht ↦ Set.mem_Ioi.mpr (hlam₁_gt.trans_le ht.1))
    ⟨hN₁_lt.le, (hM₂ lam₂ (le_max_right _ _)).le⟩
  have hlam_gt : μ < lam := hlam₁_gt.trans_le hlam_Icc.1
  have hdot_eq : dotProduct (x lam) (x lam) = r ^ 2 := by
    have hsq : N lam ^ 2 = r ^ 2 := congrArg (· ^ 2) hNlam
    simpa [N, Real.sq_sqrt (dotProduct_self_nonneg (x lam))] using hsq
  refine ⟨(x lam, lam),
    ⟨posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt, hlam_gt,
      posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt, hdot_eq⟩, ?_⟩
  intro q hq
  obtain ⟨y, lam'⟩ := q
  obtain ⟨hy_pos, hlam'_gt, hy_eq, hy_dot⟩ := hq
  have hy_is_x : y = x lam' :=
    unique_pos_solution_stieltjes hA lam' hmono hy_pos hy_eq
      (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam'_gt)
      (posSolution_eq hA f hf_c1 hf_nonneg hf_zero hf_top hlam'_gt)
  have hlam_eq : lam' = lam := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstrict : ∀ i, y i < x lam i := by
        rw [hy_is_x]
        exact posSolution_strictMono hA f hf_c1 hf_nonneg hf_zero hf_top hmono hlam'_gt hlt
      have hdot_lt : dotProduct y y < dotProduct (x lam) (x lam) :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul (hstrict i).le (hstrict i).le
          (hy_pos i).le (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt i).le)
          ⟨Classical.arbitrary ι, Finset.mem_univ _, mul_self_lt_mul_self (hy_pos _).le (hstrict _)⟩
      linarith
    · have hstrict : ∀ i, x lam i < y i := by
        rw [hy_is_x]
        exact posSolution_strictMono hA f hf_c1 hf_nonneg hf_zero hf_top hmono hlam_gt hgt
      have hdot_lt : dotProduct (x lam) (x lam) < dotProduct y y :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul (hstrict i).le (hstrict i).le
          (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt i).le (hy_pos i).le)
          ⟨Classical.arbitrary ι, Finset.mem_univ _, mul_self_lt_mul_self
            (posSolution_pos hA f hf_c1 hf_nonneg hf_zero hf_top hlam_gt _).le (hstrict _)⟩
      linarith
  subst hlam_eq
  exact Prod.ext hy_is_x rfl

/-! ### 5. Theorem 2.5: Positive Ground States for 1D and 2D Discrete GPE -/

private lemma contDiffOn_beta_cube {β : ℝ} :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ β * t ^ 3) (Set.Ici 0) :=
  ((contDiff_const (c := β)).mul (contDiff_id.pow 3)).contDiffOn

private lemma tendsto_beta_cube_div_nhdsGT (β : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (β * t ^ 3) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ β * t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ β * t ^ 2) (nhds 0) (nhds (β * 0 ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  field_simp

private lemma tendsto_beta_cube_div_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun t : ℝ ↦ (β * t ^ 3) / t) Filter.atTop Filter.atTop := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ β * t ^ 2) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hβ
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp

private lemma strictMono_beta_cube_div {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (β * s ^ 3) / s < (β * t ^ 3) / t := by
  have ht : 0 < t := hs.trans hst
  have hs_ne : s ≠ 0 := hs.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have heq_s : (β * s ^ 3) / s = β * s ^ 2 := by field_simp
  have heq_t : (β * t ^ 3) / t = β * t ^ 2 := by field_simp
  rw [heq_s, heq_t]
  exact mul_lt_mul_of_pos_left
    (sq_lt_sq.mpr (by rw [abs_of_pos hs, abs_of_pos ht]; exact hst)) hβ

/-- Shared specialization of Remark 2.4 to cubic nonlinearity `β • vecCube φ` and normalization
`dotProduct φ φ = c` (`c > 0`). -/
theorem existsUnique_pos_cubic_stieltjes {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsIrreducibleStieltjes A) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∃! p : (ι → ℝ) × ℝ,
      (∀ i, 0 < p.1 i) ∧
      A *ᵥ p.1 + β • vecCube p.1 - p.2 • p.1 = 0 ∧
      (1 / 2 : ℝ) * (c - dotProduct p.1 p.1) = 0 := by
  have hr_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  obtain ⟨p, ⟨hφ_pos, _, hφ_eq, hφ_dot⟩, huniq⟩ :=
    existsUnique_pos_normalized_stieltjes hA
      (f := fun (_ : ι) (t : ℝ) ↦ β * t ^ 3)
      (fun _ ↦ contDiffOn_beta_cube)
      (fun _ t ht ↦ by positivity)
      (fun _ ↦ tendsto_beta_cube_div_nhdsGT β)
      (fun _ ↦ tendsto_beta_cube_div_atTop hβ)
      (fun _ _ _ hs hst ↦ strictMono_beta_cube_div hβ hs hst)
      hr_pos
  have hsol : A *ᵥ p.1 + β • vecCube p.1 - p.2 • p.1 = 0 ∧
      (1 / 2 : ℝ) * (c - dotProduct p.1 p.1) = 0 := by
    refine ⟨?_, by linarith⟩
    ext i
    have hi := congr_fun hφ_eq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecCube_apply,
      Pi.zero_apply] at hi ⊢
    linarith
  refine ⟨p, ⟨hφ_pos, hsol⟩, ?_⟩
  intro q hq
  obtain ⟨ψ, lam'⟩ := q
  obtain ⟨hψ_pos, hψ_eq, hψ_norm⟩ := hq
  have hψ_eq' : A *ᵥ ψ + (fun i ↦ β * ψ i ^ 3) = lam' • ψ := by
    ext i
    have hi := congr_fun hψ_eq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecCube_apply,
      Pi.zero_apply] at hi ⊢
    linarith
  have hψ_dot : dotProduct ψ ψ = Real.sqrt c ^ 2 := by linarith
  have hlam'_gt : minEigenvalue hA < lam' := by
    have hray := minEigenvalue_mul_dotProduct_le hA ψ
    have hdot_pos : 0 < dotProduct ψ ψ := dotProduct_self_pos_of_ne_zero fun h0 ↦ by
      have := hψ_pos (Classical.arbitrary ι)
      simp [h0] at this
    have hquad : dotProduct ψ (A *ᵥ ψ) =
        lam' * dotProduct ψ ψ - ∑ i : ι, ψ i * (β * ψ i ^ 3) := by
      have h1 : dotProduct ψ (A *ᵥ ψ + (fun i ↦ β * ψ i ^ 3)) = dotProduct ψ (lam' • ψ) :=
        congrArg (dotProduct ψ) hψ_eq'
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
      have hsum : dotProduct ψ (fun i ↦ β * ψ i ^ 3) = ∑ i : ι, ψ i * (β * ψ i ^ 3) := rfl
      linarith
    have hsum_pos : 0 < ∑ i : ι, ψ i * (β * ψ i ^ 3) :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hψ_pos i) (by have := hψ_pos i; positivity))
        Finset.univ_nonempty
    nlinarith
  exact huniq (ψ, lam') ⟨hψ_pos, hlam'_gt, hψ_eq', hψ_dot⟩

/-- **Theorem 2.5 (1D case)**: for `1 ≤ n`, mesh width `h > 0`, defocusing nonlinearity `β > 0`,
and nonnegative potential `v`, the 1D discretized Gross–Pitaevskii eigenproblem admits a unique
strictly positive solution `(φ, λ)`. -/
theorem existsUnique_pos_nonlinearEigenpair1D {n : ℕ} (hn : 1 ≤ n)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∃! p : (Fin n → ℝ) × ℝ,
      (∀ i, 0 < p.1 i) ∧ IsNonlinearEigenpair1D (stiffness1D h v) β h p.1 p.2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa only [isNonlinearEigenpair1D_iff] using
    existsUnique_pos_cubic_stieltjes (isIrreducibleStieltjes_stiffness1D hh.ne' hv) hβ
      (one_div_pos.mpr hh)

/-- **Theorem 2.5 (2D case)**: for `1 ≤ m`, `1 ≤ n`, mesh widths `h₁, h₂ > 0`, defocusing
nonlinearity `β > 0`, and nonnegative potential `v`, the 2D discretized Gross–Pitaevskii
eigenproblem admits a unique strictly positive solution `(φ, λ)`. -/
theorem existsUnique_pos_nonlinearEigenpair2D {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {h₁ h₂ β : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hβ : 0 < β)
    {v : Fin m × Fin n → ℝ} (hv : ∀ p, 0 ≤ v p) :
    ∃! sol : (Fin m × Fin n → ℝ) × ℝ,
      (∀ p, 0 < sol.1 p) ∧
        IsNonlinearEigenpair2D (stiffness2D h₁ h₂ v) β h₁ h₂ sol.1 sol.2 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  simpa only [isNonlinearEigenpair2D_iff] using
    existsUnique_pos_cubic_stieltjes
      (isIrreducibleStieltjes_stiffness2D hm hn hh₁.ne' hh₂.ne' hv) hβ
      (one_div_pos.mpr (mul_pos hh₁ hh₂))

end Papers.arxiv_2101_09043
