module
/-
Source paper attribution (adapted work):
  Title: "A unified explicit form for difference formulas for fractional and
    classical derivatives"
  Authors: W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera
  Source: arXiv:2105.12997 (v1), https://arxiv.org/abs/2105.12997
  Copyright © 2021 W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided
    without warranties — see Section 5 disclaimer of warranties).
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted
    and modified from the source preprint above; this adaptation does not imply
    endorsement by the original authors.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.WSGD
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# J. C. P. Miller Power-Series Recurrence, Root-Stability, and Symbol Error Expansions

Formalization of the J. C. P. Miller power-series recurrence for polynomial generators, unit-disk
root-stability and Cauchy-product factorization for $P(z) = (1 - z)^d R(z)$, and the normalized
symbol $G(z)$ consistency, order-$p$ equivalence, and error-coefficient expansions.

## Main declarations

- `millerWeight`, `map_millerWeight`,
  `constantCoeff_and_mul_derivative_eq_iff_coeff_eq_millerWeight`,
  `millerWeight_natCast_eq_coeff_pow`, `millerWeight_natCast_eq_zero_of_lt`,
  `millerWeight_one_sub_X_eq_grunwaldCoeff`.
- `exists_gt_one_summable_abs_millerWeight_mul_pow`,
  `summable_one_add_pow_mul_abs_millerWeight`, `millerWeight_eq_sum_grunwaldCoeff_mul`,
  `eval_pos_of_mem_Icc_of_map_eval_ne_zero`, `eval_nonneg_of_mem_Icc_of_eq_one_sub_X_pow_mul`,
  `summable_abs_millerWeight_mul_pow_of_mem_Icc`, `hasSum_millerWeight_mul_pow_of_mem_Icc`,
  `tsum_millerWeight_mul_pow_eq_eval_rpow`.
- `taylorMoment`, `hasSum_taylorMoment_mul_pow`, `sum_mul_exp_eq_tsum_taylorMoment`,
  `exists_analytic_normalizedSymbol_expansion`, `taylorMoment_eq_ite_of_isBigO`,
  `taylorMoment_eq_ite_of_eventually_pos_of_isBigO`,
  `eventually_pos_and_isBigO_iff_taylorMoment_eq_ite`.

## Source correspondence

- `arXiv:2105.12997v1`, Section 3 (Theorems 1–2, Eqs. (17)–(20), (23), (25)) and Section 5.1
  (Eq. (27)).

## Formalization notes

- In `arXiv:2105.12997v1`, Section 5.1 (Eq. (27)) prints $\frac{1}{m w_0}$ in place of
  $\frac{1}{m \beta_0}$, whereas Section 5.4 evaluates the recurrence with $\frac{1}{m \beta_0}$;
  `millerWeight` formalizes the $\frac{1}{m \beta_0}$ recurrence.
- In `arXiv:2105.12997v1`, Section 3 (Theorem 2, Eq. (25)) lists the linear formula
  $R_m = \frac{\alpha}{m! d} \sum_{j=0}^{N-1} (\lambda - j)^m \beta_j$ up to $m = N + p$, whereas
  its proof restricts it to $N \le m < N + p$; at $m = 2p + d$, the quadratic binomial term adds
  $\frac{(\alpha/d)(\alpha/d - 1)}{2} b_{p+d}^2$ unless $\alpha = d$ or $b_{p+d} = 0$.
-/

public section

open Filter NumericalAnalysis Polynomial Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2105_12997

/-! ### J. C. P. Miller Power-Series Recurrence -/

section MillerRecurrence

/-- The J. C. P. Miller recurrence sequence $w_m$ for $(\sum_{j=0}^{N-1} \beta_j z^j)^\gamma$. -/
noncomputable def millerWeight {K : Type*} [Field K] (β : ℕ → K) (N : ℕ) (γ w0 : K) : ℕ → K
  | 0 => w0
  | m + 1 => (((m + 1 : ℕ) : K) * β 0)⁻¹ *
      (Finset.Icc 1 (min (m + 1) (N - 1))).attach.sum fun x ↦
        have _hlt : m + 1 - x.1 < m + 1 := Nat.sub_lt (Nat.succ_pos m) (Finset.mem_Icc.mp x.2).1
        (((x.1 : K) * (γ + 1) - ((m + 1 : ℕ) : K)) * β x.1 * millerWeight β N γ w0 (m + 1 - x.1))

@[simp, grind =]
lemma millerWeight_zero {K : Type*} [Field K] (β : ℕ → K) (N : ℕ) (γ w0 : K) :
    millerWeight β N γ w0 0 = w0 := by rw [millerWeight]

@[simp, grind =]
lemma millerWeight_succ {K : Type*} [Field K] (β : ℕ → K) (N : ℕ) (γ w0 : K) (m : ℕ) :
    millerWeight β N γ w0 (m + 1) = (((m + 1 : ℕ) : K) * β 0)⁻¹ *
      ∑ k ∈ Finset.Icc 1 (min (m + 1) (N - 1)),
        (((k : K) * (γ + 1) - ((m + 1 : ℕ) : K)) * β k * millerWeight β N γ w0 (m + 1 - k)) := by
  conv_lhs => rw [millerWeight]
  dsimp only; exact congr_arg (((((m + 1 : ℕ) : K) * β 0)⁻¹) * ·)
    (Finset.sum_attach (Finset.Icc 1 (min (m + 1) (N - 1))) fun k : ℕ ↦
      ((k : K) * (γ + 1) - ((m + 1 : ℕ) : K)) * β k * millerWeight β N γ w0 (m + 1 - k))

lemma millerWeight_def {K : Type*} [Field K] (β : ℕ → K) (N : ℕ) (γ w0 : K) (m : ℕ) :
    millerWeight β N γ w0 m = if m = 0 then w0 else ((m : K) * β 0)⁻¹ *
      ∑ k ∈ Finset.Icc 1 (min m (N - 1)),
        (((k : K) * (γ + 1) - (m : K)) * β k * millerWeight β N γ w0 (m - k)) := by cases m <;> simp

/-- Ring homomorphisms between fields commute with `millerWeight`. -/
theorem map_millerWeight {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (β : ℕ → K) (N : ℕ) (γ w0 : K) (m : ℕ) :
    f (millerWeight β N γ w0 m) = millerWeight (fun k ↦ f (β k)) N (f γ) (f w0) m := by
  induction m using Nat.strong_induction_on with | ind m ih => cases m with
  | zero => simp
  | succ m =>
    rw [millerWeight_succ, millerWeight_succ, map_mul, map_inv₀, map_mul, map_natCast, map_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun k hk ↦ by
      have hlt : m + 1 - k < m + 1 := Nat.sub_lt (Nat.succ_pos m) (Finset.mem_Icc.mp hk).1
      simp only [map_mul, map_sub, map_add, map_one, map_natCast, ih _ hlt])

private lemma poly_sum_coeff {K : Type*} [Semiring K] (β : ℕ → K) (N k : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (β j) * Polynomial.X ^ j).coeff k =
      if k < N then β k else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

private lemma coeff_ode_sub_eq {K : Type*} [CommRing K] (β : ℕ → K) {N : ℕ}
    (hN : 1 ≤ N) (γ : K) (W : PowerSeries K) (m : ℕ) :
    let P : Polynomial K := ∑ j ∈ Finset.range N, Polynomial.C (β j) * Polynomial.X ^ j
    PowerSeries.coeff m ((P : PowerSeries K) * PowerSeries.derivative W -
      γ • ((Polynomial.derivative P : Polynomial K) : PowerSeries K) * W) =
      ((m + 1 : ℕ) : K) * β 0 * PowerSeries.coeff (m + 1) W -
        ∑ k ∈ Finset.Icc 1 (min (m + 1) (N - 1)),
          (((k : K) * (γ + 1) - ((m + 1 : ℕ) : K)) * β k * PowerSeries.coeff (m + 1 - k) W) := by
  intro P; let β' : ℕ → K := fun k ↦ if k < N then β k else 0
  have h1 : PowerSeries.coeff m ((P : PowerSeries K) * PowerSeries.derivative W) =
      ((m + 1 : ℕ) : K) * β 0 * PowerSeries.coeff (m + 1) W + ∑ j ∈ Finset.range (m + 1),
        ((m - j : ℕ) : K) * β' (j + 1) * PowerSeries.coeff (m - j) W := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_derivative, P, poly_sum_coeff]
    rw [Finset.sum_range_succ', add_comm, Finset.sum_range_succ _ m]
    simp only [Nat.sub_zero, Nat.lt_of_lt_of_le Nat.zero_lt_one hN, ↓reduceIte, Nat.sub_self,
      Nat.cast_zero, zero_mul, add_zero]
    refine congr_arg₂ (· + ·) (by push_cast; ring) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hsub : m - (j + 1) + 1 = m - j := by have := Finset.mem_range.mp hj; omega
    dsimp only [β']; rw [hsub, ← Nat.cast_add_one, hsub]; ring
  have h2 : PowerSeries.coeff m
      (γ • ((Polynomial.derivative P : Polynomial K) : PowerSeries K) * W) = ∑ j ∈
        Finset.range (m + 1), γ * ((j + 1 : ℕ) : K) * β' (j + 1) * PowerSeries.coeff (m - j) W := by
    rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_mul, Finset.mul_sum]
    simp only [Polynomial.coeff_coe, coeff_derivative, P, poly_sum_coeff]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [β']; push_cast; ring
  rw [map_sub, h1, h2, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hbij : ∑ j ∈ Finset.range (m + 1), (((m - j : ℕ) : K) * β' (j + 1) *
      PowerSeries.coeff (m - j) W - γ * ((j + 1 : ℕ) : K) * β' (j + 1) *
        PowerSeries.coeff (m - j) W) = -∑ k ∈ Finset.Icc 1 (m + 1),
          (((k : K) * (γ + 1) - ((m + 1 : ℕ) : K)) * β' k * PowerSeries.coeff (m + 1 - k) W) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hj; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by simp at hk; omega), by simp at hk; omega⟩)
      fun j hj ↦ ?_
    rw [show m + 1 - (j + 1) = m - j by omega,
      Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; ring
  rw [hbij, ← sub_eq_add_neg]; congr 1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left (m + 1) (N - 1)))]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      simp only [Finset.mem_Icc, le_min_iff] at hk; dsimp only [β']; rw [ite_eq_left (by omega)]
  · intro k hk hnot; simp only [Finset.mem_Icc, le_min_iff] at hk hnot
    simp [β', show ¬ k < N by omega]

/-- Formal differential equation characterization of `millerWeight` over characteristic zero. -/
theorem constantCoeff_and_mul_derivative_eq_iff_coeff_eq_millerWeight
    {K : Type*} [Field K] [CharZero K] {β : ℕ → K} {N : ℕ} (hN : 1 ≤ N)
    (hβ0 : β 0 ≠ 0) (γ w0 : K) (W : PowerSeries K) :
    let P : Polynomial K := ∑ j ∈ Finset.range N, Polynomial.C (β j) * Polynomial.X ^ j
    PowerSeries.constantCoeff W = w0 ∧ (P : PowerSeries K) * PowerSeries.derivative W =
      γ • ((Polynomial.derivative P : Polynomial K) : PowerSeries K) * W ↔
      ∀ m : ℕ, PowerSeries.coeff m W = millerWeight β N γ w0 m := by
  intro P
  have hstep (m : ℕ) : PowerSeries.coeff m ((P : PowerSeries K) * PowerSeries.derivative W) =
      PowerSeries.coeff m (γ • ((Polynomial.derivative P : Polynomial K) : PowerSeries K) * W) ↔
      PowerSeries.coeff (m + 1) W = (((m + 1 : ℕ) : K) * β 0)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (min (m + 1) (N - 1)),
          (((k : K) * (γ + 1) - ((m + 1 : ℕ) : K)) * β k * PowerSeries.coeff (m + 1 - k) W) := by
    rw [← sub_eq_zero, ← map_sub, coeff_ode_sub_eq β hN γ W m, sub_eq_zero,
      eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hβ0)]
  refine ⟨fun ⟨hw0, hode⟩ m ↦ ?_, fun hcoeff ↦ ⟨?_, PowerSeries.ext fun m ↦ (hstep m).mpr ?_⟩⟩
  · induction m using Nat.strong_induction_on with | ind m ih => cases m with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0, millerWeight_zero]
    | succ m =>
      rw [(hstep m).mp (congr_arg (PowerSeries.coeff m) hode), millerWeight_succ]
      exact congr_arg _ (Finset.sum_congr rfl fun k hk ↦
        congr_arg _ (ih _ (Nat.sub_lt (Nat.succ_pos m) (Finset.mem_Icc.mp hk).1)))
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff 0, millerWeight_zero]
  · rw [hcoeff (m + 1), millerWeight_succ]
    exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ congr_arg _ (hcoeff (m + 1 - k)).symm)

private lemma ode_iff_of_natDegree_lt {K : Type*} [Field K] [CharZero K] {P : Polynomial K}
    {N : ℕ} (hN : P.natDegree + 1 ≤ N) (hP0 : P.coeff 0 ≠ 0) (γ w0 : K) (W : PowerSeries K) :
    PowerSeries.constantCoeff W = w0 ∧ (P : PowerSeries K) * PowerSeries.derivative W =
      γ • ((Polynomial.derivative P : Polynomial K) : PowerSeries K) * W ↔
      ∀ m : ℕ, PowerSeries.coeff m W = millerWeight (fun j ↦ P.coeff j) N γ w0 m := by
  have hP_eq : P = ∑ j ∈ Finset.range N, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    simpa only [C_mul_X_pow_eq_monomial] using P.as_sum_range' N (Nat.lt_of_succ_le hN)
  simpa only [← hP_eq] using constantCoeff_and_mul_derivative_eq_iff_coeff_eq_millerWeight
    (Nat.le_of_add_left_le hN) hP0 γ w0 W

/-- Classical integer-power exactness: `millerWeight` recovers $[X^m] P^q$ for $q \in \mathbb{N}$.
-/
theorem millerWeight_natCast_eq_coeff_pow {K : Type*} [Field K] [CharZero K]
    {β : ℕ → K} {N : ℕ} (hN : 1 ≤ N) (hβ0 : β 0 ≠ 0) (q m : ℕ) :
    millerWeight β N (q : K) (β 0 ^ q) m =
      ((∑ j ∈ Finset.range N, Polynomial.C (β j) * Polynomial.X ^ j) ^ q).coeff m := by
  let P : Polynomial K := ∑ j ∈ Finset.range N, Polynomial.C (β j) * Polynomial.X ^ j
  suffices hall : ∀ k : ℕ, PowerSeries.coeff k ((P ^ q : Polynomial K) : PowerSeries K) =
      millerWeight β N (q : K) (β 0 ^ q) k by simpa only [Polynomial.coeff_coe] using (hall m).symm
  refine (constantCoeff_and_mul_derivative_eq_iff_coeff_eq_millerWeight hN hβ0
    (q : K) (β 0 ^ q) ((P ^ q : Polynomial K) : PowerSeries K)).mp ⟨?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    simp only [P, poly_sum_coeff, Nat.lt_of_lt_of_le Nat.zero_lt_one hN, ↓reduceIte]
  · rw [Polynomial.coe_pow, PowerSeries.derivative_pow, ← PowerSeries.derivative_coe]
    cases q with
    | zero => simp
    | succ q => simp only [Nat.add_sub_cancel, Algebra.smul_def, map_natCast]
                rw [pow_succ' (P : PowerSeries K) q]; ring

/-- Finite-support vanishing of `millerWeight` for $q (N - 1) < m$. -/
theorem millerWeight_natCast_eq_zero_of_lt {K : Type*} [Field K] [CharZero K]
    {β : ℕ → K} {N : ℕ} (hN : 1 ≤ N) (hβ0 : β 0 ≠ 0) {q m : ℕ} (hm : q * (N - 1) < m) :
    millerWeight β N (q : K) (β 0 ^ q) m = 0 := by
  rw [millerWeight_natCast_eq_coeff_pow hN hβ0 q m]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left q ((Polynomial.natDegree_sum_le _
      _).trans ?_))) hm)
  simp only [Finset.fold_max_le, Nat.zero_le, true_and, Finset.mem_range]
  exact fun j hj ↦ (Polynomial.natDegree_C_mul_X_pow_le (β j) j).trans (by omega)

/-- Binomial specialization of `millerWeight` for $P(X) = 1 - X$ to `grunwaldCoeff`. -/
theorem millerWeight_one_sub_X_eq_grunwaldCoeff (α : ℝ) (m : ℕ) :
    millerWeight (fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0) 2 α 1 m =
      grunwaldCoeff α m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [millerWeight_succ, min_eq_right (Nat.succ_pos m), Finset.Icc_self, Finset.sum_singleton]
    simp only [↓reduceIte, mul_one, Nat.cast_one, one_ne_zero, Nat.add_sub_cancel, ih,
      grunwaldCoeff_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m; push_cast; field_simp; ring

end MillerRecurrence

/-! ### Unit-Disk Root-Stability and Cauchy-Product Factorization -/

section RootStabilityHelpers

private lemma grunwaldCoeff_mul_succ (α : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * grunwaldCoeff α (j + 1) = ((j : ℝ) - α) * grunwaldCoeff α j := by
  rw [grunwaldCoeff_succ]
  have hj1 : (j : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j; push_cast; field_simp; ring

private lemma abs_grunwaldCoeff_mul_succ {α : ℝ} {j : ℕ} (hj : Nat.floor α + 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) * |grunwaldCoeff α (j + 1)| = ((j : ℝ) - α) * |grunwaldCoeff α j| := by
  have h1 : α < ((Nat.floor α + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one α
  have hj_pos : 0 < (j : ℝ) - α := by
    linarith [show ((Nat.floor α + 1 : ℕ) : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hj]
  have habs := congr_arg abs (grunwaldCoeff_mul_succ α j)
  rwa [abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j)), abs_of_pos hj_pos] at habs

private lemma summable_abs_grunwaldCoeff {α : ℝ} (hα : 0 < α) :
    Summable fun j : ℕ ↦ |grunwaldCoeff α j| := by
  let N₀ : ℕ := Nat.floor α + 1
  have htel (K : ℕ) : α * ∑ k ∈ Finset.range K, |grunwaldCoeff α (k + N₀)| =
      (N₀ : ℝ) * |grunwaldCoeff α N₀| - ((K + N₀ : ℕ) : ℝ) * |grunwaldCoeff α (K + N₀)| := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show K + 1 + N₀ = K + N₀ + 1 by omega]
      have hs := abs_grunwaldCoeff_mul_succ (α := α) (Nat.le_add_left N₀ K)
      push_cast at hs ⊢; linear_combination hs
  refine (summable_nat_add_iff N₀).mp (summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
    (c := (N₀ : ℝ) * |grunwaldCoeff α N₀| / α) fun K ↦ ?_)
  rw [le_div_iff₀ hα, mul_comm]
  linarith [htel K, show 0 ≤ ((K + N₀ : ℕ) : ℝ) * |grunwaldCoeff α (K + N₀)| by positivity]

private lemma hasSum_grunwaldCoeff_one {α : ℝ} (hα : 0 < α) : HasSum (grunwaldCoeff α) 0 := by
  let N₀ : ℕ := Nat.floor α + 1
  let v : ℕ → ℝ := fun k ↦ ((k + N₀ : ℕ) : ℝ) * |grunwaldCoeff α (k + N₀)|
  have hv_bdd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hv_lim : Tendsto v atTop (𝓝 (⨅ k, v k)) := tendsto_atTop_ciInf
    (antitone_nat_of_succ_le fun k ↦ by
      dsimp only [v]
      rw [show k + 1 + N₀ = k + N₀ + 1 by omega, abs_grunwaldCoeff_mul_succ (Nat.le_add_left N₀ k)]
      nlinarith [abs_nonneg (grunwaldCoeff α (k + N₀))]) hv_bdd
  have hinf_zero : ⨅ k, v k = 0 := by
    refine le_antisymm ?_ (Real.iInf_nonneg fun k ↦ by positivity)
    by_contra hlt; push Not at hlt
    have hsum_inv : Summable fun k : ℕ ↦ (⨅ j, v j) * (((k + N₀ : ℕ) : ℝ))⁻¹ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        rw [← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm]
        exact ciInf_le hv_bdd k) ((summable_nat_add_iff N₀).mpr (summable_abs_grunwaldCoeff hα))
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff N₀).mp
      ((hsum_inv.mul_left (⨅ j, v j)⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hlt.ne' _))
  rw [hinf_zero] at hv_lim
  have hM_lim : Tendsto (fun M : ℕ ↦ (M : ℝ) * grunwaldCoeff α M) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| ((tendsto_add_atTop_iff_nat N₀).mp hv_lim).congr
      fun M ↦ by
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nn]
  have htel (M : ℕ) : α * ∑ j ∈ Finset.range M, grunwaldCoeff α j =
      -(M : ℝ) * grunwaldCoeff α M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]
                   have hrec := grunwaldCoeff_mul_succ α M; push_cast at hrec ⊢
                   linear_combination hrec
  rw [hasSum_iff_tendsto_nat_of_summable_norm
    (by simpa only [Real.norm_eq_abs] using summable_abs_grunwaldCoeff hα)]
  refine (by simpa using hM_lim.neg.div_const α :
    Tendsto (fun M : ℕ ↦ -((M : ℝ) * grunwaldCoeff α M) / α) atTop (𝓝 0)).congr fun M ↦ ?_
  have hs := htel M; have hα_ne : α ≠ 0 := hα.ne'; field_simp; linear_combination -hs

private lemma ode_mul {K : Type*} [CommRing K] {γ : K} {S₁ F₁ S₂ F₂ : PowerSeries K}
    (h₁ : S₁ * PowerSeries.derivative F₁ = γ • PowerSeries.derivative S₁ * F₁)
    (h₂ : S₂ * PowerSeries.derivative F₂ = γ • PowerSeries.derivative S₂ * F₂) :
    (S₁ * S₂) * PowerSeries.derivative (F₁ * F₂) =
      γ • PowerSeries.derivative (S₁ * S₂) * (F₁ * F₂) := by
  simp only [PowerSeries.derivative.leibniz, smul_eq_mul, Algebra.smul_def] at h₁ h₂ ⊢
  linear_combination S₁ * F₁ * h₂ + S₂ * F₂ * h₁

private lemma ode_multiset_prod {K : Type*} [CommRing K] {ι : Type*} (γ : K)
    (s f : ι → PowerSeries K) (m : Multiset ι)
    (h : ∀ a ∈ m, s a * PowerSeries.derivative (f a) = γ • PowerSeries.derivative (s a) * f a) :
    (m.map s).prod * PowerSeries.derivative (m.map f).prod =
      γ • PowerSeries.derivative (m.map s).prod * (m.map f).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ode_mul (h a (Multiset.mem_cons_self a m))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma ode_linearFactor {K : Type*} [CommRing K] [Algebra ℝ K] (β : ℝ) (a : K) :
    let F : PowerSeries K := PowerSeries.mk fun m ↦ algebraMap ℝ K (grunwaldCoeff β m) * a ^ m
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.derivative F =
      algebraMap ℝ K β • PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X) * F := by
  intro F
  have hd : PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X) = -PowerSeries.C a := by
    simp [PowerSeries.derivative.leibniz (PowerSeries.C a) (PowerSeries.X : PowerSeries K)]
  rw [hd]; ext m
  have hX : PowerSeries.coeff m (PowerSeries.C a * PowerSeries.X * PowerSeries.derivative F) =
      (m : K) * algebraMap ℝ K (grunwaldCoeff β m) * a ^ (m + 1) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      push_cast; ring
  rw [sub_mul, one_mul, map_sub, hX, PowerSeries.coeff_derivative, smul_mul_assoc,
    PowerSeries.coeff_smul, neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, smul_eq_mul]
  have hrec := congr_arg (algebraMap ℝ K) (grunwaldCoeff_mul_succ β m)
  simp only [map_mul, map_sub, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one] at hrec
  linear_combination a ^ (m + 1) * hrec

private lemma summable_norm_coeff_mul_pow {A B : PowerSeries ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hA : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m A‖ * r ^ m)
    (hB : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m B‖ * r ^ m) :
    Summable fun m : ℕ ↦ ‖PowerSeries.coeff m (A * B)‖ * r ^ m := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (hasSum_sum_range_mul_of_summable_norm
      (hA.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hB.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm)).summable
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr m)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [norm_mul, show r ^ m = r ^ k * r ^ (m - k) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]]; ring

private lemma summable_norm_coeff_multiset_prod {ι : Type*} (f : ι → PowerSeries ℂ)
    (m : Multiset ι) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ a ∈ m, Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (f a)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (m.map f).prod‖ * r ^ n := by
  induction m using Multiset.induction_on with
  | empty =>
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact summable_norm_coeff_mul_pow hr (hf a (Multiset.mem_cons_self a m))
      (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))

private lemma summable_pow_mul_abs_mul_pow {q : ℕ → ℝ} {r r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (hlt : r₁ < r) (hq : Summable fun l : ℕ ↦ |q l| * r ^ l) (s : ℕ) :
    Summable fun l : ℕ ↦ (1 + (l : ℝ)) ^ s * |q l| * r₁ ^ l := by
  have hr_pos : 0 < r := lt_of_le_of_lt hr₁ hlt
  have htend : Tendsto (fun l : ℕ ↦ (2 : ℝ) ^ s * ((l : ℝ) ^ s * (r₁ / r) ^ l)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one s (by positivity)
      ((div_lt_one hr_pos).mpr hlt)).const_mul ((2 : ℝ) ^ s)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let L₁ := max L 1
  refine (summable_nat_add_iff L₁).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ((summable_nat_add_iff L₁).mpr hq)
  have hk1 : (1 : ℝ) ≤ ((k + L₁ : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (le_trans (le_max_right L 1) (Nat.le_add_left L₁ k))
  have h12 : (1 + ((k + L₁ : ℕ) : ℝ)) ^ s ≤ (2 * ((k + L₁ : ℕ) : ℝ)) ^ s :=
    pow_le_pow_left₀ (by positivity) (by linarith) s
  have hle1 : (1 + ((k + L₁ : ℕ) : ℝ)) ^ s * (r₁ / r) ^ (k + L₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h12 (by positivity)).trans <| by
      rw [mul_pow, mul_assoc]
      exact (hL (k + L₁) ((le_max_left L 1).trans (Nat.le_add_left L₁ k))).le
  have hr_pow : 0 < r ^ (k + L₁) := pow_pos hr_pos _
  have hm := mul_le_mul_of_nonneg_right hle1 hr_pow.le
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ hr_pow.ne', one_mul] at hm
  rw [mul_right_comm, mul_comm _ |q (k + L₁)|]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

end RootStabilityHelpers

section RootStabilityR

variable {M_R : ℕ} (γ : ℝ) {R : Polynomial ℝ} (hR0 : 0 < R.eval 0)
  (hR_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → (R.map (algebraMap ℝ ℂ)).eval z ≠ 0)

private lemma millerWeight_prod_series_rep {M_R : ℕ} (γ : ℝ) {R : Polynomial ℝ}
    (hR0 : R.eval 0 ≠ 0) (hMR : R.natDegree + 1 ≤ M_R) :
    let R_C : Polynomial ℂ := R.map (algebraMap ℝ ℂ)
    let f_ser : ℂ → PowerSeries ℂ := fun ζ ↦
      PowerSeries.mk fun m ↦ algebraMap ℝ ℂ (grunwaldCoeff γ m) * (ζ⁻¹) ^ m
    let W_R : PowerSeries ℂ :=
      PowerSeries.C ((R.eval 0 ^ γ : ℝ) : ℂ) * (R_C.roots.map f_ser).prod
    ∀ l : ℕ, PowerSeries.coeff l W_R =
      ((millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ) l : ℝ) : ℂ) := by
  intro R_C f_ser W_R l
  let r0 : ℝ := R.eval 0
  have hRC0 : R_C.eval 0 ≠ 0 := by
    rw [show R_C.eval 0 = (r0 : ℂ) by simpa [R_C, r0] using R.eval_map_apply (algebraMap ℝ ℂ) 0]
    exact Complex.ofReal_ne_zero.mpr hR0
  have hRC_split : R_C = Polynomial.C (r0 : ℂ) *
      (R_C.roots.map fun ζ : ℂ ↦ 1 - Polynomial.C ζ⁻¹ * Polynomial.X).prod := by
    have hfac : (R_C.roots.map fun ζ : ℂ ↦ Polynomial.X - Polynomial.C ζ) =
        (R_C.roots.map fun ζ : ℂ ↦ Polynomial.C (-ζ) * (1 - Polynomial.C ζ⁻¹ * Polynomial.X)) :=
      Multiset.map_congr rfl fun ζ hζ ↦ by
        have hζ0 : ζ ≠ 0 := fun h0 ↦ by subst h0; exact hRC0 (Polynomial.isRoot_of_mem_roots hζ)
        rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hζ0,
          Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1]; ring
    have hm := Multiset.map_map Polynomial.C (fun ζ : ℂ ↦ -ζ) R_C.roots
    dsimp only [Function.comp_def] at hm
    have hRC_c : R_C = Polynomial.C (R_C.leadingCoeff * (R_C.roots.map fun ζ : ℂ ↦ -ζ).prod) *
        (R_C.roots.map fun ζ : ℂ ↦ 1 - Polynomial.C ζ⁻¹ * Polynomial.X).prod := by
      conv_lhs => rw [(IsAlgClosed.splits R_C).eq_prod_roots, hfac, Multiset.prod_map_mul]
      rw [← hm, ← map_multiset_prod Polynomial.C, ← mul_assoc, ← Polynomial.C_mul]
    have hev := congr_arg (Polynomial.eval (0 : ℂ)) hRC_c
    rw [show R_C.eval (0 : ℂ) = (r0 : ℂ) by
      simpa [R_C, r0] using R.eval_map_apply (algebraMap ℝ ℂ) 0] at hev
    simp only [eval_mul, eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      Function.comp_def, eval_sub, eval_one, eval_X, mul_zero, sub_zero, Multiset.map_const',
      Multiset.prod_replicate, one_pow, mul_one] at hev
    rwa [← hev] at hRC_c
  have hS_coe : ((R_C : Polynomial ℂ) : PowerSeries ℂ) = PowerSeries.C (r0 : ℂ) *
      (R_C.roots.map fun ζ : ℂ ↦ (1 : PowerSeries ℂ) - PowerSeries.C ζ⁻¹ * PowerSeries.X).prod := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]; conv_lhs => rw [hRC_split]
    simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  have hW_ode : (R_C : PowerSeries ℂ) * PowerSeries.derivative W_R =
      (γ : ℂ) • ((Polynomial.derivative R_C : Polynomial ℂ) : PowerSeries ℂ) * W_R := by
    rw [← PowerSeries.derivative_coe, hS_coe]
    exact ode_mul (by simp [PowerSeries.derivative_C])
      (ode_multiset_prod (γ : ℂ) _ _ R_C.roots fun ζ _ ↦ ode_linearFactor γ ζ⁻¹)
  have hW_const : PowerSeries.constantCoeff W_R = ((r0 ^ γ : ℝ) : ℂ) := by
    have hfc (ζ : ℂ) : PowerSeries.constantCoeff (f_ser ζ) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [f_ser]
    simp [W_R, map_multiset_prod, hfc, r0]
  rw [(ode_iff_of_natDegree_lt ((Nat.add_le_add_right Polynomial.natDegree_map_le 1).trans hMR)
    (by rw [R.coeff_map, coeff_zero_eq_eval_zero]; exact Complex.ofReal_ne_zero.mpr hR0)
    (γ : ℂ) ((r0 ^ γ : ℝ) : ℂ) W_R).mp ⟨hW_const, hW_ode⟩ l]
  simpa only [R_C, Polynomial.coeff_map, Complex.coe_algebraMap] using
    (map_millerWeight (algebraMap ℝ ℂ) (fun k ↦ R.coeff k) M_R γ (r0 ^ γ) l).symm

include hR0 hR_disk in
/-- Geometric decay beyond the unit circle for the J. C. P. Miller coefficients of a root-stable
real polynomial $R$ with $R(0) > 0$. -/
theorem exists_gt_one_summable_abs_millerWeight_mul_pow (hMR : R.natDegree + 1 ≤ M_R) :
    ∃ r > (1 : ℝ), Summable fun l : ℕ ↦
      |millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ) l| * r ^ l := by
  let R_C : Polynomial ℂ := R.map (algebraMap ℝ ℂ); let r0 : ℝ := R.eval 0
  have hroots_gt : ∀ ζ ∈ R_C.roots, 1 < ‖ζ‖ := fun ζ hζ ↦ by
    by_contra hle; push Not at hle; exact hR_disk ζ hle (Polynomial.isRoot_of_mem_roots hζ)
  obtain ⟨r, hr1, hr_lt⟩ : ∃ r > (1 : ℝ), ∀ ζ ∈ R_C.roots, r < ‖ζ‖ := by
    classical
    by_cases hs : R_C.roots.toFinset.Nonempty
    · have hr_min : 1 < R_C.roots.toFinset.inf' hs fun ζ ↦ ‖ζ‖ :=
        (Finset.lt_inf'_iff hs).mpr fun ζ hζ ↦ hroots_gt ζ (Multiset.mem_toFinset.mp hζ)
      exact ⟨(1 + R_C.roots.toFinset.inf' hs fun ζ ↦ ‖ζ‖) / 2, by linarith, fun ζ hζ ↦ by
        linarith [Finset.inf'_le (fun ζ ↦ ‖ζ‖) (Multiset.mem_toFinset.mpr hζ)]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      exact ⟨2, by norm_num, fun ζ hζ ↦
        False.elim (Finset.notMem_empty ζ (hs ▸ Multiset.mem_toFinset.mpr hζ))⟩
  let f_ser : ℂ → PowerSeries ℂ := fun ζ ↦
    PowerSeries.mk fun m ↦ algebraMap ℝ ℂ (grunwaldCoeff γ m) * (ζ⁻¹) ^ m
  have hW_coeff := millerWeight_prod_series_rep γ hR0.ne' hMR
  have hr0_nn : 0 ≤ r := by linarith
  have hc_sum : Summable fun l : ℕ ↦
      ‖PowerSeries.coeff l (PowerSeries.C ((r0 ^ γ : ℝ) : ℂ))‖ * r ^ l :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [PowerSeries.coeff_C, Finset.mem_singleton.not.mp hn]
  refine ⟨r, hr1, (summable_norm_coeff_mul_pow hr0_nn hc_sum
    (summable_norm_coeff_multiset_prod f_ser R_C.roots hr0_nn fun ζ hζ ↦ ?_)).congr
      fun l ↦ by rw [hW_coeff l, Complex.norm_real, Real.norm_eq_abs]⟩
  have hnorm_lt : ‖ζ⁻¹ * (r : ℂ)‖ < 1 := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hr0_nn,
      inv_mul_lt_iff₀ (by linarith [hroots_gt ζ hζ]), mul_one]; exact hr_lt ζ hζ
  refine (summable_norm_grunwaldCoeff_mul_pow γ hnorm_lt).congr fun n ↦ ?_
  simp only [f_ser, PowerSeries.coeff_mk, Complex.coe_algebraMap, mul_pow, norm_mul, norm_pow,
    Complex.norm_of_nonneg hr0_nn, mul_assoc]

include hR0 hR_disk in
/-- Arbitrary polynomial-moment summability $\sum_{l=0}^\infty (1 + l)^s |q_l| < \infty$. -/
theorem summable_one_add_pow_mul_abs_millerWeight (hMR : R.natDegree + 1 ≤ M_R) (s : ℕ) :
    Summable fun l : ℕ ↦
      (1 + (l : ℝ)) ^ s * |millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ) l| := by
  obtain ⟨r, hr1, hsum_r⟩ := exists_gt_one_summable_abs_millerWeight_mul_pow γ hR0 hR_disk hMR
  simpa using summable_pow_mul_abs_mul_pow zero_le_one hr1 hsum_r s

include hR0 hR_disk in
/-- Positivity of $R(z)$ on $[0, 1]$ for root-stable $R$ with $R(0) > 0$. -/
theorem eval_pos_of_mem_Icc_of_map_eval_ne_zero {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < R.eval z := by
  by_contra hle; push Not at hle
  obtain ⟨c, hc_mem, hc_zero⟩ :=
    intermediate_value_Icc' hz.1 R.continuous.continuousOn ⟨hle, hR0.le⟩
  have hc_norm : ‖(c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_mem.1]; exact hc_mem.2.trans hz.2
  exact hR_disk (c : ℂ) hc_norm (by simpa [hc_zero] using R.eval_map_apply (algebraMap ℝ ℂ) c)

end RootStabilityR
section OpenDiskStability
private lemma hasSum_multiset_prod_powerSeries {u : ℂ} {f_ser : ℂ → PowerSeries ℂ} {val : ℂ → ℂ} :
    ∀ (s : Multiset ℂ),
      (∀ ζ ∈ s, Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (f_ser ζ) * u ^ n‖) →
      (∀ ζ ∈ s, HasSum (fun n : ℕ ↦ PowerSeries.coeff n (f_ser ζ) * u ^ n) (val ζ)) →
      (Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (s.map f_ser).prod * u ^ n‖) ∧
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n (s.map f_ser).prod * u ^ n) (s.map val).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ _
    simp only [Multiset.map_zero, Multiset.prod_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_one, hn],
      (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by
        by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]⟩
  | cons a s ih =>
    intro hsum hval
    obtain ⟨hs_norm, hs_val⟩ := ih (fun ζ hζ ↦ hsum ζ (Multiset.mem_cons_of_mem hζ))
      (fun ζ hζ ↦ hval ζ (Multiset.mem_cons_of_mem hζ))
    have ha_norm := hsum a (Multiset.mem_cons_self _ _)
    have ha_val := hval a (Multiset.mem_cons_self _ _)
    have hprod_eq (n : ℕ) : PowerSeries.coeff n ((a ::ₘ s).map f_ser).prod * u ^ n =
        ∑ k ∈ Finset.range (n + 1), (PowerSeries.coeff k (f_ser a) * u ^ k) *
          (PowerSeries.coeff (n - k) (s.map f_ser).prod * u ^ (n - k)) := by
      rw [Multiset.map_cons, Multiset.prod_cons, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show u ^ n = u ^ k * u ^ (n - k) by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]]; ring
    have hnorm_sum : Summable fun n : ℕ ↦
        ‖PowerSeries.coeff n ((a ::ₘ s).map f_ser).prod * u ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [hprod_eq n]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le))
        (hasSum_sum_range_mul_of_summable_norm ha_norm.norm hs_norm.norm).summable
    have hcauchy := hasSum_sum_range_mul_of_summable_norm ha_norm hs_norm
    rw [ha_val.tsum_eq, hs_val.tsum_eq] at hcauchy
    refine ⟨hnorm_sum, ?_⟩
    have hsum_cons : HasSum
        (fun n : ℕ ↦ PowerSeries.coeff n ((a ::ₘ s).map f_ser).prod * u ^ n)
        (val a * (s.map val).prod) :=
      hcauchy.congr_fun fun n ↦ hprod_eq n
    simpa only [Multiset.map_cons, Multiset.prod_cons] using hsum_cons

private lemma millerWeight_open_disk_core {M_R : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {R : Polynomial ℝ} (hR0 : 0 < R.eval 0)
    (hR_disk : ∀ z : ℂ, ‖z‖ < 1 → (R.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hMR : R.natDegree + 1 ≤ M_R) :
    (Summable fun l : ℕ ↦ |millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ) l|) ∧
      (∀ u : ℂ, ‖u‖ < 1 →
        HasSum (fun l : ℕ ↦
            ((millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ) l : ℝ) : ℂ) * u ^ l)
          (((R.eval 0 ^ γ : ℝ) : ℂ) *
            ((R.map (algebraMap ℝ ℂ)).roots.map fun ζ : ℂ ↦ (1 - u * ζ⁻¹) ^ (γ : ℂ)).prod)) := by
  let R_C : Polynomial ℂ := R.map (algebraMap ℝ ℂ); let r0 : ℝ := R.eval 0
  have hroots_ge : ∀ ζ ∈ R_C.roots, 1 ≤ ‖ζ‖ := fun ζ hζ ↦ by
    by_contra hlt; push Not at hlt; exact hR_disk ζ hlt (Polynomial.isRoot_of_mem_roots hζ)
  let f_ser : ℂ → PowerSeries ℂ := fun ζ ↦
    PowerSeries.mk fun m ↦ algebraMap ℝ ℂ (grunwaldCoeff γ m) * (ζ⁻¹) ^ m
  let W_R : PowerSeries ℂ := PowerSeries.C ((r0 ^ γ : ℝ) : ℂ) * (R_C.roots.map f_ser).prod
  have hW_coeff := millerWeight_prod_series_rep γ hR0.ne' hMR
  have hc_sum : Summable fun l : ℕ ↦
      ‖PowerSeries.coeff l (PowerSeries.C ((r0 ^ γ : ℝ) : ℂ))‖ * (1 : ℝ) ^ l :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [PowerSeries.coeff_C, Finset.mem_singleton.not.mp hn]
  have hsum_abs : Summable fun l : ℕ ↦ |millerWeight (fun k ↦ R.coeff k) M_R γ (r0 ^ γ) l| := by
    refine (summable_norm_coeff_mul_pow zero_le_one hc_sum
      (summable_norm_coeff_multiset_prod f_ser R_C.roots zero_le_one fun ζ hζ ↦ ?_)).congr
        fun l ↦ by rw [hW_coeff l, Complex.norm_real, Real.norm_eq_abs, one_pow, mul_one]
    have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hroots_ge ζ hζ)
    refine (summable_abs_grunwaldCoeff hγ).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [f_ser, PowerSeries.coeff_mk, Complex.coe_algebraMap, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, one_pow, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hinv_le)
  refine ⟨hsum_abs, fun u hu ↦ ?_⟩
  have hlt (ζ : ℂ) (hζ : ζ ∈ R_C.roots) : ‖u * ζ⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv]
    exact (mul_le_of_le_one_right (norm_nonneg u)
      (inv_le_one_of_one_le₀ (hroots_ge ζ hζ))).trans_lt hu
  have hprod := hasSum_multiset_prod_powerSeries (u := u) (f_ser := f_ser)
    (val := fun ζ ↦ (1 - u * ζ⁻¹) ^ (γ : ℂ)) R_C.roots
    (fun ζ hζ ↦ (summable_norm_grunwaldCoeff_mul_pow γ (hlt ζ hζ)).congr fun n ↦ by
      simp only [f_ser, PowerSeries.coeff_mk, Complex.coe_algebraMap]
      rw [show (grunwaldCoeff γ n : ℂ) * ζ⁻¹ ^ n * u ^ n =
        (grunwaldCoeff γ n : ℂ) * (u * ζ⁻¹) ^ n by rw [mul_pow]; ring])
    (fun ζ hζ ↦ (hasSum_grunwaldCoeff γ (hlt ζ hζ)).congr_fun fun n ↦ by
      simp only [f_ser, PowerSeries.coeff_mk, Complex.coe_algebraMap]; rw [mul_pow]; ring)
  have hc_val : HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.C ((r0 ^ γ : ℝ) : ℂ)) * u ^ n)
      ((r0 ^ γ : ℝ) : ℂ) :=
    (hasSum_ite_eq (0 : ℕ) ((r0 ^ γ : ℝ) : ℂ)).congr_fun fun n ↦ by
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]
  have hc_norm : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.C ((r0 ^ γ : ℝ) : ℂ)) * u ^ n‖ :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [PowerSeries.coeff_C, Finset.mem_singleton.not.mp hn]
  have hprod_eq (l : ℕ) : PowerSeries.coeff l W_R * u ^ l =
      ∑ k ∈ Finset.range (l + 1),
        (PowerSeries.coeff k (PowerSeries.C ((r0 ^ γ : ℝ) : ℂ)) * u ^ k) *
          (PowerSeries.coeff (l - k) (R_C.roots.map f_ser).prod * u ^ (l - k)) := by
    rw [show W_R = PowerSeries.C ((r0 ^ γ : ℝ) : ℂ) * (R_C.roots.map f_ser).prod from rfl,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show u ^ l = u ^ k * u ^ (l - k) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]]; ring
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hc_norm hprod.1
  rw [hc_val.tsum_eq, hprod.2.tsum_eq] at hcauchy
  exact hcauchy.congr_fun fun l ↦ by rw [← hW_coeff l, hprod_eq l]

/-- Absolute summability of the J. C. P. Miller weights for any real polynomial $P$ with
$P(0) > 0$ and no roots in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$. -/
theorem summable_abs_millerWeight_of_open_disk {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {P : Polynomial ℝ} (hP0 : 0 < P.eval 0)
    (hP_disk : ∀ z : ℂ, ‖z‖ < 1 → (P.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hN : P.natDegree + 1 ≤ N) :
    Summable fun k : ℕ ↦
      |millerWeight (fun j ↦ P.coeff j) N γ ((P.eval 0) ^ γ) k| :=
  (millerWeight_open_disk_core hγ hP0 hP_disk hN).1
/-- Complex product formula for the J. C. P. Miller generating series on the open unit disk
$\|u\| < 1$ when $P(0) > 0$ and $P$ has no roots in the open unit disk. -/
theorem hasSum_millerWeight_complex_mul_pow_of_open_disk {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {P : Polynomial ℝ} (hP0 : 0 < P.eval 0)
    (hP_disk : ∀ z : ℂ, ‖z‖ < 1 → (P.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hN : P.natDegree + 1 ≤ N) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((millerWeight (fun j ↦ P.coeff j) N γ ((P.eval 0) ^ γ) k : ℝ) : ℂ) * u ^ k)
      (((P.eval 0 ^ γ : ℝ) : ℂ) *
        ((P.map (algebraMap ℝ ℂ)).roots.map fun ζ : ℂ ↦ (1 - u * ζ⁻¹) ^ (γ : ℂ)).prod) :=
  (millerWeight_open_disk_core hγ hP0 hP_disk hN).2 u hu
/-- Positivity of $P(z)$ on $[0, 1)$ when $P(0) > 0$ and $P$ has no roots in the open unit disk. -/
theorem eval_pos_of_mem_Ico_of_map_eval_ne_zero {P : Polynomial ℝ} (hP0 : 0 < P.eval 0)
    (hP_disk : ∀ z : ℂ, ‖z‖ < 1 → (P.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) : 0 < P.eval z := by
  by_contra hle; push Not at hle
  obtain ⟨c, hc_mem, hc_zero⟩ :=
    intermediate_value_Icc' hz.1 P.continuous.continuousOn ⟨hle, hP0.le⟩
  have hc_norm : ‖(c : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_mem.1]
    exact hc_mem.2.trans_lt hz.2
  exact hP_disk (c : ℂ) hc_norm (by simpa [hc_zero] using P.eval_map_apply (algebraMap ℝ ℂ) c)
end OpenDiskStability
section CauchyProductAndGeneratingSeries
/-- Cauchy-product factorization of `millerWeight` for $P(X) = (1 - X)^d R(X)$. -/
theorem millerWeight_eq_sum_grunwaldCoeff_mul {d N M_R : ℕ} (hd : 1 ≤ d) (α : ℝ)
    {P R : Polynomial ℝ} (hPR : P = (1 - Polynomial.X) ^ d * R) (hR0 : 0 < R.eval 0)
    (hN : P.natDegree + 1 ≤ N) (hMR : R.natDegree + 1 ≤ M_R) (k : ℕ) :
    millerWeight (fun j ↦ P.coeff j) N (α / d) ((P.eval 0) ^ (α / d)) k =
      ∑ j ∈ Finset.range (k + 1), grunwaldCoeff α j *
        millerWeight (fun j ↦ R.coeff j) M_R (α / d) ((R.eval 0) ^ (α / d)) (k - j) := by
  let q := millerWeight (fun j ↦ R.coeff j) M_R (α / d) ((R.eval 0) ^ (α / d))
  let W₁ : PowerSeries ℝ := PowerSeries.mk (grunwaldCoeff α)
  let Q : PowerSeries ℝ := PowerSeries.mk q
  have hP0_eq : P.eval 0 = R.eval 0 := by simp [hPR]
  have hQ_ode := (ode_iff_of_natDegree_lt hMR (by rw [coeff_zero_eq_eval_zero]; exact hR0.ne')
    (α / d) ((R.eval 0) ^ (α / d)) Q).mpr fun m ↦ PowerSeries.coeff_mk m q
  have hW₁_lin : (1 - (PowerSeries.X : PowerSeries ℝ)) * PowerSeries.derivative W₁ =
      α • PowerSeries.derivative (1 - (PowerSeries.X : PowerSeries ℝ)) * W₁ := by
    have h1 := ode_linearFactor (K := ℝ) α 1; dsimp only at h1
    have hW_eq : (PowerSeries.mk fun m ↦ grunwaldCoeff α m * (1 : ℝ) ^ m) = W₁ := by
      ext m; simp [W₁]
    simpa only [map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply, hW_eq] using h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hW₁_ode : (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℝ) : PowerSeries ℝ) *
      PowerSeries.derivative W₁ = (α / ((m + 1 : ℕ) : ℝ)) •
        PowerSeries.derivative (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℝ) : PowerSeries ℝ) *
          W₁ := by
    rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      PowerSeries.derivative_pow, Nat.add_sub_cancel, pow_succ, mul_assoc, hW₁_lin]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, ← map_natCast PowerSeries.C (m + 1)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hC : PowerSeries.C (α / ((m + 1 : ℕ) : ℝ)) * PowerSeries.C ((m + 1 : ℕ) : ℝ) =
        PowerSeries.C α := by rw [← map_mul, div_mul_cancel₀ _ hm1]
    linear_combination -((1 - (PowerSeries.X : PowerSeries ℝ)) ^ m *
      PowerSeries.derivative (1 - PowerSeries.X) * W₁) * hC
  have hprod_ode : (P : PowerSeries ℝ) * PowerSeries.derivative (W₁ * Q) =
      (α / ((m + 1 : ℕ) : ℝ)) • ((Polynomial.derivative P : Polynomial ℝ) : PowerSeries ℝ) *
        (W₁ * Q) := by
    rw [← PowerSeries.derivative_coe, hPR, Polynomial.coe_mul]
    exact ode_mul hW₁_ode (by rw [PowerSeries.derivative_coe]; exact hQ_ode.2)
  have hprod_const : PowerSeries.constantCoeff (W₁ * Q) =
      (P.eval 0) ^ (α / ((m + 1 : ℕ) : ℝ)) := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ_ode.1, hP0_eq]; simp [W₁]
  rw [← (ode_iff_of_natDegree_lt hN (by rw [coeff_zero_eq_eval_zero, hP0_eq]; exact hR0.ne')
      (α / ((m + 1 : ℕ) : ℝ)) ((P.eval 0) ^ (α / ((m + 1 : ℕ) : ℝ))) (W₁ * Q)).mp
      ⟨hprod_const, hprod_ode⟩ k,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [W₁, Q, PowerSeries.coeff_mk, Nat.succ_eq_add_one]; rfl

/-- Non-negativity of $P(z) = (1 - z)^d R(z)$ on $[0, 1]$ for root-stable $R$ with $R(0) > 0$. -/
theorem eval_nonneg_of_mem_Icc_of_eq_one_sub_X_pow_mul {d : ℕ} {P R : Polynomial ℝ}
    (hPR : P = (1 - Polynomial.X) ^ d * R) (hR0 : 0 < R.eval 0)
    (hR_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → (R.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ P.eval z := by
  rw [hPR, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) d)
    (eval_pos_of_mem_Icc_of_map_eval_ne_zero hR0 hR_disk hz).le

private lemma hasSum_poly_mul_powerSeries (S : Polynomial ℝ) (F : PowerSeries ℝ) (y : ℝ)
    (hF : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m F * y ^ m‖) :
    HasSum (fun m : ℕ ↦ PowerSeries.coeff m ((S : PowerSeries ℝ) * F) * y ^ m)
      (S.eval y * ∑' m : ℕ, PowerSeries.coeff m F * y ^ m) := by
  have hS_hasSum : HasSum (fun k : ℕ ↦ S.coeff k * y ^ k) (S.eval y) := by
    rw [S.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [S.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega), zero_mul]
  have hS_norm : Summable fun k : ℕ ↦ ‖S.coeff k * y ^ k‖ :=
    summable_of_ne_finset_zero (s := Finset.range (S.natDegree + 1)) fun k hk ↦ by
      rw [S.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega), zero_mul, norm_zero]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hS_norm hF
  rw [hS_hasSum.tsum_eq] at hcauchy
  refine hcauchy.congr_fun fun m ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Polynomial.coeff_coe, show y ^ m = y ^ k * y ^ (m - k) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]]; ring

/-- Generating-series identity $\sum_{k=0}^\infty w_k z^k = P(z)^\gamma$ on $[0, 1)$ when
$P(0) > 0$ and $P$ has no roots in the open unit disk. -/
theorem hasSum_millerWeight_mul_pow_of_mem_Ico {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {P : Polynomial ℝ} (hP0 : 0 < P.eval 0)
    (hP_disk : ∀ z : ℂ, ‖z‖ < 1 → (P.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hN : P.natDegree + 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    HasSum
      (fun k : ℕ ↦ millerWeight (fun j ↦ P.coeff j) N γ ((P.eval 0) ^ γ) k * z ^ k)
      ((P.eval z) ^ γ) := by
  let q := millerWeight (fun j ↦ P.coeff j) N γ ((P.eval 0) ^ γ)
  have hsum_abs := summable_abs_millerWeight_of_open_disk hγ hP0 hP_disk hN
  have hsum_1 : Summable fun l : ℕ ↦ |q l| * (1 : ℝ) ^ l := by simpa using hsum_abs
  let r₁ : ℝ := (1 + z) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [hz.1]
  have hr₁_nn : 0 ≤ r₁ := hr₁_pos.le
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith [hz.2]
  have hz_lt_r₁ : z < r₁ := by dsimp [r₁]; linarith [hz.2]
  have hsum_q (y : ℝ) (hy : |y| ≤ r₁) : Summable fun l : ℕ ↦ ‖q l * y ^ l‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (hy.trans hr₁_lt.le))) hsum_abs
  have hsum_dq : Summable fun l : ℕ ↦ |q (l + 1)| * ((l + 1 : ℕ) : ℝ) * r₁ ^ l := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
      (((summable_nat_add_iff 1).mpr
        (summable_pow_mul_abs_mul_pow hr₁_nn hr₁_lt hsum_1 1)).mul_left r₁⁻¹)
    dsimp only [q]
    have h1 : ((l + 1 : ℕ) : ℝ) ≤ (1 + ((l + 1 : ℕ) : ℝ)) ^ 1 := by rw [pow_one]; linarith
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (by positivity)).trans (le_of_eq ?_); rw [pow_succ' r₁ l]; field_simp
  let Q_fn : ℝ → ℝ := fun y ↦ ∑' l : ℕ, q l * y ^ l
  have hQ_split (y : ℝ) (hy : |y| ≤ r₁) : Q_fn y = q 0 + ∑' l : ℕ, q (l + 1) * y ^ (l + 1) := by
    have hs := ((hasSum_nat_add_iff' 1).mpr (hsum_q y hy).of_norm.hasSum).tsum_eq
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hs; linarith
  have hQ_deriv (y : ℝ) (hy : y ∈ Set.Ioo (-r₁) r₁) :
      HasDerivAt Q_fn (∑' l : ℕ, q (l + 1) * ((l + 1 : ℕ) : ℝ) * y ^ l) y := by
    have hd := (hasDerivAt_const y (q 0)).add <|
      hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r₁) r₁)
        (g := fun l t ↦ q (l + 1) * t ^ (l + 1))
        (g' := fun l t ↦ q (l + 1) * ((l + 1 : ℕ) : ℝ) * t ^ l)
        hsum_dq isOpen_Ioo isPreconnected_Ioo
        (fun l x _ ↦ by simpa only [Nat.add_sub_cancel, ← mul_assoc] using
          (hasDerivAt_pow (l + 1) x).const_mul (q (l + 1)))
        (fun l x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (l + 1)), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) l) (by positivity))
        (y₀ := 0) (by constructor <;> linarith [hz.1])
        ((summable_nat_add_iff 1).mpr (hsum_q 0 (by simp; linarith)).of_norm) hy
    rw [zero_add] at hd; refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
    exact hQ_split x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
  let Q_ps : PowerSeries ℝ := PowerSeries.mk q
  have hQ_ps_ode := (ode_iff_of_natDegree_lt hN (by rw [coeff_zero_eq_eval_zero]; exact hP0.ne')
    γ ((P.eval 0) ^ γ) Q_ps).mpr fun m ↦ PowerSeries.coeff_mk m q
  have hode_eval (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) z) :
      P.eval y * (∑' l : ℕ, q (l + 1) * ((l + 1 : ℕ) : ℝ) * y ^ l) =
        γ * (Polynomial.derivative P).eval y * Q_fn y := by
    have hy_abs : |y| ≤ r₁ := by rw [abs_of_nonneg hy.1]; linarith [hy.2]
    have hdQ_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (f := fun m ↦ |q (m + 1)| * ((m + 1 : ℕ) : ℝ) * r₁ ^ m)
      (g := fun m ↦ ‖PowerSeries.coeff m (PowerSeries.derivative Q_ps) * y ^ m‖)
      (fun m ↦ by
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), abs_pow,
          ← Nat.cast_add_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs m) (by positivity))
      hsum_dq
    have heq_ps : (P : PowerSeries ℝ) * PowerSeries.derivative Q_ps =
        ((Polynomial.C γ * Polynomial.derivative P : Polynomial ℝ) : PowerSeries ℝ) * Q_ps := by
      rw [Polynomial.coe_mul, Polynomial.coe_C, ← PowerSeries.algebraMap_eq, ← Algebra.smul_def]
      exact hQ_ps_ode.2
    have htsum := (hasSum_poly_mul_powerSeries P (PowerSeries.derivative Q_ps) y hdQ_sum).unique
      (heq_ps ▸ hasSum_poly_mul_powerSeries (Polynomial.C γ * Polynomial.derivative P) Q_ps y
        (by simpa only [Q_ps, PowerSeries.coeff_mk] using hsum_q y hy_abs))
    simp only [Q_ps, PowerSeries.coeff_derivative, PowerSeries.coeff_mk, eval_mul, eval_C] at htsum
    simpa only [Q_fn, Nat.cast_add, Nat.cast_one] using htsum
  let H_fn : ℝ → ℝ := fun y ↦ Q_fn y * (P.eval y) ^ (-γ)
  have hH_deriv (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) z) : HasDerivAt H_fn 0 y := by
    have hPy_pos : 0 < P.eval y :=
      eval_pos_of_mem_Ico_of_map_eval_ne_zero hP0 hP_disk ⟨hy.1, hy.2.trans_lt hz.2⟩
    refine ((hQ_deriv y ⟨by linarith [hy.1, hr₁_pos], hy.2.trans_lt hz_lt_r₁⟩).mul
      ((P.hasDerivAt y).rpow_const (p := -γ) (Or.inl hPy_pos.ne'))).congr_deriv ?_
    have hsum_exp : (1 : ℝ) + (-γ - 1) = -γ := by ring
    rw [show (P.eval y) ^ (-γ) = P.eval y * (P.eval y) ^ (-γ - 1) by
      rw [← hsum_exp, Real.rpow_add hPy_pos, Real.rpow_one, hsum_exp],
      show (∑' l : ℕ, q (l + 1) * ((l + 1 : ℕ) : ℝ) * y ^ l) *
          (P.eval y * (P.eval y) ^ (-γ - 1)) +
          Q_fn y * ((Polynomial.derivative P).eval y * -γ * (P.eval y) ^ (-γ - 1)) =
        (P.eval y * (∑' l : ℕ, q (l + 1) * ((l + 1 : ℕ) : ℝ) * y ^ l) -
          γ * (Polynomial.derivative P).eval y * Q_fn y) * (P.eval y) ^ (-γ - 1) by ring,
      hode_eval y hy, sub_self, zero_mul]
  have hH0 : H_fn 0 = 1 := by
    dsimp only [H_fn]; rw [hQ_split 0 (by simp; linarith)]
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero, q, millerWeight_zero,
      ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
  have hHz : H_fn z = 1 := by
    rcases hz.1.eq_or_lt with rfl | hz_pos
    · exact hH0
    · obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope H_fn (fun _ ↦ 0) hz_pos
        (fun y hy ↦ (hH_deriv y ⟨hy.1, hy.2⟩).continuousAt.continuousWithinAt)
        fun y hy ↦ hH_deriv y ⟨hy.1.le, hy.2.le⟩
      linarith [(div_eq_zero_iff.mp hc_eq.symm).resolve_right (sub_ne_zero.mpr hz_pos.ne'), hH0]
  have hPz_pos : 0 < P.eval z := eval_pos_of_mem_Ico_of_map_eval_ne_zero hP0 hP_disk hz
  have hm := congr_arg (· * (P.eval z) ^ γ) hHz; dsimp only [H_fn] at hm
  rw [mul_assoc, ← Real.rpow_add hPz_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
  rw [← hm]; exact ((hsum_q z (by rw [abs_of_nonneg hz.1]; exact hz_lt_r₁.le)).of_norm).hasSum

/-- Closed-form `tsum` identity on $[0, 1)$ when $P(0) > 0$ and $P$ has no roots in the open
unit disk. -/
theorem tsum_millerWeight_mul_pow_eq_eval_rpow_of_mem_Ico {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {P : Polynomial ℝ} (hP0 : 0 < P.eval 0)
    (hP_disk : ∀ z : ℂ, ‖z‖ < 1 → (P.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hN : P.natDegree + 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    (∑' k : ℕ, millerWeight (fun j ↦ P.coeff j) N γ ((P.eval 0) ^ γ) k * z ^ k) =
      (P.eval z) ^ γ :=
  (hasSum_millerWeight_mul_pow_of_mem_Ico hγ hP0 hP_disk hN hz).tsum_eq
private lemma hasSum_millerWeight_R_mul_pow {M_R : ℕ} {γ : ℝ} (hγ : 0 < γ) {R : Polynomial ℝ}
    (hR0 : 0 < R.eval 0)
    (hR_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → (R.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hMR : R.natDegree + 1 ≤ M_R) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun l : ℕ ↦ millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ) l * z ^ l)
      ((R.eval z) ^ γ) := by
  have hR_open : ∀ ζ : ℂ, ‖ζ‖ < 1 → (R.map (algebraMap ℝ ℂ)).eval ζ ≠ 0 :=
    fun ζ hζ ↦ hR_disk ζ hζ.le
  rcases hz.2.lt_or_eq with hz_lt | rfl
  · exact hasSum_millerWeight_mul_pow_of_mem_Ico hγ hR0 hR_open hMR ⟨hz.1, hz_lt⟩
  · let q := millerWeight (fun k ↦ R.coeff k) M_R γ ((R.eval 0) ^ γ)
    have hq_abs := summable_abs_millerWeight_of_open_disk hγ hR0 hR_open hMR
    let ρ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ)
    have hρ_mem (n : ℕ) : ρ n ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ?_, sub_lt_self 1 (by positivity)⟩
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 2)
    have hρ_lim : Tendsto ρ atTop (𝓝 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))
      simpa [ρ] using hsub
    have hlhs : Tendsto (fun n : ℕ ↦ ∑' l : ℕ, q l * (ρ n) ^ l) atTop
        (𝓝 (∑' l : ℕ, q l * (1 : ℝ) ^ l)) :=
      tendsto_tsum_of_dominated_convergence hq_abs
        (fun l ↦ (continuous_const.mul (continuous_pow l)).tendsto _ |>.comp hρ_lim)
        (Eventually.of_forall fun n l ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hρ_mem n).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hρ_mem n).1 (hρ_mem n).2.le))
    have hR1 : 0 < R.eval 1 :=
      eval_pos_of_mem_Icc_of_map_eval_ne_zero hR0 hR_disk ⟨zero_le_one, le_rfl⟩
    have hrhs : Tendsto (fun n : ℕ ↦ (R.eval (ρ n)) ^ γ) atTop (𝓝 ((R.eval 1) ^ γ)) :=
      (ContinuousAt.comp (g := fun x : ℝ ↦ x ^ γ) (f := fun t : ℝ ↦ R.eval t)
        (Real.continuousAt_rpow_const (R.eval 1) γ (Or.inl hR1.ne'))
        R.continuous.continuousAt).tendsto.comp hρ_lim
    have h1_sum : Summable fun l : ℕ ↦ q l * (1 : ℝ) ^ l := by simpa using hq_abs.of_abs
    rw [← tendsto_nhds_unique (hlhs.congr fun n ↦
      (hasSum_millerWeight_mul_pow_of_mem_Ico hγ hR0 hR_open hMR (hρ_mem n)).tsum_eq) hrhs]
    exact h1_sum.hasSum

private lemma summable_grunwald_and_R_on_Icc {α γ : ℝ} (hα : 0 < α) {R : Polynomial ℝ}
    (hR0 : 0 < R.eval 0)
    (hR_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → (R.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ ‖grunwaldCoeff α j * z ^ j‖) ∧ Summable (fun l : ℕ ↦
      ‖millerWeight (fun j ↦ R.coeff j) (R.natDegree + 1) γ ((R.eval 0) ^ γ) l * z ^ l‖) := by
  obtain ⟨r, hr1, hsum_r⟩ := exists_gt_one_summable_abs_millerWeight_mul_pow γ hR0 hR_disk le_rfl
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_abs_grunwaldCoeff hα),
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hsum_r⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 (hz.2.trans hr1.le) l) (abs_nonneg _)
variable {d N : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) {P R : Polynomial ℝ}
  (hPR : P = (1 - Polynomial.X) ^ d * R) (hR0 : 0 < R.eval 0)
  (hR_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → (R.map (algebraMap ℝ ℂ)).eval z ≠ 0) (hN : P.natDegree + 1 ≤ N)
include hd hα hPR hR0 hR_disk hN in
/-- Absolute summability on $[0, 1]$ of the J. C. P. Miller series for $P(z) = (1 - z)^d R(z)$. -/
theorem summable_abs_millerWeight_mul_pow_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun k : ℕ ↦
      |millerWeight (fun j ↦ P.coeff j) N (α / d) ((P.eval 0) ^ (α / d)) k| * z ^ k := by
  obtain ⟨hg_n, hq_n⟩ := summable_grunwald_and_R_on_Icc (γ := α / d) hα hR0 hR_disk hz
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hz.1 k))
    (fun k ↦ ?_) (hasSum_sum_range_mul_of_summable_norm hg_n.norm hq_n.norm).summable
  rw [millerWeight_eq_sum_grunwaldCoeff_mul hd α hPR hR0 hN le_rfl k]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
    (pow_nonneg hz.1 k)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg hz.1, show z ^ k = z ^ j * z ^ (k - j) by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hj)]]; ring
include hd hα hPR hR0 hR_disk hN in
/-- Generating-series identity $\sum_{k=0}^\infty w_k z^k = P(z)^{\alpha / d}$ on $[0, 1]$. -/
theorem hasSum_millerWeight_mul_pow_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum
      (fun k : ℕ ↦ millerWeight (fun j ↦ P.coeff j) N (α / d) ((P.eval 0) ^ (α / d)) k * z ^ k)
      ((P.eval z) ^ (α / d)) := by
  obtain ⟨hg_norm, hq_norm⟩ := summable_grunwald_and_R_on_Icc (γ := α / d) hα hR0 hR_disk hz
  have hg_hasSum : HasSum (fun j : ℕ ↦ grunwaldCoeff α j * z ^ j) ((1 - z) ^ α) := by
    rcases hz.2.lt_or_eq with hz_lt | rfl
    · exact hasSum_grunwaldCoeff_real α (by rw [abs_of_nonneg hz.1]; exact hz_lt)
    · simpa only [one_pow, mul_one, sub_self, Real.zero_rpow hα.ne'] using
        hasSum_grunwaldCoeff_one hα
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hg_norm hq_norm
  rw [hg_hasSum.tsum_eq,
    (hasSum_millerWeight_R_mul_pow (by positivity) hR0 hR_disk le_rfl hz).tsum_eq] at hcauchy
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hRz : 0 < R.eval z := eval_pos_of_mem_Icc_of_map_eval_ne_zero hR0 hR_disk hz
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : (1 - z) ^ α * (R.eval z) ^ (α / d) = (P.eval z) ^ (α / d) := by
    rw [show (1 - z) ^ α = ((1 - z) ^ d) ^ (α / d) by
      rw [← Real.rpow_natCast (1 - z) d, ← Real.rpow_mul h1z, mul_div_cancel₀ _ hd_ne],
      ← Real.mul_rpow (pow_nonneg h1z d) hRz.le, hPR, eval_mul, eval_pow, eval_sub, eval_one,
      eval_X]
  rw [hval] at hcauchy
  refine hcauchy.congr_fun fun k ↦ ?_
  rw [millerWeight_eq_sum_grunwaldCoeff_mul hd α hPR hR0 hN le_rfl k, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [show z ^ k = z ^ j * z ^ (k - j) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hj)]]; ring
include hd hα hPR hR0 hR_disk hN in
/-- Closed-form `tsum` identity on $[0, 1]$ for $P(z) = (1 - z)^d R(z)$. -/
theorem tsum_millerWeight_mul_pow_eq_eval_rpow {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∑' k : ℕ, millerWeight (fun j ↦ P.coeff j) N (α / d) ((P.eval 0) ^ (α / d)) k * z ^ k) =
      (P.eval z) ^ (α / d) :=
  (hasSum_millerWeight_mul_pow_of_mem_Icc hd hα hPR hR0 hR_disk hN hz).tsum_eq
end CauchyProductAndGeneratingSeries
/-! ### Normalized Symbol $G(z)$ Expansion and Error Coefficients -/
section NormalizedSymbolMoments
/-- Shifted exponential Taylor moment $b_k = \frac{1}{k!} \sum_{j=0}^{N-1} (\lambda - j)^k \beta_j$.
-/
noncomputable def taylorMoment {K : Type*} [Field K] {N : ℕ} (lam : K) (β : Fin N → K)
    (k : ℕ) : K :=
  (k.factorial : K)⁻¹ * ∑ j : Fin N, (lam - ((j : ℕ) : K)) ^ k * β j
lemma taylorMoment_def {K : Type*} [Field K] {N : ℕ} (lam : K) (β : Fin N → K) (k : ℕ) :
    taylorMoment lam β k =
      (k.factorial : K)⁻¹ * ∑ j : Fin N, (lam - ((j : ℕ) : K)) ^ k * β j := by rfl
@[simp, grind =]
lemma taylorMoment_zero {K : Type*} [Field K] {N : ℕ} (lam : K) (β : Fin N → K) :
    taylorMoment lam β 0 = ∑ j : Fin N, β j := by simp [taylorMoment]
/-- Convergent power-series expansion of $(\sum_{j=0}^{N-1} \beta_j e^{-jz}) e^{\lambda z}$. -/
theorem hasSum_taylorMoment_mul_pow {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (z : ℝ) :
    HasSum (fun k : ℕ ↦ taylorMoment lam β k * z ^ k)
      ((∑ j : Fin N, β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z)) := by
  have hexp (j : Fin N) :
      HasSum (fun k : ℕ ↦ β j * (((lam - ((j : ℕ) : ℝ)) * z) ^ k / (k.factorial : ℝ)))
        (β j * Real.exp ((lam - ((j : ℕ) : ℝ)) * z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((lam - ((j : ℕ) : ℝ)) * z)).mul_left (β j)
  have hsum := hasSum_sum (s := Finset.univ) fun j _ ↦ hexp j
  rw [show (∑ j : Fin N, β j * Real.exp ((lam - ((j : ℕ) : ℝ)) * z)) =
      (∑ j : Fin N, β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [taylorMoment_def, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, div_eq_mul_inv]; ring

/-- Exponential-polynomial `tsum` identity
$(\sum_{j=0}^{N-1} \beta_j e^{-jz}) e^{\lambda z} = \sum_{k=0}^\infty b_k z^k$. -/
theorem sum_mul_exp_eq_tsum_taylorMoment {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (z : ℝ) :
    (∑ j : Fin N, β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z) =
      ∑' k : ℕ, taylorMoment lam β k * z ^ k :=
  (hasSum_taylorMoment_mul_pow lam β z).tsum_eq.symm

private lemma summable_norm_taylorMoment_mul_pow {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (R_rad : ℝ) :
    Summable fun k : ℕ ↦ |taylorMoment lam β k| * |R_rad| ^ k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_sum (s := Finset.univ) fun j : Fin N ↦ fun _ ↦
      (Real.summable_pow_div_factorial (|lam - ((j : ℕ) : ℝ)| * |R_rad|)).mul_left |β j|)
  rw [taylorMoment_def, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (by positivity)) (by positivity)).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow, mul_pow, div_eq_mul_inv]; ring

private lemma partialSum_eq_sum_coeff (q : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (z : ℝ) :
    q.partialSum n z = ∑ l ∈ Finset.range n, q.coeff l * z ^ l := by
  rw [FormalMultilinearSeries.partialSum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [q.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

private lemma poly_coeff_eq_zero_of_isBigO {M : ℕ} {c : ℕ → ℝ}
    (h : (fun z : ℝ ↦ ∑ l ∈ Finset.range (M + 1), c l * z ^ l) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ (M + 1))) : ∀ l ≤ M, c l = 0 := by
  intro l hl; induction l using Nat.strong_induction_on with | ind l ih =>
  have hsplit (z : ℝ) : ∑ k ∈ Finset.range (M + 1), c k * z ^ k =
      c l * z ^ l + z ^ (l + 1) * ∑ k ∈ Finset.Ico (l + 1) (M + 1), c k * z ^ (k - (l + 1)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hl), Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk; rw [ih k hk_lt (hk_lt.le.trans hl), zero_mul]),
      zero_add, Finset.mul_sum]
    exact congr_arg (c l * z ^ l + ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [show z ^ k = z ^ (l + 1) * z ^ (k - (l + 1)) by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1]]; ring)
  obtain ⟨C, hC⟩ := h.bound
  have hc1 : Continuous fun z : ℝ ↦
      c l + z * ∑ k ∈ Finset.Ico (l + 1) (M + 1), c k * z ^ (k - (l + 1)) := by fun_prop
  have hc2 : Continuous fun z : ℝ ↦ C * z ^ (M + 1 - l) := by fun_prop
  have hlim1 : Tendsto (fun z : ℝ ↦
      c l + z * ∑ k ∈ Finset.Ico (l + 1) (M + 1), c k * z ^ (k - (l + 1))) (𝓝[>] 0) (𝓝 (c l)) := by
    simpa using hc1.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun z : ℝ ↦ C * z ^ (M + 1 - l)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : M + 1 - l ≠ 0)] using hc2.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim1 (squeeze_zero_norm' ?_ hlim2)
  filter_upwards [hC, self_mem_nhdsWithin] with z hz hz_pos
  have hz_p : 0 < z := hz_pos; have hpow_pos : 0 < z ^ l := pow_pos hz_p l
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hz_p (M + 1))] at hz
  have heq_p : z ^ l * (c l + z * ∑ k ∈ Finset.Ico (l + 1) (M + 1), c k * z ^ (k - (l + 1))) =
      ∑ k ∈ Finset.range (M + 1), c k * z ^ k := by rw [hsplit z]; ring
  rw [Real.norm_eq_abs]; refine le_of_mul_le_mul_left ?_ hpow_pos
  rw [← abs_of_pos hpow_pos, ← abs_mul, heq_p, abs_of_pos hpow_pos, mul_left_comm, ← pow_add,
    Nat.add_sub_of_le (by omega)]; exact hz

private lemma isBigO_sub_sum_coeff_nhdsGT {f : ℝ → ℝ} {q : FormalMultilinearSeries ℝ ℝ ℝ}
    (hq : HasFPowerSeriesAt f q 0) (K : ℕ) :
    (fun z : ℝ ↦ f z - ∑ l ∈ Finset.range K, q.coeff l * z ^ l) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ K) := by
  refine ((hq.isBigO_sub_partialSum_pow K).mono nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun z ↦ by dsimp only; rw [zero_add, partialSum_eq_sum_coeff]) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_pos : 0 < z := hz; rw [Real.norm_of_nonneg hz_pos.le]

private noncomputable def shiftedCoeff {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (d l : ℕ) : ℝ :=
  if l = 0 then 0 else taylorMoment lam β (l + d)

private noncomputable def shiftedTail {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (d : ℕ) (z : ℝ) : ℝ :=
  ∑' l : ℕ, shiftedCoeff lam β d l * z ^ l

private lemma shiftedTail_zero {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (d : ℕ) :
    shiftedTail lam β d 0 = 0 := by
  simp only [shiftedTail]; rw [tsum_eq_single 0 (fun l hl ↦ by simp [hl])]; simp [shiftedCoeff]

private lemma hasFPowerSeriesOnBall_shiftedTail {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (d : ℕ) :
    HasFPowerSeriesOnBall (shiftedTail lam β d)
      (FormalMultilinearSeries.ofScalars ℝ (shiftedCoeff lam β d)) 0 ⊤ := by
  have hdom (y : ℝ) : Summable fun l : ℕ ↦ |shiftedCoeff lam β d l| * |y| ^ l := by
    have h1 : Summable fun l : ℕ ↦ |taylorMoment lam β (l + d)| * |y| ^ (l + d) := by
      simpa only [abs_abs] using
        (summable_nat_add_iff d).mpr (summable_norm_taylorMoment_mul_pow lam β y)
    by_cases hy : y = 0
    · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [hy, zero_pow (Finset.mem_singleton.not.mp hn)]
    · have hy_ne : |y| ^ d ≠ 0 := (pow_pos (abs_pos.mpr hy) d).ne'
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (h1.mul_left (|y| ^ d)⁻¹)
      dsimp only [shiftedCoeff]; split_ifs
      · simp only [abs_zero, zero_mul]; positivity
      · refine le_of_eq ?_; rw [pow_add]; field_simp
  have hrad : (FormalMultilinearSeries.ofScalars ℝ (shiftedCoeff lam β d)).radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun R_rad ↦ (hdom R_rad).congr fun l ↦
      by rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
          abs_of_nonneg R_rad.coe_nonneg]
  refine ⟨hrad.ge, ENNReal.coe_lt_top, fun {y} _ ↦ ?_⟩
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, shiftedTail]
  exact (Summable.of_norm
    ((hdom y).congr fun l ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow])).hasSum

private lemma tendsto_shiftedTail_nhdsGT {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (d : ℕ) :
    Tendsto (shiftedTail lam β d) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (shiftedTail lam β d) (𝓝[>] 0) (𝓝 (shiftedTail lam β d 0)) :=
    (hasFPowerSeriesOnBall_shiftedTail lam β d).hasFPowerSeriesAt.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rwa [shiftedTail_zero] at ht

private lemma sum_mul_exp_eq_sum_range_add {N : ℕ} (lam : ℝ) (β : Fin N → ℝ) (d : ℕ) (z : ℝ) :
    (∑ j : Fin N, β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z) =
      (∑ k ∈ Finset.range d, taylorMoment lam β k * z ^ k) +
        z ^ d * (taylorMoment lam β d + shiftedTail lam β d z) := by
  have h1 := (hasSum_nat_add_iff' d).mpr (hasSum_taylorMoment_mul_pow lam β z)
  have hX_raw := (hasFPowerSeriesOnBall_shiftedTail lam β d).hasSum (y := z) (by simp)
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hX_raw
  have h0_has : HasSum (fun l : ℕ ↦ if l = 0 then z ^ d * taylorMoment lam β d else (0 : ℝ))
      (z ^ d * taylorMoment lam β d) := by simpa using hasSum_ite_eq (0 : ℕ) _
  have hdiff (l : ℕ) : (if l = 0 then z ^ d * taylorMoment lam β d else 0) +
      z ^ d * (shiftedCoeff lam β d l * z ^ l) = taylorMoment lam β (l + d) * z ^ (l + d) := by
    rcases eq_or_ne l 0 with rfl | hl
    · simp [shiftedCoeff, mul_comm]
    · simp only [shiftedCoeff, hl, ↓reduceIte, zero_add, pow_add]; ring
  have heq := (h1.congr_fun hdiff).unique (by simpa [mul_add] using h0_has.add (hX_raw.mul_left _))
  linarith

private lemma rpow_mul_pos_right (x : ℝ) {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    (x * t) ^ γ = x ^ γ * t ^ γ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg (mul_neg_of_neg_of_pos hx ht), Real.rpow_def_of_neg hx,
      Real.rpow_def_of_pos ht, Real.log_mul hx.ne ht.ne', add_mul, Real.exp_add]; ring
  · by_cases hγ : γ = 0 <;> simp [hγ, Real.zero_rpow]
  · exact Real.mul_rpow hx.le ht.le

private lemma eval_exp_neg_eq {N : ℕ} (β : Fin N → ℝ) (z : ℝ) :
    (∑ j : Fin N, β j * (Real.exp (-z)) ^ (j : ℕ)) =
      ∑ j : Fin N, β j * Real.exp (-((j : ℕ) : ℝ) * z) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_nat_mul, mul_comm]; ring_nf

private lemma normalizedSymbol_eq_div_pow_rpow {N : ℕ} {α : ℝ} (hα : 0 < α) {d : ℕ}
    (hd : 1 ≤ d) (r : ℝ) (β : Fin N → ℝ) {z : ℝ} (hz : 0 < z) :
    let lam := r * d / α
    z ^ (-α) * (∑ j : Fin N, β j * (Real.exp (-z)) ^ (j : ℕ)) ^ (α / d) * Real.exp (r * z) =
      (((∑ j : Fin N, β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z)) / z ^ d) ^
        (α / d) := by
  intro lam; have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_r : Real.exp (r * z) = (Real.exp (lam * z)) ^ (α / d) := by
    rw [← Real.exp_mul]; congr 1; dsimp [lam]; field_simp
  have hz_pow : z ^ (-α) = ((z ^ d)⁻¹) ^ (α / d) := by
    rw [Real.inv_rpow (pow_nonneg hz.le d), ← Real.rpow_natCast z d, ← Real.rpow_mul hz.le,
      mul_div_cancel₀ _ hd_ne, Real.rpow_neg hz.le]
  rw [eval_exp_neg_eq, hexp_r, hz_pow, mul_assoc, ← rpow_mul_pos_right _ (Real.exp_pos _) (α / d),
    mul_comm (((z ^ d)⁻¹) ^ (α / d)), ← rpow_mul_pos_right _ (inv_pos.mpr (pow_pos hz d)) (α / d),
    ← div_eq_mul_inv]

end NormalizedSymbolMoments

section NormalizedSymbolTheorems

variable {α : ℝ} (hα : 0 < α) {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) (r : ℝ)
  (β : Fin (p + d) → ℝ)

include hα hd hp in
/-- Sufficiency direction for normalized symbol consistency, analytic power-series expansion,
leading error coefficients for $p + d \le m < 2p + d$, quadratic endpoint formula at $m = 2p + d$,
and exactness when $\alpha = d$. -/
theorem exists_analytic_normalizedSymbol_expansion
    (hb : ∀ k < p + d, taylorMoment (r * d / α) β k = if k = d then 1 else 0) :
    let lam := r * d / α; let P_eval : ℝ → ℝ := fun z ↦ ∑ j : Fin (p + d), β j * z ^ (j : ℕ)
    (∀ᶠ z in 𝓝[>] 0, 0 < P_eval (Real.exp (-z))) ∧
      ∃ (a : ℕ → ℝ) (G_an : ℝ → ℝ),
        HasFPowerSeriesAt G_an (FormalMultilinearSeries.ofScalars ℝ a) 0 ∧
        ((fun z ↦ z ^ (-α) * (P_eval (Real.exp (-z))) ^ (α / d) * Real.exp (r * z)) =ᶠ[𝓝[>] 0]
          G_an) ∧ a 0 = 1 ∧ (∀ l, 1 ≤ l → l < p → a l = 0) ∧
        (∀ M : ℕ, (fun z ↦ z ^ (-α) * (P_eval (Real.exp (-z))) ^ (α / d) * Real.exp (r * z) -
            ∑ l ∈ Finset.range (M + 1), a l * z ^ l) =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (M + 1))) ∧
        (∀ m, p + d ≤ m → m < 2 * p + d → a (m - d) = (α / d) * taylorMoment lam β m) ∧
        a (2 * p) = (α / d) * taylorMoment lam β (2 * p + d) +
          ((α / d) * (α / d - 1) / 2) * (taylorMoment lam β (p + d)) ^ 2 ∧
        (α = (d : ℝ) → ∀ m ≥ p + d, a (m - d) = taylorMoment lam β m) := by
  intro lam P_eval
  let γ : ℝ := α / d; let c := shiftedCoeff lam β d; let X_fn := shiftedTail lam β d
  let G_an : ℝ → ℝ := fun z ↦ (1 + X_fn z) ^ γ
  let p_G := (binomialSeries ℝ γ).comp (FormalMultilinearSeries.ofScalars ℝ c)
  let a : ℕ → ℝ := p_G.coeff
  have hX_ser := hasFPowerSeriesOnBall_shiftedTail lam β d
  have hX_tend : Tendsto X_fn (𝓝 0) (𝓝 0) := by
    have ht := hX_ser.hasFPowerSeriesAt.continuousAt.tendsto; rwa [shiftedTail_zero] at ht
  have hc_zero (l : ℕ) (hl : l < p) : c l = 0 := by
    dsimp only [c, shiftedCoeff]; split_ifs
    · rfl
    · rw [hb (l + d) (by omega), ite_eq_right_iff]; omega
  have hH_eq (z : ℝ) :
      (∑ j : Fin (p + d), β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z) =
        z ^ d * (1 + X_fn z) := by
    rw [sum_mul_exp_eq_sum_range_add lam β d z, Finset.sum_eq_zero (fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      rw [hb k (by omega), ite_eq_right hk_lt.ne, zero_mul]), zero_add, hb d (by omega),
      ite_eq_left rfl]
  have hP_pos : ∀ᶠ z in 𝓝[>] 0, 0 < P_eval (Real.exp (-z)) := by
    have h1X_lim : Tendsto (fun z : ℝ ↦ 1 + X_fn z) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hX_tend
    filter_upwards [(h1X_lim.eventually (lt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hpos hz
    have hH_pos : 0 < z ^ d * (1 + X_fn z) := mul_pos (pow_pos hz d) hpos
    rw [← hH_eq z] at hH_pos; dsimp only [P_eval]; rw [eval_exp_neg_eq]
    exact (mul_pos_iff_of_pos_right (Real.exp_pos (lam * z))).mp hH_pos
  have hG_ser : HasFPowerSeriesAt G_an p_G 0 := by
    have hb_ser : HasFPowerSeriesAt (fun y : ℝ ↦ (1 + y) ^ γ) (binomialSeries ℝ γ) (X_fn 0) := by
      rw [show X_fn 0 = 0 from shiftedTail_zero lam β d]
      exact Real.one_add_rpow_hasFPowerSeriesOnBall_zero.hasFPowerSeriesAt
    exact hb_ser.comp hX_ser.hasFPowerSeriesAt
  have hG_ser' : HasFPowerSeriesAt G_an (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    have h_eq : FormalMultilinearSeries.ofScalars ℝ a = p_G := by
      ext n; simp [FormalMultilinearSeries.ofScalars, a]
    rwa [h_eq]
  have hG_ev : (fun z ↦ z ^ (-α) * (P_eval (Real.exp (-z))) ^ (α / d) * Real.exp (r * z)) =ᶠ[𝓝[>] 0]
      G_an := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_pos : 0 < z := hz
    rw [normalizedSymbol_eq_div_pow_rpow hα hd r β hz_pos, hH_eq z,
      mul_div_cancel_left₀ _ (pow_ne_zero d hz_pos.ne')]
  have hGan_O (M : ℕ) : (fun z ↦ G_an z - ∑ l ∈ Finset.range (M + 1), a l * z ^ l) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ (M + 1)) := isBigO_sub_sum_coeff_nhdsGT hG_ser (M + 1)
  have hG_O (M : ℕ) :
      (fun z ↦ z ^ (-α) * (P_eval (Real.exp (-z))) ^ (α / d) * Real.exp (r * z) -
        ∑ l ∈ Finset.range (M + 1), a l * z ^ l) =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (M + 1)) :=
    (hGan_O M).congr' (hG_ev.symm.sub EventuallyEq.rfl) EventuallyEq.rfl
  have hX_rem (K : ℕ) : (fun z : ℝ ↦ X_fn z - ∑ l ∈ Finset.range K, c l * z ^ l) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ K) := by
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using
      isBigO_sub_sum_coeff_nhdsGT hX_ser.hasFPowerSeriesAt K
  let a' : ℕ → ℝ := fun l ↦ (if l = 0 then 1 else 0) + γ * c l +
    (if l = 2 * p then (γ * (γ - 1) / 2) * (c p) ^ 2 else 0)
  have ha'_eq (l : ℕ) (hl : l ≤ 2 * p) : a l = a' l := by
    have hX_p : X_fn =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ p) :=
      (hX_rem p).congr' (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Finset.sum_eq_zero fun k hk ↦ by
          rw [hc_zero k (Finset.mem_range.mp hk), zero_mul], sub_zero]) EventuallyEq.rfl
    have hbin_ps (y : ℝ) : (binomialSeries ℝ γ).partialSum 3 y =
        1 + γ * y + (γ * (γ - 1) / 2) * y ^ 2 := by
      rw [partialSum_eq_sum_coeff]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hg2 := grunwaldCoeff_two γ; rw [grunwaldCoeff_def] at hg2
      have hc2 : Ring.choose γ 2 = γ * (γ - 1) / 2 := by
        linarith [show (-1 : ℝ) ^ 2 = 1 by norm_num]
      simp only [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, hc2,
        Ring.choose_zero_right, Ring.choose_one_right]; ring
    have hc1 : (fun z : ℝ ↦ G_an z - (1 + γ * X_fn z + (γ * (γ - 1) / 2) * (X_fn z) ^ 2))
        =O[𝓝[>] 0] (fun z : ℝ ↦ ‖X_fn z‖ ^ 3) := by
      simpa only [zero_add, hbin_ps, Function.comp_def, G_an] using
        (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := γ)
          |>.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3).comp_tendsto
          (tendsto_shiftedTail_nhdsGT lam β d)
    have hc2 : (fun z : ℝ ↦ ‖X_fn z‖ ^ 3) =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (p * 3)) := by
      simpa only [← pow_mul] using hX_p.norm_left.pow 3
    have hcomp_O : (fun z : ℝ ↦ G_an z - (1 + γ * X_fn z + (γ * (γ - 1) / 2) * (X_fn z) ^ 2))
        =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (2 * p + 1)) := by
      refine (hc1.trans hc2).trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      rw [Real.norm_of_nonneg (pow_nonneg hz.1.le _), Real.norm_of_nonneg (pow_nonneg hz.1.le _),
        one_mul]; exact pow_le_pow_of_le_one hz.1.le hz.2.le (by omega)
    have hX_p1 : (fun z : ℝ ↦ X_fn z - c p * z ^ p) =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (p + 1)) :=
      (hX_rem (p + 1)).congr' (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
          rw [hc_zero k (Finset.mem_range.mp hk), zero_mul], zero_add]) EventuallyEq.rfl
    have hX_sq : (fun z : ℝ ↦ (X_fn z) ^ 2 - (c p) ^ 2 * z ^ (2 * p)) =O[𝓝[>] 0]
        (fun z : ℝ ↦ z ^ (2 * p + 1)) := by
      have hsum_p := hX_p.add ((Asymptotics.isBigO_refl (fun z : ℝ ↦ z ^ p) _).const_mul_left (c p))
      simpa only [show ∀ z : ℝ, (X_fn z - c p * z ^ p) * (X_fn z + c p * z ^ p) =
          (X_fn z) ^ 2 - (c p) ^ 2 * z ^ (2 * p) from fun z ↦ by ring,
        show ∀ z : ℝ, z ^ (p + 1) * z ^ p = z ^ (2 * p + 1) from fun z ↦ by
          rw [← pow_add]; congr 1; omega] using hX_p1.mul hsum_p
    have ha'_O : (fun z : ℝ ↦ G_an z - ∑ k ∈ Finset.range (2 * p + 1), a' k * z ^ k)
        =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (2 * p + 1)) :=
      (hcomp_O.add (((hX_rem (2 * p + 1)).const_mul_left γ).add
        (hX_sq.const_mul_left (γ * (γ - 1) / 2)))).congr' (Eventually.of_forall fun z ↦ by
          dsimp only [a']; simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, lt_add_one, ↓reduceIte,
            pow_zero]
          rw [mul_sub γ (X_fn z), Finset.mul_sum,
            show ∑ k ∈ Finset.range (2 * p + 1), γ * c k * z ^ k =
              ∑ k ∈ Finset.range (2 * p + 1), γ * (c k * z ^ k) from
                Finset.sum_congr rfl fun _ _ ↦ by ring]; ring) EventuallyEq.rfl
    have hdiff_O : (fun z : ℝ ↦ ∑ k ∈ Finset.range (2 * p + 1), (a k - a' k) * z ^ k) =O[𝓝[>] 0]
        (fun z : ℝ ↦ z ^ (2 * p + 1)) :=
      (ha'_O.sub (hGan_O (2 * p))).congr' (Eventually.of_forall fun z ↦ by
        dsimp only; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring) EventuallyEq.rfl
    exact sub_eq_zero.mp (poly_coeff_eq_zero_of_isBigO hdiff_O l hl)
  refine ⟨hP_pos, a, G_an, hG_ser', hG_ev, ?_, ?_, hG_O, ?_, ?_, ?_⟩
  · rw [ha'_eq 0 (by omega)]; simp [a', c, shiftedCoeff, show (0 : ℕ) ≠ 2 * p by omega]
  · intro l hl1 hlp; rw [ha'_eq l (by omega)]
    simp [a', hc_zero l hlp, show l ≠ 0 by omega, show l ≠ 2 * p by omega]
  · intro m hm1 hm2; rw [ha'_eq (m - d) (by omega)]
    simp [a', c, shiftedCoeff, γ, show m - d ≠ 0 by omega, show m - d ≠ 2 * p by omega,
      Nat.sub_add_cancel (by omega : d ≤ m)]
  · rw [ha'_eq (2 * p) le_rfl]
    simp [a', c, shiftedCoeff, γ, show p ≠ 0 by omega, show 2 * p ≠ 0 by omega]
  · intro hαd m hm
    have hγ1 : γ = 1 := by simp [γ, hαd, Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]
    let M := m - d; let c1 : ℕ → ℝ := fun l ↦ (if l = 0 then 1 else 0) + c l
    have hc1_O : (fun z : ℝ ↦ G_an z - ∑ l ∈ Finset.range (M + 1), c1 l * z ^ l) =O[𝓝[>] 0]
        (fun z : ℝ ↦ z ^ (M + 1)) :=
      (hX_rem (M + 1)).congr' (Eventually.of_forall fun z ↦ by
        dsimp only [G_an, c1]; simp only [hγ1, Real.rpow_one, add_mul, Finset.sum_add_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ,
          ↓reduceIte, pow_zero]; ring) EventuallyEq.rfl
    have hdiff_M : (fun z : ℝ ↦ ∑ l ∈ Finset.range (M + 1), (a l - c1 l) * z ^ l) =O[𝓝[>] 0]
        (fun z : ℝ ↦ z ^ (M + 1)) :=
      (hc1_O.sub (hGan_O M)).congr' (Eventually.of_forall fun z ↦ by
        dsimp only; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring) EventuallyEq.rfl
    simpa [c1, c, shiftedCoeff, show M ≠ 0 by omega, M, Nat.sub_add_cancel (by omega : d ≤ m)]
      using sub_eq_zero.mp (poly_coeff_eq_zero_of_isBigO hdiff_M M le_rfl)

include hα hd in
private lemma taylorMoment_lt_d_eq_zero_of_tendsto
    (hG_lim : Tendsto (fun z : ℝ ↦ z ^ (-α) *
      (∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ)) ^ (α / d) * Real.exp (r * z))
        (𝓝[>] 0) (𝓝 1)) :
    ∀ k < d, taylorMoment (r * d / α) β k = 0 := by
  let lam := r * d / α; let γ := α / d
  have hγ_pos : 0 < γ := div_pos hα (Nat.cast_pos.mpr (by omega))
  let B : ℝ := max (2 ^ γ⁻¹) ((2 / Real.cos (γ * Real.pi)) ^ γ⁻¹)
  have hy_bdd (y : ℝ) (hlo : 1 / 2 ≤ y ^ γ) (hhi : y ^ γ ≤ 2) : |y| ≤ B := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.rpow_def_of_neg hy, ← Real.log_abs,
        ← Real.rpow_def_of_pos (abs_pos.mpr hy.ne)] at hlo hhi
      have hcos_pos : 0 < Real.cos (γ * Real.pi) := pos_of_mul_pos_right
        (lt_of_lt_of_le (by norm_num) hlo) (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne) γ).le
      have h1 := Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hcos_pos).mpr hhi)
        (inv_nonneg.mpr hγ_pos.le)
      rw [← Real.rpow_mul (abs_nonneg y), mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one] at h1
      exact h1.trans (le_max_right _ _)
    · rw [Real.zero_rpow hγ_pos.ne'] at hlo; norm_num at hlo
    · have h1 := Real.rpow_le_rpow (by positivity) hhi (inv_nonneg.mpr hγ_pos.le)
      rw [← Real.rpow_mul hy.le, mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one, ← abs_of_pos hy] at h1
      exact h1.trans (le_max_left _ _)
  let H : ℝ → ℝ := fun z ↦
    (∑ j : Fin (p + d), β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z)
  have hH_O : H =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ d) := by
    refine Asymptotics.isBigO_iff.mpr ⟨B, ?_⟩
    filter_upwards [hG_lim.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin] with z hG_in hz
    have hz_pos : 0 < z := hz; rw [normalizedSymbol_eq_div_pow_rpow hα hd r β hz_pos] at hG_in
    have hq_le := hy_bdd (H z / z ^ d) hG_in.1 hG_in.2
    rw [abs_div, abs_of_pos (pow_pos hz_pos d), div_le_iff₀ (pow_pos hz_pos d)] at hq_le
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hz_pos.le d)]
  have hbdd_lim : Tendsto (fun z ↦ taylorMoment lam β d + shiftedTail lam β d z) (𝓝[>] 0)
      (𝓝 (taylorMoment lam β d)) := by
    simpa using tendsto_const_nhds.add (tendsto_shiftedTail_nhdsGT lam β d)
  have htail_O : (fun z : ℝ ↦ z ^ d * (taylorMoment lam β d + shiftedTail lam β d z)) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ d) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun z : ℝ ↦ z ^ d) (𝓝[>] 0)).mul (hbdd_lim.isBigO_one ℝ)
  have hpoly_O : (fun z : ℝ ↦ ∑ k ∈ Finset.range d, taylorMoment lam β k * z ^ k) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ d) :=
    (hH_O.sub htail_O).congr' (Eventually.of_forall fun z ↦ by
      dsimp only [H]; rw [sum_mul_exp_eq_sum_range_add lam β d z]; ring) EventuallyEq.rfl
  have hpoly_O' : (fun z : ℝ ↦ ∑ k ∈ Finset.range (d - 1 + 1), taylorMoment lam β k * z ^ k)
      =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (d - 1 + 1)) := by rwa [Nat.sub_add_cancel hd]
  exact fun k hk ↦ poly_coeff_eq_zero_of_isBigO hpoly_O' k (by omega)

include hα hd hp in
/-- Necessity direction under $b_d \ge 0$: if $G(z) - 1 = O(z^p)$ as $z \to 0^+$, then
$b_k = \delta_{d, k}$ for every $k < p + d$. -/
theorem taylorMoment_eq_ite_of_isBigO (hbd : 0 ≤ taylorMoment (r * d / α) β d)
    (hO : (fun z ↦ z ^ (-α) *
      (∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ)) ^ (α / d) * Real.exp (r * z) - 1)
        =O[𝓝[>] 0] (fun z ↦ z ^ p)) :
    ∀ k < p + d, taylorMoment (r * d / α) β k = if k = d then 1 else 0 := by
  let lam := r * d / α; let γ := α / d
  have hγ_pos : 0 < γ := div_pos hα (Nat.cast_pos.mpr (by omega))
  let G : ℝ → ℝ := fun z ↦ z ^ (-α) *
    (∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ)) ^ (α / d) * Real.exp (r * z)
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 1) := by
    simpa [tendsto_sub_nhds_zero_iff] using hO.trans_tendsto (by
      simpa [zero_pow (by omega : p ≠ 0)] using
        (continuous_pow p).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
  have hlt_d := taylorMoment_lt_d_eq_zero_of_tendsto hα hd r β hG_lim
  let X_fn := shiftedTail lam β d
  have hX_lim : Tendsto X_fn (𝓝[>] 0) (𝓝 0) := tendsto_shiftedTail_nhdsGT lam β d
  have hH_quot (z : ℝ) (hz : 0 < z) : G z = (taylorMoment lam β d + X_fn z) ^ γ := by
    have hH_eq : (∑ j : Fin (p + d), β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z) =
        z ^ d * (taylorMoment lam β d + X_fn z) := by
      rw [sum_mul_exp_eq_sum_range_add lam β d z,
        Finset.sum_eq_zero fun k hk ↦ by rw [hlt_d k (Finset.mem_range.mp hk), zero_mul], zero_add]
    dsimp only [G, γ]; rw [normalizedSymbol_eq_div_pow_rpow hα hd r β hz, hH_eq,
      mul_div_cancel_left₀ _ (pow_ne_zero d hz.ne')]
  have hrpow_le_abs (y : ℝ) : y ^ γ ≤ |y| ^ γ := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.rpow_def_of_neg hy, ← Real.log_abs, ← Real.rpow_def_of_pos (abs_pos.mpr hy.ne)]
      exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    · simp
    · rw [abs_of_pos hy]
  have hbd_in :
      Tendsto (fun z ↦ taylorMoment lam β d + X_fn z) (𝓝[>] 0) (𝓝 (taylorMoment lam β d)) := by
    simpa using tendsto_const_nhds.add hX_lim
  have hbd_pos : 0 < taylorMoment lam β d := by
    have h1 : (1 : ℝ) ≤ |taylorMoment lam β d| ^ γ := le_of_tendsto_of_tendsto hG_lim
      ((Real.continuous_rpow_const hγ_pos.le).tendsto _ |>.comp hbd_in.abs)
      (by filter_upwards [self_mem_nhdsWithin] with z hz; rw [hH_quot z hz]; exact hrpow_le_abs _)
    refine lt_of_le_of_ne hbd fun h0 ↦ ?_
    rw [← h0, abs_zero, Real.zero_rpow hγ_pos.ne'] at h1; norm_num at h1
  have hbd_eq_one : taylorMoment lam β d = 1 := by
    have hG_pow := ((Real.continuousAt_rpow_const _ _ (Or.inl hbd_pos.ne')).tendsto.comp
      hbd_in).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hH_quot z hz).symm)
    simpa [← Real.rpow_mul hbd_pos.le, mul_inv_cancel₀ hγ_pos.ne'] using
      congr_arg (· ^ γ⁻¹) (tendsto_nhds_unique hG_pow hG_lim)
  have hX_O : X_fn =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ p) := by
    have hinv_O : (fun u : ℝ ↦ u ^ γ⁻¹ - 1) =O[𝓝 1] (fun u : ℝ ↦ u - 1) := by
      simpa using
        (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := γ⁻¹) (Or.inl one_ne_zero)).isBigO_sub
    have h1X_lim : Tendsto (fun z ↦ 1 + X_fn z) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hX_lim
    refine ((hinv_O.comp_tendsto hG_lim).trans hO).congr' ?_ EventuallyEq.rfl
    filter_upwards [h1X_lim.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with z hpos hz
    dsimp only [Function.comp_def]
    rw [hH_quot z hz, hbd_eq_one, ← Real.rpow_mul hpos.le, mul_inv_cancel₀ hγ_pos.ne',
      Real.rpow_one, add_sub_cancel_left]
  have hX_rem : (fun z : ℝ ↦ X_fn z - ∑ l ∈ Finset.range p, shiftedCoeff lam β d l * z ^ l)
      =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ p) := by
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using
      isBigO_sub_sum_coeff_nhdsGT (hasFPowerSeriesOnBall_shiftedTail lam β d).hasFPowerSeriesAt p
  have hpoly_O : (fun z : ℝ ↦ ∑ l ∈ Finset.range p, shiftedCoeff lam β d l * z ^ l) =O[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ p) :=
    (hX_O.sub hX_rem).congr' (Eventually.of_forall fun z ↦ by ring) EventuallyEq.rfl
  have hpoly_O' : (fun z : ℝ ↦ ∑ l ∈ Finset.range (p - 1 + 1), shiftedCoeff lam β d l * z ^ l)
      =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (p - 1 + 1)) := by rwa [Nat.sub_add_cancel hp]
  have hc_vanish := poly_coeff_eq_zero_of_isBigO hpoly_O'
  intro k hk; rcases lt_trichotomy k d with hkd | rfl | hdk
  · rw [ite_eq_right hkd.ne, hlt_d k hkd]
  · rw [ite_eq_left rfl, hbd_eq_one]
  · rw [ite_eq_right hdk.ne']
    simpa [shiftedCoeff, show k - d ≠ 0 by omega, Nat.sub_add_cancel hdk.le] using
      hc_vanish (k - d) (by omega)

include hα hd hp in
/-- Necessity direction under eventual positivity of $P(e^{-z})$ on $(0, \delta)$. -/
theorem taylorMoment_eq_ite_of_eventually_pos_of_isBigO
    (hpos : ∀ᶠ z in 𝓝[>] 0, 0 < ∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ))
    (hO : (fun z ↦ z ^ (-α) *
      (∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ)) ^ (α / d) * Real.exp (r * z) - 1)
        =O[𝓝[>] 0] (fun z ↦ z ^ p)) :
    ∀ k < p + d, taylorMoment (r * d / α) β k = if k = d then 1 else 0 := by
  let lam := r * d / α
  have hlt_d := taylorMoment_lt_d_eq_zero_of_tendsto hα hd r β
    (by simpa [tendsto_sub_nhds_zero_iff] using hO.trans_tendsto (by
      simpa [zero_pow (by omega : p ≠ 0)] using
        (continuous_pow p).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds))
  refine taylorMoment_eq_ite_of_isBigO hα hd hp r β (ge_of_tendsto (by
    simpa using tendsto_const_nhds.add (tendsto_shiftedTail_nhdsGT lam β d) :
      Tendsto (fun z ↦ taylorMoment lam β d + shiftedTail lam β d z) (𝓝[>] 0)
        (𝓝 (taylorMoment lam β d))) ?_) hO
  filter_upwards [hpos, self_mem_nhdsWithin] with z hz_P hz
  have hH_eq : (∑ j : Fin (p + d), β j * Real.exp (-((j : ℕ) : ℝ) * z)) * Real.exp (lam * z) =
      z ^ d * (taylorMoment lam β d + shiftedTail lam β d z) := by
    rw [sum_mul_exp_eq_sum_range_add lam β d z,
      Finset.sum_eq_zero fun k hk ↦ by rw [hlt_d k (Finset.mem_range.mp hk), zero_mul], zero_add]
  have hH_pos : 0 < z ^ d * (taylorMoment lam β d + shiftedTail lam β d z) := by
    rw [← hH_eq, ← eval_exp_neg_eq]; exact mul_pos hz_P (Real.exp_pos (lam * z))
  exact ((mul_pos_iff_of_pos_left (pow_pos hz d)).mp hH_pos).le

include hα hd hp in
/-- Two-way characterization of order-$p$ consistency for the unified polynomial generator
$W(z) = (\sum_{j=0}^{p+d-1} \beta_j z^j)^{\alpha / d}$ with shift $r$. -/
theorem eventually_pos_and_isBigO_iff_taylorMoment_eq_ite :
    let P_eval : ℝ → ℝ := fun z ↦ ∑ j : Fin (p + d), β j * z ^ (j : ℕ)
    ((∀ᶠ z in 𝓝[>] 0, 0 < P_eval (Real.exp (-z))) ∧
      (fun z ↦ z ^ (-α) * (P_eval (Real.exp (-z))) ^ (α / d) * Real.exp (r * z) - 1)
        =O[𝓝[>] 0] (fun z ↦ z ^ p)) ↔
      ∀ k < p + d, taylorMoment (r * d / α) β k = if k = d then 1 else 0 := by
  refine ⟨fun ⟨hpos, hO⟩ ↦ taylorMoment_eq_ite_of_eventually_pos_of_isBigO hα hd hp r β hpos hO,
    fun hb ↦ ?_⟩
  obtain ⟨hpos, a, _, _, _, ha0, hal, hGO, _, _, _⟩ :=
    exists_analytic_normalizedSymbol_expansion hα hd hp r β hb
  refine ⟨hpos, ?_⟩
  have hM := hGO (p - 1); rw [Nat.sub_add_cancel hp] at hM
  have hsum1 (z : ℝ) : ∑ l ∈ Finset.range p, a l * z ^ l = 1 := by
    rw [← Finset.sum_range_add_sum_Ico _ hp, Finset.sum_range_one, ha0, pow_zero, mul_one,
      Finset.sum_eq_zero fun l hl ↦ by
        rw [hal l (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2, zero_mul], add_zero]
  simpa only [hsum1] using hM
end NormalizedSymbolTheorems
end Papers.arxiv_2105_12997
