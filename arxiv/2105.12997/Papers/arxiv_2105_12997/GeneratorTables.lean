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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2105_12997.VandermondeEsp

import Mathlib.Tactic.IntervalCases

/-!
# Explicit Shifted and Unshifted Generator Polynomials and Coefficient Tables

Closed-form specialization of the unified explicit stencil formulation (`arXiv:2105.12997v1`) to
first-base-order Lubich-type generators, universal order-one Grünwald collapse across arbitrary
base differential orders `d`, the logarithmic backward-difference formula and closed-unit-disk
root-stability for classical Lubich generators (`1 ≤ p ≤ 6`), the Nasir–Nafa second-order shifted
polynomial, and the symbolic shifted generator tables for `d = 1, 2, 3` and `1 ≤ p ≤ 5`.

## Main declarations

* `unifiedBeta_one_eq_sum_prod`, `unifiedErrorCoeff_one_leading`: explicit `d = 1` sum-product
  weight formula and leading error coefficient.
* `unifiedAuxPoly_order_one`, `unifiedPoly_order_one`, `unifiedBeta_order_one`: universal
  collapse at approximation order `p = 1` to `unifiedPoly d 1 lam = (1 - X) ^ d` for all `d` and
  all shifts `lam`.
* `lubichPoly`, `lubichPoly_eq_sum_one_sub_X_pow`, `unifiedAuxPoly_one_zero_eq_sum`,
  `lubichPoly_one` .. `lubichPoly_six`: unshifted Lubich BDF generator polynomials, logarithmic
  truncation identity for all `1 ≤ p`, and explicit polynomials for `1 ≤ p ≤ 6`.
* `unifiedAuxPoly_one_zero_eval_zero_pos`, `unifiedAuxPoly_lubich_eval_ne_zero`: positivity at
  `0` for all `1 ≤ p` and closed-unit-disk root-stability of `unifiedAuxPoly 1 p (0 : ℝ)` for
  `1 ≤ p ≤ 6`.
* `sum_shiftedNodes_sq_mul_lubichBeta`, `lubichBeta_ne_unifiedBeta_of_ne_zero`,
  `unifiedPoly_one_two`, `unifiedPoly_nasir_nafa_two`: order reduction to `1` for unshifted
  Lubich weights at nonzero shift and the Nasir–Nafa second-order shifted generator polynomial.
* `unifiedBeta_one_one` .. `unifiedBeta_one_five`, `unifiedBeta_two_one` ..
  `unifiedBeta_two_five`, `unifiedBeta_three_one` .. `unifiedBeta_three_five`: symbolic
  polynomial coefficient vectors in `lam` for `d = 1, 2, 3` and `1 ≤ p ≤ 5`.

## Source correspondence

Formalizes Section 2 and Section 5.1 of `arXiv:2105.12997v1`:
* Section 2 (Table 1, Eq. (10)): `lubichPoly`, `lubichPoly_eq_sum_one_sub_X_pow`,
  `unifiedAuxPoly_one_zero_eq_sum`, `lubichPoly_one` .. `lubichPoly_six`,
  `unifiedAuxPoly_lubich_eval_ne_zero`, `sum_shiftedNodes_sq_mul_lubichBeta`,
  `unifiedPoly_nasir_nafa_two`.
* Section 2 (Proposition 2, Eqs. (13)–(15)): `unifiedBeta_one_eq_sum_prod`,
  `unifiedErrorCoeff_one_leading`.
* Section 2 (Table 2) & Section 5.1 (Tables 3–4): `unifiedAuxPoly_order_one`,
  `unifiedPoly_order_one`, `unifiedBeta_order_one`, and `unifiedBeta_one_one` ..
  `unifiedBeta_three_five`.

## Formalization notes

* In `arXiv:2105.12997v1`, Section 2 (Proposition 2, Eq. (14)), the inner product prints
  `(\lambda - j)` instead of `(\lambda - l)`; `unifiedBeta_one_eq_sum_prod` formalizes the
  `(\lambda - l)` product, and `printed_explicitBeta_two_zero_ne_unifiedBeta` exhibits their
  divergence at `p = 2, \lambda = 0`.
* In `arXiv:2105.12997v1`, Section 2 (Proposition 2, Eq. (15)), the leading error prefactor prints
  `1 / (p + 1)` rather than `\alpha / (p + 1)!` (matching Theorem 2, Eq. (25) at
  `d = 1, m = p + 1`); `unifiedErrorCoeff_one_leading` formalizes `\alpha / (p + 1)!`, and
  `printed_errorCont_two_zero_ne_unifiedErrorCoeff` exhibits their divergence at
  `\alpha = 1, p = 2, \lambda = 0`.
* In `arXiv:2105.12997v1`, Section 2 (Table 1), the `p = 2` entry prints `3/2 - 2z + 3/2 z^2`
  rather than `3/2 - 2z + 1/2 z^2` (consistent with Table 2 at `p = 2, \lambda = 0`), and
  Eq. (10) omits `z^2` on the quadratic term `(1/2 - r/\alpha) z^2`; `lubichPoly_two` and
  `unifiedPoly_nasir_nafa_two` prove the quadratic identities, with discrepancy witnesses
  `printed_lubich_two_ne_lubichPoly` and `printed_nasir_nafa_two_ne_unifiedPoly`.
-/

public section
open Finset Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2105_12997

/-! ### 1. Explicit `d = 1` stencil weight and leading error formulas -/

section ExplicitBaseOne

private lemma unifiedNumerator_one_eq_sum_prod {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p)
    (lam : R) (j : Fin (p + 1)) :
    unifiedNumerator 1 p lam j =
      ∑ m ∈ (univ : Finset (Fin (p + 1))).erase j,
        ∏ l ∈ ((univ : Finset (Fin (p + 1))).erase j).erase m, (lam - (l : R)) := by
  set s : Finset (Fin (p + 1)) := (univ : Finset (Fin (p + 1))).erase j
  have hs_card : s.card = p := by simp [s]
  rw [unifiedNumerator_def, espSubsetSum_def]
  simp_rw [shiftedNodes_apply]
  refine (sum_nbij (fun m ↦ s.erase m) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro m hm
    exact mem_powersetCard.mpr ⟨erase_subset m s, by rw [card_erase_of_mem hm, hs_card]⟩
  · intro m₁ hm₁ m₂ _ heq
    dsimp only at heq
    by_contra hne
    have hm₁' : m₁ ∈ s.erase m₂ := mem_erase.mpr ⟨hne, hm₁⟩
    rw [← heq] at hm₁'
    exact notMem_erase m₁ s hm₁'
  · intro t ht
    obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
    have hsdiff : (s \ t).card = 1 := by rw [card_sdiff_of_subset hts, hs_card, htc]; omega
    obtain ⟨m, hm_eq⟩ := card_eq_one.mp hsdiff
    have hm_sdiff : m ∈ s \ t := hm_eq ▸ mem_singleton_self m
    have hmx : ∀ x, x = m ↔ x ∈ s ∧ x ∉ t := fun x ↦ by
      rw [← mem_singleton, ← hm_eq, mem_sdiff]
    refine ⟨m, (mem_sdiff.mp hm_sdiff).1, ?_⟩
    ext x
    rw [mem_erase, ne_eq, hmx x]
    exact ⟨fun ⟨hnot, hxs⟩ ↦ by_contra fun hxt ↦ hnot ⟨hxs, hxt⟩,
      fun hxt ↦ ⟨fun ⟨_, hnot⟩ ↦ hnot hxt, hts hxt⟩⟩

/-- Explicit sum-product formula for the `d = 1` unified stencil weights `β_j` (`1 ≤ p`). -/
theorem unifiedBeta_one_eq_sum_prod {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) (lam : K)
    (j : Fin (p + 1)) :
    unifiedBeta 1 p lam j =
      -(∑ m ∈ (univ : Finset (Fin (p + 1))).erase j,
          ∏ l ∈ ((univ : Finset (Fin (p + 1))).erase j).erase m, (lam - (l : K))) *
        ∏ m ∈ (univ : Finset (Fin (p + 1))).erase j, ((j : K) - (m : K))⁻¹ := by
  rw [unifiedBeta_def, unifiedNumerator_one_eq_sum_prod hp lam j, unifiedDenominator_def,
    pow_one, Nat.factorial_one, Nat.cast_one, div_one, neg_one_mul, div_neg, div_eq_mul_inv,
    prod_inv_distrib, neg_mul]

/-- Leading error coefficient `unifiedErrorCoeff α 1 p lam (p + 1)` at base order `d = 1`. -/
theorem unifiedErrorCoeff_one_leading {K : Type*} [Field K] (α : K) (p : ℕ) (lam : K) :
    unifiedErrorCoeff α 1 p lam (p + 1) =
      α / ((p + 1).factorial : K) *
        ∑ j : Fin (p + 1), (lam - (j : K)) ^ (p + 1) * unifiedBeta 1 p lam j := by
  rw [unifiedErrorCoeff_def, Nat.cast_one, mul_one]

end ExplicitBaseOne

/-! ### 2. First-order universality across all base differential orders `d` -/

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] :
    ∀ r m : ℕ, ((1 - X : R[X]) ^ r).coeff m = (-1 : R) ^ m * (r.choose m : R)
  | 0, 0 => by simp
  | 0, m + 1 => by simp [coeff_one]
  | r + 1, 0 => by simp [pow_succ, mul_sub, coeff_one_sub_X_pow r 0]
  | r + 1, m + 1 => by
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, coeff_one_sub_X_pow r (m + 1),
      coeff_one_sub_X_pow r m, Nat.choose_succ_succ]
    push_cast; rw [pow_succ (-1 : R) m]; ring

section OrderOneUniversality
variable {K : Type*} [Field K] [CharZero K]

/-- At approximation order `p = 1`, `unifiedAuxPoly d 1 lam` equals `1` for all `d` and `lam`. -/
theorem unifiedAuxPoly_order_one (d : ℕ) (lam : K) :
    unifiedAuxPoly d 1 lam = 1 := by
  have hlt := unifiedAuxPoly_degree_lt d 1 lam
  have hdeg : (unifiedAuxPoly d 1 lam).degree ≤ 0 := by
    cases h : (unifiedAuxPoly d 1 lam).degree using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe n =>
      rw [h] at hlt
      obtain rfl : n = 0 := Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)
      exact le_rfl
  have heval := unifiedAuxPoly_eval_one (d := d) le_rfl lam
  rw [eq_C_of_degree_le_zero hdeg] at heval ⊢
  rw [eval_C] at heval
  rw [heval, map_one]

/-- At approximation order `p = 1`, `unifiedPoly d 1 lam = (1 - X) ^ d` for all `d` and `lam`. -/
theorem unifiedPoly_order_one (d : ℕ) (lam : K) :
    unifiedPoly d 1 lam = (1 - X) ^ d := by
  rw [unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly le_rfl lam, unifiedAuxPoly_order_one, mul_one]

/-- At approximation order `p = 1`, `unifiedBeta d 1 lam j = (-1)^j * d.choose j` for all `d` and
`lam`. -/
theorem unifiedBeta_order_one (d : ℕ) (lam : K) (j : Fin (1 + d)) :
    unifiedBeta d 1 lam j = (-1 : K) ^ (j : ℕ) * (d.choose (j : ℕ) : K) := by
  rw [← coeff_unifiedPoly, unifiedPoly_order_one, coeff_one_sub_X_pow]

end OrderOneUniversality

/-! ### 3. Lubich backward-difference generators, logarithmic truncation, and root-stability -/

section LubichDef

/-- Unshifted classical Lubich backward-difference generator polynomial `P_p(X)` of order `p`. -/
noncomputable def lubichPoly {K : Type*} [Field K] (p : ℕ) : K[X] :=
  unifiedPoly 1 p (0 : K)

theorem lubichPoly_def {K : Type*} [Field K] (p : ℕ) :
    (lubichPoly p : K[X]) = unifiedPoly 1 p (0 : K) := by rfl

@[simp, grind =]
theorem coeff_lubichPoly {K : Type*} [Field K] (p : ℕ) (j : Fin (p + 1)) :
    (lubichPoly p : K[X]).coeff (j : ℕ) = unifiedBeta 1 p (0 : K) j := by
  exact coeff_unifiedPoly 1 p (0 : K) j

/-- Scalar-extension compatibility for `lubichPoly`. -/
theorem map_lubichPoly {K L : Type*} [Field K] [Field L] (φ : K →+* L) (p : ℕ) :
    (lubichPoly p).map φ = lubichPoly p := by
  rw [lubichPoly_def, lubichPoly_def, map_unifiedPoly, map_zero]

end LubichDef

section ThetaOpHelpers
variable {K : Type*} [Field K]

private noncomputable def thetaOp (P : K[X]) : K[X] :=
  -X * Polynomial.derivative P

private lemma thetaOp_add (P₁ P₂ : K[X]) : thetaOp (P₁ + P₂) = thetaOp P₁ + thetaOp P₂ := by
  simp [thetaOp, derivative_add, mul_add]

private lemma thetaOp_neg (P : K[X]) : thetaOp (-P) = -thetaOp P := by
  simp [thetaOp]

private lemma thetaOp_sub (P₁ P₂ : K[X]) : thetaOp (P₁ - P₂) = thetaOp P₁ - thetaOp P₂ := by
  simp [thetaOp, derivative_sub, mul_sub]

private lemma thetaOp_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) :
    thetaOp (∑ i ∈ s, f i) = ∑ i ∈ s, thetaOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [thetaOp]
  | insert a s ha ih => rw [sum_insert ha, thetaOp_add, ih, sum_insert ha]

private lemma thetaOp_C_mul_X_pow (c : K) :
    ∀ j : ℕ, thetaOp (C c * X ^ j) = C (-(j : K) * c) * X ^ j
  | 0 => by simp [thetaOp]
  | n + 1 => by
    simp only [thetaOp, derivative_mul, derivative_C, zero_mul, derivative_X_pow, zero_add,
      map_neg, map_mul, map_natCast, Nat.add_sub_cancel]
    ring

private lemma thetaOp_iter_sum {N : ℕ} (b : Fin N → K) :
    ∀ m : ℕ, thetaOp^[m] (∑ j : Fin N, C (b j) * X ^ (j : ℕ)) =
      ∑ j : Fin N, C ((-(j : K)) ^ m * b j) * X ^ (j : ℕ)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', thetaOp_iter_sum b m, thetaOp_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [thetaOp_C_mul_X_pow, pow_succ' (-(j : K)) m, mul_assoc]

private lemma derivative_one_sub_X_pow :
    ∀ k : ℕ, Polynomial.derivative ((1 - X : K[X]) ^ k) = -C (k : K) * (1 - X) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.add_sub_cancel, derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one,
      derivative_X, zero_sub, C_eq_natCast]
    ring

private lemma one_sub_X_pow_dvd_thetaOp :
    ∀ {s : ℕ} {F : K[X]}, (1 - X) ^ s ∣ F → (1 - X) ^ (s - 1) ∣ thetaOp F
  | 0, _, _ => one_dvd _
  | r + 1, _, ⟨G, rfl⟩ => by
    rw [Nat.add_sub_cancel, thetaOp, derivative_mul, derivative_one_sub_X_pow (r + 1),
      Nat.add_sub_cancel]
    refine ⟨-X * (-C ((r + 1 : ℕ) : K) * G + (1 - X) * Polynomial.derivative G), ?_⟩
    ring

private lemma one_sub_X_pow_dvd_thetaOp_iter :
    ∀ (t : ℕ) {s : ℕ} {F : K[X]}, (1 - X) ^ s ∣ F → (1 - X) ^ (s - t) ∣ thetaOp^[t] F
  | 0, _, _, h => by simpa using h
  | t + 1, s, F, h => by
    rw [Function.iterate_succ_apply', show s - (t + 1) = (s - t) - 1 by omega]
    exact one_sub_X_pow_dvd_thetaOp (one_sub_X_pow_dvd_thetaOp_iter t h)

private lemma poly_eq_of_C_mul_eq {c : K} (hc : c ≠ 0) {P Q : K[X]} (h : C c * P = C c * Q) :
    P = Q :=
  mul_left_cancel₀ (C_ne_zero.mpr hc) h

end ThetaOpHelpers

section LubichLogarithmic
variable {K : Type*} [Field K] [CharZero K]

/-- Logarithmic backward-difference identity `lubichPoly p = ∑_{k=1}^p k⁻¹ (1 - X)^k` for all
`1 ≤ p` over a characteristic-zero field. -/
theorem lubichPoly_eq_sum_one_sub_X_pow {p : ℕ} (hp : 1 ≤ p) :
    (lubichPoly p : K[X]) = ∑ k ∈ Icc 1 p, C ((k : K)⁻¹) * (1 - X) ^ k := by
  set Q : K[X] := ∑ k ∈ Icc 1 p, C ((k : K)⁻¹) * (1 - X) ^ k
  have hQ_sum : Q = ∑ j : Fin (p + 1), C (Q.coeff (j : ℕ)) * X ^ (j : ℕ) := by
    ext n
    have hrhs : (∑ j : Fin (p + 1), C (Q.coeff (j : ℕ)) * X ^ (j : ℕ)).coeff n =
        ∑ j : Fin (p + 1), if n = (j : ℕ) then Q.coeff (j : ℕ) else 0 := by
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
    rw [hrhs]
    by_cases hn : n < p + 1
    · rw [sum_eq_single ⟨n, hn⟩ (fun j _ hj ↦ by simp [Fin.val_ne_of_ne hj.symm]) (by simp)]; simp
    · rw [sum_eq_zero fun j _ ↦ by simp [show n ≠ (j : ℕ) by have := j.isLt; omega]]
      dsimp [Q]; rw [finsetSum_coeff]
      exact sum_eq_zero fun k hk ↦ by
        rw [coeff_C_mul, coeff_one_sub_X_pow,
          Nat.choose_eq_zero_of_lt (by have := (mem_Icc.mp hk).2; omega)]; simp
  have htheta_Q : thetaOp Q = 1 - (1 - X) ^ p := by
    dsimp [Q, thetaOp]
    rw [derivative_sum]
    have hterm : ∀ k ∈ Icc 1 p,
        Polynomial.derivative (C ((k : K)⁻¹) * (1 - X : K[X]) ^ k) = -(1 - X) ^ (k - 1) := by
      intro k hk
      have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hk).1; omega)
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_one_sub_X_pow]
      calc C ((k : K)⁻¹) * (-C (k : K) * (1 - X) ^ (k - 1))
          = -C ((k : K)⁻¹ * (k : K)) * (1 - X) ^ (k - 1) := by rw [map_mul]; ring
        _ = -(1 - X) ^ (k - 1) := by rw [inv_mul_cancel₀ hk0, map_one, neg_one_mul]
    rw [sum_congr rfl hterm, sum_neg_distrib, mul_neg, neg_mul, neg_neg,
      show Icc 1 p = Ico 1 (p + 1) by ext x; simp, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have hg := geom_sum_mul_neg (1 - X : K[X]) p
    rwa [sub_sub_cancel, mul_comm] at hg
  have hmom : ∀ m : Fin (p + 1), ∑ j : Fin (p + 1), ((0 : K) - (j : K)) ^ (m : ℕ) *
      Q.coeff (j : ℕ) = if (m : ℕ) = 1 then (Nat.factorial 1 : K) else 0 := by
    intro m
    have heval : (thetaOp^[(m : ℕ)] Q).eval 1 =
        ∑ j : Fin (p + 1), (-(j : K)) ^ (m : ℕ) * Q.coeff (j : ℕ) := by
      conv_lhs => rw [hQ_sum]
      rw [thetaOp_iter_sum, ← coe_evalRingHom, map_sum]
      exact sum_congr rfl fun j _ ↦ by simp
    simp only [zero_sub, ← heval, Nat.factorial_one, Nat.cast_one]
    rcases m with ⟨_ | _ | t, hm_lt⟩
    · simp only [Function.iterate_zero_apply, Nat.zero_ne_one, ↓reduceIte]
      dsimp [Q]; rw [← coe_evalRingHom, map_sum]
      exact sum_eq_zero fun k hk ↦ by
        simp [zero_pow (show k ≠ 0 by have := (mem_Icc.mp hk).1; omega)]
    · simp [htheta_Q, zero_pow (by omega : p ≠ 0)]
    · simp only [show t + 2 ≠ 1 by omega, ↓reduceIte]
      have hneg : ∀ (r : ℕ) (F : K[X]), thetaOp^[r] (-F) = -thetaOp^[r] F := fun r F ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            thetaOp_neg]
      have h2 : thetaOp^[t + 2] Q = -thetaOp^[t] (thetaOp ((1 - X) ^ p)) := by
        rw [show t + 2 = t + 1 + 1 from rfl, Function.iterate_succ_apply, htheta_Q,
          Function.iterate_succ_apply, thetaOp_sub, show thetaOp (1 : K[X]) = 0 by simp [thetaOp],
          zero_sub, hneg]
      obtain ⟨G, hG⟩ := one_sub_X_pow_dvd_thetaOp_iter t
        (one_sub_X_pow_dvd_thetaOp (dvd_refl ((1 - X : K[X]) ^ p)))
      rw [h2, hG, eval_neg, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
        zero_pow (by omega : p - 1 - t ≠ 0), zero_mul, neg_zero]
  have hb := (forall_sum_shiftedNodes_pow_mul_eq_iff (d := 1) hp (0 : K)
    (fun j ↦ Q.coeff (j : ℕ))).mp hmom
  rw [lubichPoly_def, unifiedPoly_def, hQ_sum]
  exact sum_congr rfl fun j _ ↦ by rw [hb j]

/-- Auxiliary-polynomial form `unifiedAuxPoly 1 p 0 = ∑_{k=1}^p k⁻¹ (1 - X)^(k - 1)` for all
`1 ≤ p` over a characteristic-zero field. -/
theorem unifiedAuxPoly_one_zero_eq_sum {p : ℕ} (hp : 1 ≤ p) :
    unifiedAuxPoly 1 p (0 : K) = ∑ k ∈ Icc 1 p, C ((k : K)⁻¹) * (1 - X) ^ (k - 1) := by
  have h1X_ne : (1 - X : K[X]) ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa using congr_arg (fun P : K[X] ↦ P.coeff 0) h)
  apply mul_left_cancel₀ h1X_ne
  have hlhs : (1 - X : K[X]) * unifiedAuxPoly 1 p (0 : K) = lubichPoly p := by
    simpa [lubichPoly_def] using
      (unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly (d := 1) hp (0 : K)).symm
  rw [hlhs, lubichPoly_eq_sum_one_sub_X_pow hp, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.mp hk).1
  simp only [Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

/-- First-order Lubich generator polynomial `lubichPoly 1 = 1 - X`. -/
theorem lubichPoly_one : (lubichPoly 1 : K[X]) = 1 - X := by
  rw [lubichPoly_def, unifiedPoly_order_one, pow_one]

/-- Second-order Lubich generator polynomial `lubichPoly 2 = 3/2 - 2X + 1/2 X^2`. -/
theorem lubichPoly_two :
    (lubichPoly 2 : K[X]) = C (3 / 2) - C 2 * X + C (1 / 2) * X ^ 2 := by
  apply poly_eq_of_C_mul_eq (by norm_num : (2 : K) ≠ 0)
  rw [lubichPoly_eq_sum_one_sub_X_pow (by decide)]
  simp only [sum_Icc_succ_top (by decide : 1 ≤ 2), Icc_self, sum_singleton, mul_add, mul_sub,
    ← mul_assoc, ← map_mul]
  norm_num; simp only [map_ofNat]; ring

/-- Third-order Lubich generator polynomial `lubichPoly 3 = 11/6 - 3X + 3/2 X^2 - 1/3 X^3`. -/
theorem lubichPoly_three :
    (lubichPoly 3 : K[X]) = C (11 / 6) - C 3 * X + C (3 / 2) * X ^ 2 - C (1 / 3) * X ^ 3 := by
  apply poly_eq_of_C_mul_eq (by norm_num : (6 : K) ≠ 0)
  rw [lubichPoly_eq_sum_one_sub_X_pow (by decide)]
  simp only [sum_Icc_succ_top (by decide : 1 ≤ 3), sum_Icc_succ_top (by decide : 1 ≤ 2), Icc_self,
    sum_singleton, mul_add, mul_sub, ← mul_assoc, ← map_mul]
  norm_num; simp only [map_ofNat]; ring

/-- Fourth-order Lubich generator polynomial
`lubichPoly 4 = 25/12 - 4X + 3X^2 - 4/3 X^3 + 1/4 X^4`. -/
theorem lubichPoly_four :
    (lubichPoly 4 : K[X]) =
      C (25 / 12) - C 4 * X + C 3 * X ^ 2 - C (4 / 3) * X ^ 3 + C (1 / 4) * X ^ 4 := by
  apply poly_eq_of_C_mul_eq (by norm_num : (12 : K) ≠ 0)
  rw [lubichPoly_eq_sum_one_sub_X_pow (by decide)]
  simp only [sum_Icc_succ_top (by decide : 1 ≤ 4), sum_Icc_succ_top (by decide : 1 ≤ 3),
    sum_Icc_succ_top (by decide : 1 ≤ 2), Icc_self, sum_singleton, mul_add, mul_sub, ← mul_assoc,
    ← map_mul]
  norm_num; simp only [map_ofNat]; ring

/-- Fifth-order Lubich generator polynomial
`lubichPoly 5 = 137/60 - 5X + 5X^2 - 10/3 X^3 + 5/4 X^4 - 1/5 X^5`. -/
theorem lubichPoly_five :
    (lubichPoly 5 : K[X]) = C (137 / 60) - C 5 * X + C 5 * X ^ 2 - C (10 / 3) * X ^ 3 +
      C (5 / 4) * X ^ 4 - C (1 / 5) * X ^ 5 := by
  apply poly_eq_of_C_mul_eq (by norm_num : (60 : K) ≠ 0)
  rw [lubichPoly_eq_sum_one_sub_X_pow (by decide)]
  simp only [sum_Icc_succ_top (by decide : 1 ≤ 5), sum_Icc_succ_top (by decide : 1 ≤ 4),
    sum_Icc_succ_top (by decide : 1 ≤ 3), sum_Icc_succ_top (by decide : 1 ≤ 2), Icc_self,
    sum_singleton, mul_add, mul_sub, ← mul_assoc, ← map_mul]
  norm_num; simp only [map_ofNat]; ring

/-- Sixth-order Lubich generator polynomial
`lubichPoly 6 = 147/60 - 6X + 15/2 X^2 - 20/3 X^3 + 15/4 X^4 - 6/5 X^5 + 1/6 X^6`. -/
theorem lubichPoly_six :
    (lubichPoly 6 : K[X]) = C (147 / 60) - C 6 * X + C (15 / 2) * X ^ 2 - C (20 / 3) * X ^ 3 +
      C (15 / 4) * X ^ 4 - C (6 / 5) * X ^ 5 + C (1 / 6) * X ^ 6 := by
  apply poly_eq_of_C_mul_eq (by norm_num : (60 : K) ≠ 0)
  rw [lubichPoly_eq_sum_one_sub_X_pow (by decide)]
  simp only [sum_Icc_succ_top (by decide : 1 ≤ 6), sum_Icc_succ_top (by decide : 1 ≤ 5),
    sum_Icc_succ_top (by decide : 1 ≤ 4), sum_Icc_succ_top (by decide : 1 ≤ 3),
    sum_Icc_succ_top (by decide : 1 ≤ 2), Icc_self, sum_singleton, mul_add, mul_sub, ← mul_assoc,
    ← map_mul]
  norm_num; simp only [map_ofNat]; ring

/-- Under any shift `lam`, the unshifted Lubich weights still satisfy the `k = 0` and `k = 1`
consistency moment identities (`1 ≤ p`). -/
theorem sum_shiftedNodes_mul_lubichBeta_zero_and_one {p : ℕ} (hp : 1 ≤ p) (lam : K) :
    (∑ j : Fin (p + 1), unifiedBeta 1 p (0 : K) j = 0) ∧
      (∑ j : Fin (p + 1), (lam - (j : K)) * unifiedBeta 1 p (0 : K) j = 1) := by
  have h0 := sum_shiftedNodes_pow_mul_unifiedBeta 1 p hp (0 : K) ⟨0, by omega⟩
  have h1 := sum_shiftedNodes_pow_mul_unifiedBeta 1 p hp (0 : K) ⟨1, by omega⟩
  simp only [pow_zero, one_mul, Nat.zero_ne_one, ↓reduceIte] at h0
  simp only [pow_one, zero_sub, ↓reduceIte, Nat.factorial_one, Nat.cast_one] at h1
  refine ⟨h0, ?_⟩
  have hsplit : (∑ j : Fin (p + 1), (lam - (j : K)) * unifiedBeta 1 p (0 : K) j) =
      lam * (∑ j : Fin (p + 1), unifiedBeta 1 p (0 : K) j) +
        ∑ j : Fin (p + 1), (-(j : K)) * unifiedBeta 1 p (0 : K) j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, h0, mul_zero, zero_add, h1]

/-- For `2 ≤ p`, applying unshifted Lubich weights at shift `lam` produces second moment `2 * lam`,
failing second-order consistency whenever `lam ≠ 0`. -/
theorem sum_shiftedNodes_sq_mul_lubichBeta {p : ℕ} (hp : 2 ≤ p) (lam : K) :
    ∑ j : Fin (p + 1), (lam - (j : K)) ^ 2 * unifiedBeta 1 p (0 : K) j = 2 * lam := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨h0, _⟩ := sum_shiftedNodes_mul_lubichBeta_zero_and_one (K := K) hp1 0
  have h1 := sum_shiftedNodes_pow_mul_unifiedBeta 1 p hp1 (0 : K) ⟨1, by omega⟩
  have h2 := sum_shiftedNodes_pow_mul_unifiedBeta 1 p hp1 (0 : K) ⟨2, by omega⟩
  simp only [pow_one, zero_sub, ↓reduceIte, Nat.factorial_one, Nat.cast_one] at h1
  simp only [zero_sub, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h2
  have hsplit : (∑ j : Fin (p + 1), (lam - (j : K)) ^ 2 * unifiedBeta 1 p (0 : K) j) =
      lam ^ 2 * (∑ j : Fin (p + 1), unifiedBeta 1 p (0 : K) j) +
        2 * lam * (∑ j : Fin (p + 1), (-(j : K)) * unifiedBeta 1 p (0 : K) j) +
        ∑ j : Fin (p + 1), (-(j : K)) ^ 2 * unifiedBeta 1 p (0 : K) j := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, h0, h1, h2]; ring

/-- For `2 ≤ p` and `lam ≠ 0`, the unshifted Lubich weight vector differs from `unifiedBeta 1 p lam`
(reducing the shifted approximation order strictly below `2`). -/
theorem lubichBeta_ne_unifiedBeta_of_ne_zero {p : ℕ} (hp : 2 ≤ p) {lam : K} (hlam : lam ≠ 0) :
    unifiedBeta 1 p (0 : K) ≠ unifiedBeta 1 p lam := by
  intro heq
  have h2 := sum_shiftedNodes_sq_mul_lubichBeta hp lam
  rw [heq, sum_shiftedNodes_pow_mul_unifiedBeta 1 p (by omega) lam ⟨2, by omega⟩] at h2
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h2
  exact mul_ne_zero two_ne_zero hlam h2.symm

end LubichLogarithmic

section LubichRootStability

/-- For every `1 ≤ p`, `unifiedAuxPoly 1 p (0 : ℝ)` evaluates at `0` to the positive harmonic
number `H_p > 0`. -/
theorem unifiedAuxPoly_one_zero_eval_zero_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < (unifiedAuxPoly 1 p (0 : ℝ)).eval 0 := by
  rw [unifiedAuxPoly_one_zero_eq_sum hp, ← coe_evalRingHom, map_sum]
  have hterm : ∀ k ∈ Icc 1 p,
      evalRingHom 0 (C ((k : ℝ)⁻¹) * (1 - X : ℝ[X]) ^ (k - 1)) = (k : ℝ)⁻¹ := fun k _ ↦ by simp
  rw [sum_congr rfl hterm]
  exact sum_pos (fun k hk ↦ inv_pos.mpr (Nat.cast_pos.mpr (by have := (mem_Icc.mp hk).1; omega)))
    ⟨1, mem_Icc.mpr ⟨le_rfl, hp⟩⟩

private lemma eval_map_unifiedAuxPoly_lubich {p : ℕ} (hp : 1 ≤ p) (z : ℂ) :
    ((unifiedAuxPoly 1 p (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z =
      ∑ k ∈ Icc 1 p, (k : ℂ)⁻¹ * (1 - z) ^ (k - 1) := by
  rw [map_unifiedAuxPoly, map_zero, unifiedAuxPoly_one_zero_eq_sum hp, ← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp

private lemma complex_ne_zero_of_mul_eq_sub {r q c₀ : ℂ} {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (heq : r * q = c₀ - ∑ i : Fin n, a i * z ^ ((i : ℕ) + 1))
    (hdom : ∑ i : Fin n, ‖a i‖ < ‖c₀‖) : r ≠ 0 := by
  intro hr
  rw [hr, zero_mul, eq_comm, sub_eq_zero] at heq
  have hle : ‖c₀‖ ≤ ∑ i : Fin n, ‖a i‖ := by
    rw [heq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  exact hdom.not_ge hle

/-- Order-`1` Lubich auxiliary polynomial has no complex roots. -/
theorem unifiedAuxPoly_lubich_one_eval_ne_zero (z : ℂ) :
    ((unifiedAuxPoly 1 1 (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [map_unifiedAuxPoly, map_zero, unifiedAuxPoly_order_one, eval_one]
  exact one_ne_zero

/-- Closed-unit-disk root-stability of the order-`2` Lubich auxiliary polynomial. -/
theorem unifiedAuxPoly_lubich_two_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((unifiedAuxPoly 1 2 (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [eval_map_unifiedAuxPoly_lubich (by decide) z]
  refine complex_ne_zero_of_mul_eq_sub hz (q := 2) (c₀ := 3) (a := ![1]) ?_ (by simp)
  simp [sum_Icc_succ_top (by decide : 1 ≤ 2)]; ring

/-- Closed-unit-disk root-stability of the order-`3` Lubich auxiliary polynomial. -/
theorem unifiedAuxPoly_lubich_three_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((unifiedAuxPoly 1 3 (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [eval_map_unifiedAuxPoly_lubich (by decide) z]
  refine complex_ne_zero_of_mul_eq_sub hz (q := 6) (c₀ := 11) (a := ![7, -2]) ?_
    (by simp [Fin.sum_univ_succ]; norm_num)
  simp [sum_Icc_succ_top (by decide : 1 ≤ 3), sum_Icc_succ_top (by decide : 1 ≤ 2),
    Fin.sum_univ_succ]; ring

/-- Closed-unit-disk root-stability of the order-`4` Lubich auxiliary polynomial. -/
theorem unifiedAuxPoly_lubich_four_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((unifiedAuxPoly 1 4 (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [eval_map_unifiedAuxPoly_lubich (by decide) z]
  refine complex_ne_zero_of_mul_eq_sub hz (q := 12 * (3 + z)) (c₀ := 75) (a := ![44, -16, -4, 3])
    ?_ (by simp [Fin.sum_univ_succ]; norm_num)
  simp [sum_Icc_succ_top (by decide : 1 ≤ 4), sum_Icc_succ_top (by decide : 1 ≤ 3),
    sum_Icc_succ_top (by decide : 1 ≤ 2), Fin.sum_univ_succ]; ring

/-- Closed-unit-disk root-stability of the order-`5` Lubich auxiliary polynomial. -/
theorem unifiedAuxPoly_lubich_five_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((unifiedAuxPoly 1 5 (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [eval_map_unifiedAuxPoly_lubich (by decide) z]
  refine complex_ne_zero_of_mul_eq_sub hz (q := 60 * (7 + 10 * z + 5 * z ^ 2)) (c₀ := 959)
    (a := ![-229, -14, -114, -139, 195, -60]) ?_ (by simp [Fin.sum_univ_succ]; norm_num)
  simp [sum_Icc_succ_top (by decide : 1 ≤ 5), sum_Icc_succ_top (by decide : 1 ≤ 4),
    sum_Icc_succ_top (by decide : 1 ≤ 3), sum_Icc_succ_top (by decide : 1 ≤ 2),
    Fin.sum_univ_succ]; ring

/-- Closed-unit-disk root-stability of the order-`6` Lubich auxiliary polynomial. -/
theorem unifiedAuxPoly_lubich_six_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((unifiedAuxPoly 1 6 (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [eval_map_unifiedAuxPoly_lubich (by decide) z]
  refine complex_ne_zero_of_mul_eq_sub hz (q := 60 * (7 + 10 * z + 5 * z ^ 2)) (c₀ := 1029)
    (a := ![21, -264, -164, 11, 265, -210, 50]) ?_ (by simp [Fin.sum_univ_succ]; norm_num)
  simp [sum_Icc_succ_top (by decide : 1 ≤ 6), sum_Icc_succ_top (by decide : 1 ≤ 5),
    sum_Icc_succ_top (by decide : 1 ≤ 4), sum_Icc_succ_top (by decide : 1 ≤ 3),
    sum_Icc_succ_top (by decide : 1 ≤ 2), Fin.sum_univ_succ]; ring

/-- Unified closed-unit-disk root-stability of `unifiedAuxPoly 1 p (0 : ℝ)` across the entire
zero-stable classical BDF range `1 ≤ p ≤ 6`. -/
theorem unifiedAuxPoly_lubich_eval_ne_zero {p : ℕ} (hp1 : 1 ≤ p) (hp6 : p ≤ 6) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ((unifiedAuxPoly 1 p (0 : ℝ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  interval_cases p
  · exact unifiedAuxPoly_lubich_one_eval_ne_zero z
  · exact unifiedAuxPoly_lubich_two_eval_ne_zero hz
  · exact unifiedAuxPoly_lubich_three_eval_ne_zero hz
  · exact unifiedAuxPoly_lubich_four_eval_ne_zero hz
  · exact unifiedAuxPoly_lubich_five_eval_ne_zero hz
  · exact unifiedAuxPoly_lubich_six_eval_ne_zero hz

end LubichRootStability

/-! ### 4. Shifted unified generator coefficient tables (`d = 1, 2, 3`, `1 ≤ p ≤ 5`) -/

section ShiftedTables
variable {K : Type*} [Field K] [CharZero K]

private lemma unifiedBeta_eq_of_moments {d p : ℕ} (hp : 1 ≤ p) (lam : K) (b : Fin (p + d) → K)
    (hm : ∀ k : Fin (p + d), ∑ j : Fin (p + d), (lam - (j : K)) ^ (k : ℕ) * b j =
      if (k : ℕ) = d then (d.factorial : K) else 0) :
    unifiedBeta d p lam = b :=
  funext fun j ↦ ((forall_sum_shiftedNodes_pow_mul_eq_iff hp lam b).mp hm j).symm

/-- Shifted generator coefficient vector for `d = 1`, `p = 1`: `![1, -1]`. -/
theorem unifiedBeta_one_one (lam : K) :
    unifiedBeta 1 1 lam = ![1, -1] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ]

/-- Shifted generator coefficient vector for `d = 1`, `p = 2`. -/
theorem unifiedBeta_one_two (lam : K) :
    unifiedBeta 1 2 lam = ![-lam + 3 / 2, 2 * lam - 2, -lam + 1 / 2] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring

/-- Explicit second-order shifted generator polynomial `unifiedPoly 1 2 lam`. -/
theorem unifiedPoly_one_two (lam : K) :
    unifiedPoly 1 2 lam =
      C (3 / 2 - lam) + C (-2 + 2 * lam) * X + C (1 / 2 - lam) * X ^ 2 := by
  rw [unifiedPoly_def, unifiedBeta_one_two]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
  have h0 : -lam + 3 / 2 = 3 / 2 - lam := by ring
  have h1 : 2 * lam - 2 = -2 + 2 * lam := by ring
  have h2 : -lam + 1 / 2 = 1 / 2 - lam := by ring
  rw [h0, h1, h2]; ring

/-- Nasir–Nafa second-order shifted generator polynomial at `λ = r / α` (`α ≠ 0`). -/
theorem unifiedPoly_nasir_nafa_two (r : K) {α : K} (hα : α ≠ 0) :
    unifiedPoly 1 2 (r / α) =
      C (3 / 2 - r / α) + C (-2 + 2 * r / α) * X + C (1 / 2 - r / α) * X ^ 2 := by
  apply poly_eq_of_C_mul_eq (mul_ne_zero two_ne_zero hα)
  rw [unifiedPoly_one_two]
  have hc1 : (2 * α) * (3 / 2 - r / α) = 3 * α - 2 * r := by field_simp
  have hc2 : (2 * α) * (-2 + 2 * (r / α)) = -4 * α + 4 * r := by field_simp; ring
  have hc3 : (2 * α) * (-2 + 2 * r / α) = -4 * α + 4 * r := by field_simp; ring
  have hc4 : (2 * α) * (1 / 2 - r / α) = α - 2 * r := by field_simp
  simp only [mul_add, ← mul_assoc, ← map_mul, hc1, hc2, hc3, hc4]

/-- Shifted generator coefficient vector for `d = 1`, `p = 3`. -/
theorem unifiedBeta_one_three (lam : K) :
    unifiedBeta 1 3 lam = ![
      lam ^ 2 / 2 - 2 * lam + 11 / 6,
      -3 * lam ^ 2 / 2 + 5 * lam - 3,
      3 * lam ^ 2 / 2 - 4 * lam + 3 / 2,
      -lam ^ 2 / 2 + lam - 1 / 3] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring

/-- Shifted generator coefficient vector for `d = 1`, `p = 4`. -/
theorem unifiedBeta_one_four (lam : K) :
    unifiedBeta 1 4 lam = ![
      -lam ^ 3 / 6 + 5 * lam ^ 2 / 4 - 35 * lam / 12 + 25 / 12,
      2 * lam ^ 3 / 3 - 9 * lam ^ 2 / 2 + 26 * lam / 3 - 4,
      -lam ^ 3 + 6 * lam ^ 2 - 19 * lam / 2 + 3,
      2 * lam ^ 3 / 3 - 7 * lam ^ 2 / 2 + 14 * lam / 3 - 4 / 3,
      -lam ^ 3 / 6 + 3 * lam ^ 2 / 4 - 11 * lam / 12 + 1 / 4] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring

/-- Shifted generator coefficient vector for `d = 1`, `p = 5`. -/
theorem unifiedBeta_one_five (lam : K) :
    unifiedBeta 1 5 lam = ![
      lam ^ 4 / 24 - lam ^ 3 / 2 + 17 * lam ^ 2 / 8 - 15 * lam / 4 + 137 / 60,
      -5 * lam ^ 4 / 24 + 7 * lam ^ 3 / 3 - 71 * lam ^ 2 / 8 + 77 * lam / 6 - 5,
      5 * lam ^ 4 / 12 - 13 * lam ^ 3 / 3 + 59 * lam ^ 2 / 4 - 107 * lam / 6 + 5,
      -5 * lam ^ 4 / 12 + 4 * lam ^ 3 - 49 * lam ^ 2 / 4 + 13 * lam - 10 / 3,
      5 * lam ^ 4 / 24 - 11 * lam ^ 3 / 6 + 41 * lam ^ 2 / 8 - 61 * lam / 12 + 5 / 4,
      -lam ^ 4 / 24 + lam ^ 3 / 3 - 7 * lam ^ 2 / 8 + 5 * lam / 6 - 1 / 5] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring

/-- Shifted generator coefficient vector for `d = 2`, `p = 1`: `![1, -2, 1]`. -/
theorem unifiedBeta_two_one (lam : K) :
    unifiedBeta 2 1 lam = ![1, -2, 1] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 2`, `p = 2`. -/
theorem unifiedBeta_two_two (lam : K) :
    unifiedBeta 2 2 lam = ![-lam + 2, 3 * lam - 5, -3 * lam + 4, lam - 1] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 2`, `p = 3`. -/
theorem unifiedBeta_two_three (lam : K) :
    unifiedBeta 2 3 lam = ![
      lam ^ 2 / 2 - 5 * lam / 2 + 35 / 12,
      -2 * lam ^ 2 + 9 * lam - 26 / 3,
      3 * lam ^ 2 - 12 * lam + 19 / 2,
      -2 * lam ^ 2 + 7 * lam - 14 / 3,
      lam ^ 2 / 2 - 3 * lam / 2 + 11 / 12] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 2`, `p = 4`. -/
theorem unifiedBeta_two_four (lam : K) :
    unifiedBeta 2 4 lam = ![
      -lam ^ 3 / 6 + 3 * lam ^ 2 / 2 - 17 * lam / 4 + 15 / 4,
      5 * lam ^ 3 / 6 - 7 * lam ^ 2 + 71 * lam / 4 - 77 / 6,
      -5 * lam ^ 3 / 3 + 13 * lam ^ 2 - 59 * lam / 2 + 107 / 6,
      5 * lam ^ 3 / 3 - 12 * lam ^ 2 + 49 * lam / 2 - 13,
      -5 * lam ^ 3 / 6 + 11 * lam ^ 2 / 2 - 41 * lam / 4 + 61 / 12,
      lam ^ 3 / 6 - lam ^ 2 + 7 * lam / 4 - 5 / 6] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 2`, `p = 5`. -/
theorem unifiedBeta_two_five (lam : K) :
    unifiedBeta 2 5 lam = ![
      lam ^ 4 / 24 - 7 * lam ^ 3 / 12 + 35 * lam ^ 2 / 12 - 49 * lam / 8 + 203 / 45,
      -lam ^ 4 / 4 + 10 * lam ^ 3 / 3 - 31 * lam ^ 2 / 2 + 29 * lam - 87 / 5,
      5 * lam ^ 4 / 8 - 95 * lam ^ 3 / 12 + 137 * lam ^ 2 / 4 - 461 * lam / 8 + 117 / 4,
      -5 * lam ^ 4 / 6 + 10 * lam ^ 3 - 121 * lam ^ 2 / 3 + 62 * lam - 254 / 9,
      5 * lam ^ 4 / 8 - 85 * lam ^ 3 / 12 + 107 * lam ^ 2 / 4 - 307 * lam / 8 + 33 / 2,
      -lam ^ 4 / 4 + 8 * lam ^ 3 / 3 - 19 * lam ^ 2 / 2 + 13 * lam - 27 / 5,
      lam ^ 4 / 24 - 5 * lam ^ 3 / 12 + 17 * lam ^ 2 / 12 - 15 * lam / 8 + 137 / 180] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 3`, `p = 1`: `![1, -3, 3, -1]`. -/
theorem unifiedBeta_three_one (lam : K) :
    unifiedBeta 3 1 lam = ![1, -3, 3, -1] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 3`, `p = 2`. -/
theorem unifiedBeta_three_two (lam : K) :
    unifiedBeta 3 2 lam =
      ![-lam + 5 / 2, 4 * lam - 9, -6 * lam + 12, 4 * lam - 7, -lam + 3 / 2] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 3`, `p = 3`. -/
theorem unifiedBeta_three_three (lam : K) :
    unifiedBeta 3 3 lam = ![
      lam ^ 2 / 2 - 3 * lam + 17 / 4,
      -5 * lam ^ 2 / 2 + 14 * lam - 71 / 4,
      5 * lam ^ 2 - 26 * lam + 59 / 2,
      -5 * lam ^ 2 + 24 * lam - 49 / 2,
      5 * lam ^ 2 / 2 - 11 * lam + 41 / 4,
      -lam ^ 2 / 2 + 2 * lam - 7 / 4] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 3`, `p = 4`. -/
theorem unifiedBeta_three_four (lam : K) :
    unifiedBeta 3 4 lam = ![
      -lam ^ 3 / 6 + 7 * lam ^ 2 / 4 - 35 * lam / 6 + 49 / 8,
      lam ^ 3 - 10 * lam ^ 2 + 31 * lam - 29,
      -5 * lam ^ 3 / 2 + 95 * lam ^ 2 / 4 - 137 * lam / 2 + 461 / 8,
      10 * lam ^ 3 / 3 - 30 * lam ^ 2 + 242 * lam / 3 - 62,
      -5 * lam ^ 3 / 2 + 85 * lam ^ 2 / 4 - 107 * lam / 2 + 307 / 8,
      lam ^ 3 - 8 * lam ^ 2 + 19 * lam - 13,
      -lam ^ 3 / 6 + 5 * lam ^ 2 / 4 - 17 * lam / 6 + 15 / 8] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

/-- Shifted generator coefficient vector for `d = 3`, `p = 5`. -/
theorem unifiedBeta_three_five (lam : K) :
    unifiedBeta 3 5 lam = ![
      lam ^ 4 / 24 - 2 * lam ^ 3 / 3 + 23 * lam ^ 2 / 6 - 28 * lam / 3 + 967 / 120,
      -7 * lam ^ 4 / 24 + 9 * lam ^ 3 / 2 - 295 * lam ^ 2 / 12 + 111 * lam / 2 - 638 / 15,
      7 * lam ^ 4 / 8 - 13 * lam ^ 3 + 135 * lam ^ 2 / 2 - 142 * lam + 3929 / 40,
      -35 * lam ^ 4 / 24 + 125 * lam ^ 3 / 6 - 1235 * lam ^ 2 / 12 + 1219 * lam / 6 - 389 / 3,
      35 * lam ^ 4 / 24 - 20 * lam ^ 3 + 565 * lam ^ 2 / 6 - 176 * lam + 2545 / 24,
      -7 * lam ^ 4 / 8 + 23 * lam ^ 3 / 2 - 207 * lam ^ 2 / 4 + 185 * lam / 2 - 268 / 5,
      7 * lam ^ 4 / 24 - 11 * lam ^ 3 / 3 + 95 * lam ^ 2 / 6 - 82 * lam / 3 + 1849 / 120,
      -lam ^ 4 / 24 + lam ^ 3 / 2 - 25 * lam ^ 2 / 12 + 7 * lam / 2 - 29 / 15] := by
  refine unifiedBeta_eq_of_moments (by decide) lam _ fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_succ, Nat.factorial] <;> ring

end ShiftedTables

/-! ### 5. Concrete source-errata discrepancy witnesses -/

section DiscrepancyWitnesses

/-- At `p = 2, λ = 0, j = 0`, replacing `λ - l` by `λ - j` in the inner product gives `0` rather
than `unifiedBeta 1 2 (0 : ℝ) 0 = 3 / 2`. -/
theorem printed_explicitBeta_two_zero_ne_unifiedBeta :
    (-(∑ m ∈ (univ : Finset (Fin 3)).erase 0,
        ∏ _l ∈ ((univ : Finset (Fin 3)).erase 0).erase m, ((0 : ℝ) - ((0 : Fin 3) : ℝ))) *
      ∏ m ∈ (univ : Finset (Fin 3)).erase 0, (((0 : Fin 3) : ℝ) - (m : ℝ))⁻¹) ≠
      unifiedBeta 1 2 (0 : ℝ) 0 := by
  rw [unifiedBeta_one_two]
  simp [Fin.sum_univ_succ]
  norm_num

/-- At `α = 1 > 0, p = 2, λ = 0`, using prefactor `1 / (p + 1)` gives `-2 / 3` rather than
`unifiedErrorCoeff 1 1 2 (0 : ℝ) 3 = -1 / 3`. -/
theorem printed_errorCont_two_zero_ne_unifiedErrorCoeff :
    (1 / ((2 : ℝ) + 1)) * (∑ j : Fin 3, ((0 : ℝ) - (j : ℝ)) ^ 3 * unifiedBeta 1 2 (0 : ℝ) j) ≠
      unifiedErrorCoeff 1 1 2 (0 : ℝ) 3 := by
  rw [unifiedErrorCoeff_one_leading, unifiedBeta_one_two]
  simp [Fin.sum_univ_succ, Nat.factorial]
  norm_num

/-- At `p = 2`, the polynomial `3/2 - 2X + 3/2 X^2` evaluates to `1` at `X = 1` and differs from
`lubichPoly 2 : ℝ[X]`. -/
theorem printed_lubich_two_ne_lubichPoly :
    (C (3 / 2 : ℝ) - C 2 * X + C (3 / 2) * X ^ 2) ≠ (lubichPoly 2 : ℝ[X]) := by
  intro h
  have hev := congr_arg (Polynomial.eval 1) h
  rw [lubichPoly_two] at hev
  simp at hev
  norm_num at hev

/-- Omitting `X ^ 2` on the quadratic term `(1/2 - r/α)` at `r = 0, α = 1` yields a linear
polynomial unequal to `unifiedPoly 1 2 (0 / 1 : ℝ)`. -/
theorem printed_nasir_nafa_two_ne_unifiedPoly :
    (C (3 / 2 - (0 : ℝ) / 1) + C (-2 + 2 * (0 : ℝ) / 1) * X + C (1 / 2 - (0 : ℝ) / 1)) ≠
      unifiedPoly 1 2 ((0 : ℝ) / 1) := by
  intro h
  have hc := congr_arg (fun P : ℝ[X] ↦ P.coeff 2) h
  rw [unifiedPoly_nasir_nafa_two 0 one_ne_zero] at hc
  simp at hc

end DiscrepancyWitnesses

end Papers.arxiv_2105_12997
