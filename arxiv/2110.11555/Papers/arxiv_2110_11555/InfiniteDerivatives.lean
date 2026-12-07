module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Dalaklis, Kiko Kawamura, Tobey
   Mathis, Michalis Paizanis, "The partial derivative of Okamoto's functions with respect to the
   parameter", arXiv:2110.11555, https://arxiv.org/abs/2110.11555. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11555.KawamuraFunction

import Mathlib.Topology.Order.Basic

/-!
# Improper Infinite Derivatives of Kawamura's Function (Theorem 1.1)

This module formalizes Section 3 (``) of Dalaklis, Kawamura, Mathis, and
Paizanis (`arXiv:2110.11555v2`), characterizing the points `x ∈ [0, 1]` where `kawamuraFun`
possesses a right-hand, left-hand, or two-sided improper infinite derivative `±∞`:

1. **Score function `f(a, b; x)` and global secant slope bounds**:
   * `ternaryScore a b x := 3 I_0(a, b; x) - 6 I_1(a, b; x) + 3 I_2(a, b; x)` and the identity
     `ternaryScore 1 n x = 3 (n - 3 I_1(1, n; x))`.
   * Global secant bounds `-6 (v - u) ≤ Φ(v) - Φ(u) ≤ 3 (v - u)` for all `u ≤ v` in `ℝ`
     (`phiSawtooth_secant_bounds`), yielding `-6 ≤ D_n(x, h) ≤ 3` for every `n : ℕ`.
2. **Four-sum decomposition (`\Sigma_1 + \Sigma_2 + \Sigma_3 + \Sigma_4`)**:
   for all `0 ≤ x < x + h < 1` and `p ≥ 1` with `3⁻ᵖ ≤ h < 3⁻⁽ᵖ⁻¹⁾`, analyzing the three regimes
   `k_0 ≤ p - 3`, `k_0 = p - 2`, and `k_0 = p - 1` yields the uniform difference-quotient bounds
   (`kawamuraFun_right_diff_quot_bounds`):
   `3 (p - 1 - 3 I_1(1, p - 1; x)) - 27 ≤ (K(x + h) - K(x)) / h` and
   `(K(x + h) - K(x)) / h ≤ 3 (p - 1 - 3 I_1(1, p - 1; x)) + 18`.
3. **Complete characterization of infinite derivatives (Theorem 1.1 / ``)**:
   for every `x ∈ [0, 1]`,
   * `K'_+(x) = +∞ ↔ K'_-(x) = +∞ ↔ K'(x) = +∞ ↔ n - 3 I_1(1, n; x) → +∞`, and
   * `K'_+(x) = -∞ ↔ K'_-(x) = -∞ ↔ K'(x) = -∞ ↔ n - 3 I_1(1, n; x) → -∞`,
   using oddness `K(x) = -K(1 - x)` (`kawamuraFun_one_sub`) and ternary digit complementation.

## Main declarations

* `ternaryScore`, `ternaryScore_one_eq`, `ternaryScore_eq_sum_range`.
* `phiSawtooth_secant_bounds`, `kawamuraDiffTerm`, `kawamuraDiffTerm_bounds`,
  `hasSum_kawamuraDiffTerm`.
* `kawamuraFun_right_diff_quot_bounds`.
* `tendsto_kawamuraFun_right_atTop_iff`, `tendsto_kawamuraFun_right_atBot_iff`,
  `tendsto_kawamuraFun_left_atTop_iff`, `tendsto_kawamuraFun_left_atBot_iff`,
  `kawamuraFun_hasPosInfDeriv_iff`, `kawamuraFun_hasNegInfDeriv_iff`.

## Source correspondence

* `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`):
  * Section 3, `` (Theorem 1.1) — all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2110_11555

/-! ### 1. Score Function `f(a, b; x)` and Global Secant Slope Bounds -/

section ScoreAndSecants

/-- Digit score `f(a, b; x) := 3 I_0(a, b; x) - 6 I_1(a, b; x) + 3 I_2(a, b; x)` from Section 3. -/
noncomputable def ternaryScore (a b : ℕ) (x : ℝ) : ℝ :=
  3 * (ternaryDigitCount 0 a b x : ℝ) - 6 * (ternaryDigitCount 1 a b x : ℝ) +
    3 * (ternaryDigitCount 2 a b x : ℝ)

theorem ternaryScore_def (a b : ℕ) (x : ℝ) :
    ternaryScore a b x =
      3 * (ternaryDigitCount 0 a b x : ℝ) - 6 * (ternaryDigitCount 1 a b x : ℝ) +
        3 * (ternaryDigitCount 2 a b x : ℝ) :=
  rfl

/-- Identity `f(1, n; x) = 3 (n - 3 I_1(1, n; x))`. -/
theorem ternaryScore_one_eq (n : ℕ) (x : ℝ) :
    ternaryScore 1 n x = 3 * ((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) := by
  have hZ := three_mul_digitWeight_eq n x
  have hR : ((3 * (ternaryDigitCount 0 1 n x : ℤ) - 6 * (ternaryDigitCount 1 1 n x : ℤ) +
      3 * (ternaryDigitCount 2 1 n x : ℤ) : ℤ) : ℝ) =
      ((3 * ((n : ℤ) - 3 * (ternaryOneCount 1 n x : ℤ)) : ℤ) : ℝ) :=
    congrArg Int.cast hZ
  push_cast at hR
  exact hR

/-- Range-sum representation
`f(1, m; x) = ∑ n ∈ Finset.range m, (if ε_{n+1}(x) = 1 then -6 else 3)`. -/
theorem ternaryScore_eq_sum_range (m : ℕ) (x : ℝ) :
    ternaryScore 1 m x =
      ∑ n ∈ Finset.range m, if ternaryDigit x (n + 1) = 1 then (-6 : ℝ) else 3 := by
  rw [ternaryScore_one_eq]
  have hcard : ternaryOneCount 1 m x =
      ((Finset.range m).filter fun n ↦ ternaryDigit x (n + 1) = 1).card := by
    rw [ternaryOneCount_def, ternaryDigitCount_def]
    refine Finset.card_bij (fun j _ ↦ j - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
      exact ⟨by omega, by rw [Nat.sub_add_cancel hj.2.1]; exact hj.2.2⟩
    · intro j₁ hj₁ j₂ hj₂ _
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨n + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega, hn.2⟩
  have hsum : (∑ n ∈ Finset.range m, if ternaryDigit x (n + 1) = 1 then (-6 : ℝ) else 3) =
      ∑ n ∈ Finset.range m, ((3 : ℝ) + if ternaryDigit x (n + 1) = 1 then (-9 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> norm_num
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hcard]
  ring

/-- Secant slope bounds `-6 (v - u) ≤ Φ(v) - Φ(u) ≤ 3 (v - u)` on `[0, 1]`. -/
theorem phiSawtooth_unit_secant_bounds {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    -6 * (v - u) ≤ phiSawtooth v - phiSawtooth u ∧
      phiSawtooth v - phiSawtooth u ≤ 3 * (v - u) := by
  by_cases hu13 : u ≤ 1 / 3
  · rw [phiSawtooth_eq_left hu0 hu13]
    by_cases hv13 : v ≤ 1 / 3
    · rw [phiSawtooth_eq_left (hu0.trans huv) hv13]
      exact ⟨by linarith, by linarith⟩
    · push Not at hv13
      by_cases hv23 : v ≤ 2 / 3
      · rw [phiSawtooth_eq_mid hv13.le hv23]
        exact ⟨by linarith, by linarith⟩
      · push Not at hv23
        rw [phiSawtooth_eq_right hv23.le hv1]
        exact ⟨by linarith, by linarith⟩
  · push Not at hu13
    by_cases hu23 : u ≤ 2 / 3
    · rw [phiSawtooth_eq_mid hu13.le hu23]
      by_cases hv23 : v ≤ 2 / 3
      · rw [phiSawtooth_eq_mid (hu13.le.trans huv) hv23]
        exact ⟨by linarith, by linarith⟩
      · push Not at hv23
        rw [phiSawtooth_eq_right hv23.le hv1]
        exact ⟨by linarith, by linarith⟩
    · push Not at hu23
      rw [phiSawtooth_eq_right hu23.le (huv.trans hv1),
        phiSawtooth_eq_right (hu23.le.trans huv) hv1]
      exact ⟨by linarith, by linarith⟩

/-- Global secant slope bounds `-6 (v - u) ≤ Φ(v) - Φ(u) ≤ 3 (v - u)` for all `u ≤ v` in `ℝ`. -/
theorem phiSawtooth_secant_bounds {u v : ℝ} (huv : u ≤ v) :
    -6 * (v - u) ≤ phiSawtooth v - phiSawtooth u ∧
      phiSawtooth v - phiSawtooth u ≤ 3 * (v - u) := by
  have hfl_le : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono huv
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hfl_le)
  induction m generalizing u v with
  | zero =>
    have hfl_eq : ⌊v⌋ = ⌊u⌋ := by omega
    set k : ℤ := ⌊u⌋
    have hu_shift : u = (u - (k : ℝ)) + (k : ℝ) := by ring
    have hv_shift : v = (v - (k : ℝ)) + (k : ℝ) := by ring
    have hu0 : 0 ≤ u - (k : ℝ) := sub_nonneg.mpr (Int.floor_le u)
    have hv1 : v - (k : ℝ) ≤ 1 := by
      have hlt : v < (k : ℝ) + 1 := by rw [← hfl_eq]; exact Int.lt_floor_add_one v
      linarith
    rw [hu_shift, hv_shift, phiSawtooth_add_intCast, phiSawtooth_add_intCast]
    have hunit := phiSawtooth_unit_secant_bounds hu0 (by linarith) hv1
    simpa [sub_sub_sub_cancel_right] using hunit
  | succ m ih =>
    set k : ℤ := ⌊u⌋
    set w : ℝ := ((k + 1 : ℤ) : ℝ)
    have huw : u ≤ w := by
      dsimp only [w]; push_cast; exact (Int.lt_floor_add_one u).le
    have hwv : w ≤ v := by
      have hk1_le : k + 1 ≤ ⌊v⌋ := by omega
      have hcast : ((k + 1 : ℤ) : ℝ) ≤ (⌊v⌋ : ℝ) := Int.cast_le.mpr hk1_le
      exact hcast.trans (Int.floor_le v)
    have hfl_w : ⌊w⌋ = k + 1 := Int.floor_intCast (k + 1)
    have h1 : -6 * (w - u) ≤ phiSawtooth w - phiSawtooth u ∧
        phiSawtooth w - phiSawtooth u ≤ 3 * (w - u) := by
      have hu_shift : u = (u - (k : ℝ)) + (k : ℝ) := by ring
      have hw_shift : w = 1 + (k : ℝ) := by dsimp only [w]; push_cast; ring
      have hu0 : 0 ≤ u - (k : ℝ) := sub_nonneg.mpr (Int.floor_le u)
      have hu1 : u - (k : ℝ) ≤ 1 := by linarith [show w - (k : ℝ) = 1 by linarith]
      rw [hu_shift, hw_shift, phiSawtooth_add_intCast, phiSawtooth_add_intCast]
      have hunit := phiSawtooth_unit_secant_bounds hu0 hu1 le_rfl
      exact ⟨by linarith [hunit.1], by linarith [hunit.2]⟩
    have h2 := ih hwv (by rw [hfl_w]; omega) (by rw [hfl_w]; omega)
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- `n`-th normalized difference quotient `D_n(x, h) := (Φ(3^n (x + h)) - Φ(3^n x)) / (3^n h)`. -/
noncomputable def kawamuraDiffTerm (x h : ℝ) (n : ℕ) : ℝ :=
  (phiSawtooth ((3 : ℝ) ^ n * (x + h)) - phiSawtooth ((3 : ℝ) ^ n * x)) / ((3 : ℝ) ^ n * h)

theorem kawamuraDiffTerm_def (x h : ℝ) (n : ℕ) :
    kawamuraDiffTerm x h n =
      (phiSawtooth ((3 : ℝ) ^ n * (x + h)) - phiSawtooth ((3 : ℝ) ^ n * x)) / ((3 : ℝ) ^ n * h) :=
  rfl

/-- Uniform bounds `-6 ≤ D_n(x, h) ≤ 3` for all `h > 0` and `n : ℕ`. -/
theorem kawamuraDiffTerm_bounds {x h : ℝ} (hh : 0 < h) (n : ℕ) :
    -6 ≤ kawamuraDiffTerm x h n ∧ kawamuraDiffTerm x h n ≤ 3 := by
  have hden : 0 < (3 : ℝ) ^ n * h := by positivity
  have hle : (3 : ℝ) ^ n * x ≤ (3 : ℝ) ^ n * (x + h) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨hlo, hhi⟩ := phiSawtooth_secant_bounds hle
  have hsub : (3 : ℝ) ^ n * (x + h) - (3 : ℝ) ^ n * x = (3 : ℝ) ^ n * h := by ring
  rw [hsub] at hlo hhi
  rw [kawamuraDiffTerm_def]
  refine ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩

/-- Series decomposition `(K(x + h) - K(x)) / h = ∑' n : ℕ, D_n(x, h)` for `h ≠ 0`. -/
theorem hasSum_kawamuraDiffTerm {x h : ℝ} (hh : h ≠ 0) :
    HasSum (kawamuraDiffTerm x h) ((kawamuraFun (x + h) - kawamuraFun x) / h) := by
  have hsub : HasSum (fun n : ℕ ↦
      (1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * (x + h)) -
        (1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x))
      (kawamuraFun (x + h) - kawamuraFun x) :=
    (summable_kawamuraFun_term (x + h)).hasSum.sub (summable_kawamuraFun_term x).hasSum
  have hdiv := hsub.div_const h
  convert hdiv using 1
  ext n
  rw [kawamuraDiffTerm_def, one_div, inv_pow]
  field_simp [hh, (show (3 : ℝ) ^ n ≠ 0 by positivity)]

end ScoreAndSecants

/-! ### 2. Ternary Scale `p(h)`, Common Prefix `k_0`, and the 4-Sum Bounds -/

section FourSumDecomposition

/-- Existence of the ternary scale `p ≥ 1` with `(1 / 3) ^ p ≤ h < (1 / 3) ^ (p - 1)` for
`0 < h < 1`. -/
theorem exists_ternary_scale {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∃ p : ℕ, 1 ≤ p ∧ (1 / 3 : ℝ) ^ p ≤ h ∧ h < (1 / 3 : ℝ) ^ (p - 1) := by
  have ht : ∃ n : ℕ, (1 / 3 : ℝ) ^ n ≤ h := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hh0))
    exact ⟨N, (hN N le_rfl).le⟩
  let p := Nat.find ht
  have hp_le : (1 / 3 : ℝ) ^ p ≤ h := Nat.find_spec ht
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hp_eq : p = 0 := by omega
    rw [hp_eq, pow_zero] at hp_le
    linarith
  have hp_lt : h < (1 / 3 : ℝ) ^ (p - 1) := by
    by_contra hge
    push Not at hge
    have hlt_p : p - 1 < p := by omega
    exact Nat.find_min ht hlt_p hge
  exact ⟨p, hp_pos, hp_le, hp_lt⟩

private lemma tsum_inv_three_pow_tail (k : ℕ) :
    (∑' m : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + 1 + m)) = (1 / 3 : ℝ) ^ k := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (k + 1 + m)) =
      fun m : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ m := by
    ext m
    rw [pow_add, pow_add, pow_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring_nf
    simp [one_div, inv_pow]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), one_div, inv_pow]
  ring

private lemma ofDigits_sub_ofDigits_le_tail {a b : ℕ → Fin 3} {k : ℕ}
    (hpre : ∀ j < k, a j = b j) :
    Real.ofDigits b - Real.ofDigits a ≤ (1 / 3 : ℝ) ^ k := by
  rw [Real.ofDigits_eq_sum_add_ofDigits b k, Real.ofDigits_eq_sum_add_ofDigits a k]
  have hsum : ∑ i ∈ Finset.range k, Real.ofDigitsTerm b i =
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm a i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Real.ofDigitsTerm, hpre i (Finset.mem_range.mp hi)]
  rw [hsum]
  have hle1 : Real.ofDigits (fun i ↦ b (i + k)) ≤ 1 := Real.ofDigits_le_one _
  have hge0 : 0 ≤ Real.ofDigits (fun i ↦ a (i + k)) := Real.ofDigits_nonneg _
  rw [one_div, inv_pow]
  nlinarith [show (0 : ℝ) < ((3 : ℝ) ^ k)⁻¹ by positivity]

private lemma digits_sub_digits_le_tail {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) {k : ℕ}
    (hpre : ∀ j < k, ternaryDigit x (j + 1) = ternaryDigit y (j + 1)) :
    y - x ≤ (1 / 3 : ℝ) ^ k := by
  have hpre' : ∀ j < k, Real.digits x 3 j = Real.digits y 3 j := by
    intro j hj
    apply Fin.ext
    have h := hpre j hj
    rwa [ternaryDigit_of_ne_one hx.2.ne (by omega),
      ternaryDigit_of_ne_one hy.2.ne (by omega)] at h
  conv_lhs => rw [← Real.ofDigits_digits (b := 3) (by norm_num) hy,
    ← Real.ofDigits_digits (b := 3) (by norm_num) hx]
  exact ofDigits_sub_ofDigits_le_tail hpre'

private lemma three_pow_mul_sub_block_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    let M : ℤ := ∑ j ∈ Finset.range n, (ternaryDigit x (j + 1) : ℤ) * (3 : ℤ) ^ (n - 1 - j)
    ((ternaryDigit x (n + 1) : ℝ) / 3 ≤ (3 : ℝ) ^ n * x - (M : ℝ)) ∧
      ((3 : ℝ) ^ n * x - (M : ℝ) ≤ ((ternaryDigit x (n + 1) : ℝ) + 1) / 3) := by
  intro M
  have hdig : ∀ k : ℕ, ((Real.digits x 3 k : ℕ) : ℝ) * ((3 : ℝ) ^ (k + 1))⁻¹ =
      (ternaryDigit x (k + 1) : ℝ) / (3 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [ternaryDigit_of_ne_one hx.2.ne (by omega), Nat.add_sub_cancel, div_eq_mul_inv]
  have hx_eq : x = (∑ j ∈ Finset.range n, (ternaryDigit x (j + 1) : ℝ) / (3 : ℝ) ^ (j + 1)) +
      (1 / 3 : ℝ) ^ n * Real.ofDigits (fun i ↦ Real.digits x 3 (i + n)) := by
    have hx_dig := Real.ofDigits_digits (b := 3) (by norm_num) hx
    rw [Real.ofDigits_eq_sum_add_ofDigits _ n] at hx_dig
    conv_lhs => rw [← hx_dig]
    rw [one_div, inv_pow]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.ofDigitsTerm]
    exact hdig j
  have hM_mul : (3 : ℝ) ^ n *
      (∑ j ∈ Finset.range n, (ternaryDigit x (j + 1) : ℝ) / (3 : ℝ) ^ (j + 1)) = (M : ℝ) := by
    dsimp only [M]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 1 - j) * (3 : ℝ) ^ (j + 1) := by
      rw [← pow_add, show n - 1 - j + (j + 1) = n by omega]
    rw [hpow, div_eq_mul_inv, ← mul_assoc, mul_right_comm ((3 : ℝ) ^ (n - 1 - j)),
      mul_assoc _ ((3 : ℝ) ^ (j + 1)), mul_inv_cancel₀ (by positivity), mul_one, mul_comm]
  have hrem : (3 : ℝ) ^ n * x - (M : ℝ) =
      Real.ofDigits (fun i ↦ Real.digits x 3 (i + n)) := by
    conv_lhs => rw [hx_eq]
    rw [mul_add, hM_mul, ← mul_assoc, one_div, inv_pow,
      mul_inv_cancel₀ (by positivity), one_mul]
    ring
  rw [hrem, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one]
  have h0 : ((Real.digits x 3 n : ℕ) : ℝ) * (((3 : ℝ) ^ 1)⁻¹) =
      (ternaryDigit x (n + 1) : ℝ) / 3 := by
    rw [pow_one, ternaryDigit_of_ne_one hx.2.ne (by omega), Nat.add_sub_cancel, div_eq_mul_inv]
  simp only [zero_add, Real.ofDigitsTerm, Nat.cast_ofNat] at h0 ⊢
  rw [h0]
  have htail_ge : 0 ≤ Real.ofDigits (fun i ↦ Real.digits x 3 (i + 1 + n)) := Real.ofDigits_nonneg _
  have htail_le : Real.ofDigits (fun i ↦ Real.digits x 3 (i + 1 + n)) ≤ 1 := Real.ofDigits_le_one _
  refine ⟨by linarith, ?_⟩
  linarith [show ((ternaryDigit x (n + 1) : ℝ) + 1) / 3 =
    (ternaryDigit x (n + 1) : ℝ) / 3 + 1 / 3 by ring]

private lemma ofDigits_digits_shift_lt_one {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    Real.ofDigits (fun i ↦ Real.digits y 3 (i + k)) < 1 := by
  rw [Real.ofDigits_lt_one_iff (b := 3) (by norm_num)]
  obtain ⟨m, hm_ge, hm_lt⟩ := Real.isProperDigits_digits (b := 3) (by norm_num) hy k
  refine ⟨m - k, ?_⟩
  rwa [Nat.sub_add_cancel hm_ge]

/-- **Section 3 uniform difference-quotient bounds (``)**:
for all `0 ≤ x < x + h < 1` and `p ≥ 1` with `(1 / 3) ^ p ≤ h < (1 / 3) ^ (p - 1)`,
`f(1, p - 1; x) - 27 ≤ (K(x + h) - K(x)) / h ≤ f(1, p - 1; x) + 18`. -/
theorem kawamuraFun_right_diff_quot_bounds {x h : ℝ} (hx0 : 0 ≤ x) (hh0 : 0 < h)
    (hxh1 : x + h < 1) {p : ℕ} (hp1 : 1 ≤ p) (hp_lo : (1 / 3 : ℝ) ^ p ≤ h)
    (hp_hi : h < (1 / 3 : ℝ) ^ (p - 1)) :
    ternaryScore 1 (p - 1) x - 27 ≤ (kawamuraFun (x + h) - kawamuraFun x) / h ∧
      (kawamuraFun (x + h) - kawamuraFun x) / h ≤ ternaryScore 1 (p - 1) x + 18 := by
  have hx1 : x < 1 := by linarith
  have hx_mem : x ∈ Ico (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hxh_mem : x + h ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hxh1⟩
  have hdiff_ne : ∃ n : ℕ, ternaryDigit x (n + 1) ≠ ternaryDigit (x + h) (n + 1) := by
    by_contra hall
    push Not at hall
    have hle := digits_sub_digits_le_tail hx_mem hxh_mem (k := p + 1) (fun j _ ↦ hall j)
    have hlt_pow : (1 / 3 : ℝ) ^ (p + 1) < (1 / 3 : ℝ) ^ p :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith [show (x + h) - x = h by ring]
  let k₀ := Nat.find hdiff_ne
  have hk0_ne : ternaryDigit x (k₀ + 1) ≠ ternaryDigit (x + h) (k₀ + 1) := Nat.find_spec hdiff_ne
  have hk0_pre : ∀ j < k₀, ternaryDigit x (j + 1) = ternaryDigit (x + h) (j + 1) := by
    intro j hj
    by_contra hne
    exact Nat.find_min hdiff_ne hj hne
  -- Step A: `ε_{k₀ + 1}(x) < ε_{k₀ + 1}(x + h)` because `x < x + h`.
  have hk0_lt : ternaryDigit x (k₀ + 1) < ternaryDigit (x + h) (k₀ + 1) := by
    by_contra hge
    push Not at hge
    have hgt : ternaryDigit (x + h) (k₀ + 1) < ternaryDigit x (k₀ + 1) := by omega
    have hsum_pre : ∑ i ∈ Finset.range k₀, Real.ofDigitsTerm (Real.digits (x + h) 3) i =
        ∑ i ∈ Finset.range k₀, Real.ofDigitsTerm (Real.digits x 3) i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k₀ := Finset.mem_range.mp hi
      have hd_eq : (Real.digits (x + h) 3 i : ℕ) = (Real.digits x 3 i : ℕ) := by
        have h1 := hk0_pre i hik
        rw [ternaryDigit_of_ne_one hx1.ne (by omega),
          ternaryDigit_of_ne_one hxh1.ne (by omega)] at h1
        simp only [Nat.add_sub_cancel] at h1
        exact h1.symm
      simp only [Real.ofDigitsTerm, hd_eq]
    have hdig_k0 : (Real.digits (x + h) 3 k₀ : ℕ) + 1 ≤ (Real.digits x 3 k₀ : ℕ) := by
      have h1 := ternaryDigit_of_ne_one hxh1.ne (show 1 ≤ k₀ + 1 by omega)
      have h2 := ternaryDigit_of_ne_one hx1.ne (show 1 ≤ k₀ + 1 by omega)
      rw [Nat.add_sub_cancel] at h1 h2
      omega
    have hterm_k0 : Real.ofDigitsTerm (Real.digits (x + h) 3) k₀ +
        ((3 : ℝ) ^ (k₀ + 1))⁻¹ ≤ Real.ofDigitsTerm (Real.digits x 3) k₀ := by
      simp only [Real.ofDigitsTerm]
      have hcast : ((Real.digits (x + h) 3 k₀ : ℕ) : ℝ) + 1 ≤ ((Real.digits x 3 k₀ : ℕ) : ℝ) := by
        exact_mod_cast hdig_k0
      nlinarith [show (0 : ℝ) < ((3 : ℝ) ^ (k₀ + 1))⁻¹ by positivity]
    have htail_lt : Real.ofDigits (fun i ↦ Real.digits (x + h) 3 (i + (k₀ + 1))) < 1 :=
      ofDigits_digits_shift_lt_one hxh_mem (k₀ + 1)
    have htail_ge : 0 ≤ Real.ofDigits (fun i ↦ Real.digits x 3 (i + (k₀ + 1))) :=
      Real.ofDigits_nonneg _
    have hxh_eq := Real.ofDigits_digits (b := 3) (by norm_num) hxh_mem
    have hx_eq := Real.ofDigits_digits (b := 3) (by norm_num) hx_mem
    rw [Real.ofDigits_eq_sum_add_ofDigits _ (k₀ + 1), Finset.sum_range_succ] at hxh_eq hx_eq
    nlinarith [show (0 : ℝ) < ((3 : ℝ) ^ (k₀ + 1))⁻¹ by positivity]
  -- Step B: `k₀ ≤ p - 1`.
  have hk0_le_p1 : k₀ ≤ p - 1 := by
    by_contra hgt_p
    push Not at hgt_p
    have hp_le_k0 : p ≤ k₀ := by omega
    have hsum_pre : ∑ i ∈ Finset.range p, Real.ofDigitsTerm (Real.digits (x + h) 3) i =
        ∑ i ∈ Finset.range p, Real.ofDigitsTerm (Real.digits x 3) i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hip : i < k₀ := (Finset.mem_range.mp hi).trans_le hp_le_k0
      have hd_eq : (Real.digits (x + h) 3 i : ℕ) = (Real.digits x 3 i : ℕ) := by
        have h1 := hk0_pre i hip
        rw [ternaryDigit_of_ne_one hx1.ne (by omega),
          ternaryDigit_of_ne_one hxh1.ne (by omega)] at h1
        simp only [Nat.add_sub_cancel] at h1
        exact h1.symm
      simp only [Real.ofDigitsTerm, hd_eq]
    have htail_strict : Real.ofDigits (fun i ↦ Real.digits (x + h) 3 (i + p)) < 1 :=
      ofDigits_digits_shift_lt_one hxh_mem p
    have hxh_sub_lt : (x + h) - x < (1 / 3 : ℝ) ^ p := by
      have hxh_eq := Real.ofDigits_digits (b := 3) (by norm_num) hxh_mem
      have hx_eq := Real.ofDigits_digits (b := 3) (by norm_num) hx_mem
      rw [Real.ofDigits_eq_sum_add_ofDigits _ p] at hxh_eq hx_eq
      have hge0 : 0 ≤ Real.ofDigits (fun i ↦ Real.digits x 3 (i + p)) := Real.ofDigits_nonneg _
      have hpow_eq : ((3 : ℝ) ^ p)⁻¹ = (1 / 3 : ℝ) ^ p := by rw [one_div, inv_pow]
      nlinarith [show (0 : ℝ) < (1 / 3 : ℝ) ^ p by positivity]
    linarith
  -- Step C: Split `(K(x + h) - K(x)) / h` at `p - 1` and bound `Σ₄ := ∑' m, D_{p - 1 + m}(x, h)`.
  have hhasSum := hasSum_kawamuraDiffTerm (x := x) hh0.ne'
  have hsplit_p1 := hhasSum.summable.sum_add_tsum_nat_add (p - 1)
  rw [hhasSum.tsum_eq] at hsplit_p1
  have hSigma4 : |∑' m : ℕ, kawamuraDiffTerm x h (m + (p - 1))| ≤ 9 := by
    have hsumm4 : Summable fun m : ℕ ↦ kawamuraDiffTerm x h (m + (p - 1)) :=
      hhasSum.summable.comp_injective (add_left_injective (p - 1))
    have hterm4 : ∀ m : ℕ, |kawamuraDiffTerm x h (m + (p - 1))| ≤ 6 * (1 / 3 : ℝ) ^ m := by
      intro m
      rw [kawamuraDiffTerm_def, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (m + (p - 1)) * h)]
      have hnum_le : |phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * (x + h)) -
          phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * x)| ≤ 2 := by
        calc |phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * (x + h)) -
              phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * x)|
            ≤ |phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * (x + h))| +
                |phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * x)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (abs_phiSawtooth_le_one _) (abs_phiSawtooth_le_one _)
          _ = 2 := by norm_num
      have hden_ge : (1 / 3 : ℝ) * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + (p - 1)) * h := by
        have hp_mul : (3 : ℝ) ^ (m + (p - 1)) * (1 / 3 : ℝ) ^ p = (1 / 3 : ℝ) * (3 : ℝ) ^ m := by
          have hp_eq : p = (p - 1) + 1 := by omega
          rw [hp_eq, pow_add, pow_add, pow_one, one_div, inv_pow]
          simp only [Nat.add_sub_cancel]
          field_simp [(show (3 : ℝ) ^ m ≠ 0 by positivity),
            (show (3 : ℝ) ^ (p - 1) ≠ 0 by positivity)]
        calc (1 / 3 : ℝ) * (3 : ℝ) ^ m = (3 : ℝ) ^ (m + (p - 1)) * (1 / 3 : ℝ) ^ p := hp_mul.symm
          _ ≤ (3 : ℝ) ^ (m + (p - 1)) * h :=
              mul_le_mul_of_nonneg_left hp_lo (by positivity)
      have hden_pos : (0 : ℝ) < (1 / 3 : ℝ) * (3 : ℝ) ^ m := by positivity
      calc |phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * (x + h)) -
            phiSawtooth ((3 : ℝ) ^ (m + (p - 1)) * x)| / ((3 : ℝ) ^ (m + (p - 1)) * h)
          ≤ 2 / ((3 : ℝ) ^ (m + (p - 1)) * h) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ 2 / ((1 / 3 : ℝ) * (3 : ℝ) ^ m) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
        _ = 6 * (1 / 3 : ℝ) ^ m := by
            rw [one_div, inv_pow]; field_simp [(show (3 : ℝ) ^ m ≠ 0 by positivity)]; ring
    have hmaj4 : Summable fun m : ℕ ↦ 6 * (1 / 3 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 6
    have hnorm4 : Summable fun m : ℕ ↦ ‖kawamuraDiffTerm x h (m + (p - 1))‖ := by
      simpa only [Real.norm_eq_abs] using hsumm4.abs
    calc |∑' m : ℕ, kawamuraDiffTerm x h (m + (p - 1))|
        ≤ ∑' m : ℕ, |kawamuraDiffTerm x h (m + (p - 1))| := norm_tsum_le_tsum_norm hnorm4
      _ ≤ ∑' m : ℕ, 6 * (1 / 3 : ℝ) ^ m := hsumm4.abs.tsum_le_tsum hterm4 hmaj4
      _ = 9 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hSigma4_bounds := abs_le.mp hSigma4
  -- Step D: For every `n < k₀`, `D_n(x, h) = if ε_{n+1}(x) = 1 then -6 else 3`.
  have hSigma1_term : ∀ n < k₀,
      kawamuraDiffTerm x h n = if ternaryDigit x (n + 1) = 1 then (-6 : ℝ) else 3 := by
    intro n hnk0
    let M : ℤ := ∑ j ∈ Finset.range n, (ternaryDigit x (j + 1) : ℤ) * (3 : ℤ) ^ (n - 1 - j)
    let M' : ℤ := ∑ j ∈ Finset.range n, (ternaryDigit (x + h) (j + 1) : ℤ) * (3 : ℤ) ^ (n - 1 - j)
    have hMM' : M' = M := by
      dsimp only [M, M']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hk0_pre j ((Finset.mem_range.mp hj).trans hnk0)]
    have hd_eq : ternaryDigit (x + h) (n + 1) = ternaryDigit x (n + 1) :=
      (hk0_pre n hnk0).symm
    obtain ⟨hx_lo, hx_hi⟩ := three_pow_mul_sub_block_mem hx_mem n
    obtain ⟨hxh_lo, hxh_hi⟩ := three_pow_mul_sub_block_mem hxh_mem n
    dsimp only [M, M'] at hMM' ⊢
    rw [hMM', hd_eq] at hxh_lo hxh_hi
    have hx_shift : (3 : ℝ) ^ n * x = ((3 : ℝ) ^ n * x - (M : ℝ)) + (M : ℝ) := by ring
    have hxh_shift : (3 : ℝ) ^ n * (x + h) = ((3 : ℝ) ^ n * (x + h) - (M : ℝ)) + (M : ℝ) := by ring
    rw [kawamuraDiffTerm_def, hxh_shift, hx_shift, phiSawtooth_add_intCast, phiSawtooth_add_intCast]
    have hd_lt := ternaryDigit_lt_three x (n + 1)
    have hden_ne : (3 : ℝ) ^ n * h ≠ 0 := by positivity
    interval_cases hd : ternaryDigit x (n + 1)
    · simp only [Nat.cast_zero, zero_div, zero_add] at hx_lo hx_hi hxh_lo hxh_hi
      rw [phiSawtooth_eq_left hx_lo hx_hi, phiSawtooth_eq_left hxh_lo hxh_hi]
      simp only [zero_ne_one, ↓reduceIte]
      field_simp [hden_ne]; ring
    · simp only [Nat.cast_one] at hx_lo hx_hi hxh_lo hxh_hi
      rw [phiSawtooth_eq_mid hx_lo (by linarith), phiSawtooth_eq_mid hxh_lo (by linarith)]
      simp only [↓reduceIte]
      field_simp [hden_ne]; ring
    · simp only [Nat.cast_ofNat] at hx_lo hx_hi hxh_lo hxh_hi
      rw [phiSawtooth_eq_right hx_lo (by linarith), phiSawtooth_eq_right hxh_lo (by linarith)]
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      field_simp [hden_ne]; ring
  have hSigma1_sum : ∑ n ∈ Finset.range k₀, kawamuraDiffTerm x h n = ternaryScore 1 k₀ x := by
    rw [ternaryScore_eq_sum_range]
    exact Finset.sum_congr rfl fun n hn ↦ hSigma1_term n (Finset.mem_range.mp hn)
  -- Step E: Case split on `k₀ = p - 1`, `k₀ = p - 2`, or `k₀ ≤ p - 3`.
  rcases eq_or_lt_of_le hk0_le_p1 with hk0_eq1 | hk0_lt1
  · -- Case (iii): `k₀ = p - 1`
    rw [← hsplit_p1, ← hk0_eq1, hSigma1_sum, hk0_eq1]
    exact ⟨by linarith [hSigma4_bounds.1], by linarith [hSigma4_bounds.2]⟩
  · by_cases hk0_eq2 : k₀ = p - 2
    · -- Case (ii): `k₀ = p - 2`
      have hp1_eq : p - 1 = k₀ + 1 := by omega
      have hsum_k0 : ∑ n ∈ Finset.range (p - 1), kawamuraDiffTerm x h n =
          ternaryScore 1 k₀ x + kawamuraDiffTerm x h k₀ := by
        rw [hp1_eq, Finset.sum_range_succ, hSigma1_sum]
      have hscore_p1 : ternaryScore 1 (p - 1) x =
          ternaryScore 1 k₀ x + (if ternaryDigit x (k₀ + 1) = 1 then (-6 : ℝ) else 3) := by
        rw [ternaryScore_eq_sum_range, ternaryScore_eq_sum_range, hp1_eq, Finset.sum_range_succ]
      have hD_k0 := kawamuraDiffTerm_bounds (x := x) hh0 k₀
      have hlast_bounds : -6 ≤ (if ternaryDigit x (k₀ + 1) = 1 then (-6 : ℝ) else 3) ∧
          (if ternaryDigit x (k₀ + 1) = 1 then (-6 : ℝ) else 3) ≤ 3 := by
        split_ifs <;> norm_num
      rw [← hsplit_p1, hsum_k0, hscore_p1]
      exact ⟨by linarith [hD_k0.1, hlast_bounds.2, hSigma4_bounds.1],
        by linarith [hD_k0.2, hlast_bounds.1, hSigma4_bounds.2]⟩
    · -- Case (i): `k₀ ≤ p - 3`
      have hk0_le3 : k₀ + 3 ≤ p := by omega
      -- First prove `ε_{j+1}(x) = 2` and `ε_{j+1}(x + h) = 0` for `k₀ + 1 ≤ j ≤ p - 2`.
      have hmid_digits : ∀ j : ℕ, k₀ + 1 ≤ j → j ≤ p - 2 →
          ternaryDigit x (j + 1) = 2 ∧ ternaryDigit (x + h) (j + 1) = 0 := by
        intro j hj1 hj2
        by_contra hnot
        have hx_le2 : ternaryDigit x (j + 1) ≤ 2 := by
          have := ternaryDigit_lt_three x (j + 1); omega
        have hxh_le2 : ternaryDigit (x + h) (j + 1) ≤ 2 := by
          have := ternaryDigit_lt_three (x + h) (j + 1); omega
        -- If not `(2, 0)`, then `ε_{j+1}(x + h) - ε_{j+1}(x) ≥ -1`, which forces `h ≥ (1/3)^(p-1)`.
        have hdiff_j : (-1 : ℝ) ≤ (ternaryDigit (x + h) (j + 1) : ℝ) -
            (ternaryDigit x (j + 1) : ℝ) := by
          have hZ : (-1 : ℤ) ≤ (ternaryDigit (x + h) (j + 1) : ℤ) -
              (ternaryDigit x (j + 1) : ℤ) := by omega
          exact_mod_cast hZ
        have hdiff_k0 : (1 : ℝ) ≤ (ternaryDigit (x + h) (k₀ + 1) : ℝ) -
            (ternaryDigit x (k₀ + 1) : ℝ) := by
          have hZ : (1 : ℤ) ≤ (ternaryDigit (x + h) (k₀ + 1) : ℤ) -
              (ternaryDigit x (k₀ + 1) : ℤ) := by omega
          exact_mod_cast hZ
        have hsum_pre :
            ∑ i ∈ Finset.range k₀, (ternaryDigit (x + h) (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1) =
            ∑ i ∈ Finset.range k₀, (ternaryDigit x (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hk0_pre i (Finset.mem_range.mp hi)]
        have hx_tail :
            x = (∑ i ∈ Finset.range k₀, (ternaryDigit x (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1)) +
            (ternaryDigit x (k₀ + 1) : ℝ) / (3 : ℝ) ^ (k₀ + 1) +
            ∑' m : ℕ, (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
          have h1 : ∀ i : ℕ, Real.ofDigitsTerm (Real.digits x 3) i =
              (ternaryDigit x (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1) := fun i ↦ by
            rw [ternaryDigit_of_ne_one hx1.ne (by omega)]
            simp [Real.ofDigitsTerm, div_eq_mul_inv]
          have hsplit :=
            ((Real.summable_ofDigitsTerm (digits := Real.digits x 3)).sum_add_tsum_nat_add
              (k₀ + 1)).symm
          have hrhs : (∑ i ∈ Finset.range k₀, (ternaryDigit x (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1)) +
              (ternaryDigit x (k₀ + 1) : ℝ) / (3 : ℝ) ^ (k₀ + 1) +
              ∑' m : ℕ, (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) =
              ∑' i : ℕ, Real.ofDigitsTerm (Real.digits x 3) i := by
            rw [hsplit, Finset.sum_range_succ, h1 k₀]
            congr 1
            · congr 1
              exact Finset.sum_congr rfl fun i _ ↦ (h1 i).symm
            · exact tsum_congr fun m ↦ by
                rw [h1 (m + (k₀ + 1)), show m + (k₀ + 1) + 1 = k₀ + 2 + m by omega]
          have htsum_eq : (∑' i : ℕ, Real.ofDigitsTerm (Real.digits x 3) i) =
              ∑' n : ℕ, (ternaryDigit x (n + 1) : ℝ) / (3 : ℝ) ^ (n + 1) := tsum_congr h1
          exact (tsum_ternaryDigit_eq hx0 hx1.le).symm.trans (htsum_eq.symm.trans hrhs.symm)
        have hxh_tail : x + h =
            (∑ i ∈ Finset.range k₀, (ternaryDigit (x + h) (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1)) +
            (ternaryDigit (x + h) (k₀ + 1) : ℝ) / (3 : ℝ) ^ (k₀ + 1) +
            ∑' m : ℕ, (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
          have h1 : ∀ i : ℕ, Real.ofDigitsTerm (Real.digits (x + h) 3) i =
              (ternaryDigit (x + h) (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1) := fun i ↦ by
            rw [ternaryDigit_of_ne_one hxh1.ne (by omega)]
            simp [Real.ofDigitsTerm, div_eq_mul_inv]
          have hsplit :=
            ((Real.summable_ofDigitsTerm (digits := Real.digits (x + h) 3)).sum_add_tsum_nat_add
              (k₀ + 1)).symm
          have hrhs : (∑ i ∈ Finset.range k₀,
                (ternaryDigit (x + h) (i + 1) : ℝ) / (3 : ℝ) ^ (i + 1)) +
              (ternaryDigit (x + h) (k₀ + 1) : ℝ) / (3 : ℝ) ^ (k₀ + 1) +
              ∑' m : ℕ, (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) =
              ∑' i : ℕ, Real.ofDigitsTerm (Real.digits (x + h) 3) i := by
            rw [hsplit, Finset.sum_range_succ, h1 k₀]
            congr 1
            · congr 1
              exact Finset.sum_congr rfl fun i _ ↦ (h1 i).symm
            · exact tsum_congr fun m ↦ by
                rw [h1 (m + (k₀ + 1)), show m + (k₀ + 1) + 1 = k₀ + 2 + m by omega]
          have htsum_eq : (∑' i : ℕ, Real.ofDigitsTerm (Real.digits (x + h) 3) i) =
              ∑' n : ℕ, (ternaryDigit (x + h) (n + 1) : ℝ) / (3 : ℝ) ^ (n + 1) := tsum_congr h1
          exact (tsum_ternaryDigit_eq (by linarith) hxh1.le).symm.trans
            (htsum_eq.symm.trans hrhs.symm)
        let idx : ℕ := j - (k₀ + 1)
        have hidx_eq : k₀ + 2 + idx = j + 1 := by omega
        have hterm_bound : ∀ m : ℕ,
            (if m = idx then (-1 : ℝ) else -2) / (3 : ℝ) ^ (k₀ + 1 + 1 + m) ≤
              (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) -
                (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
          intro m
          rw [show k₀ + 1 + 1 + m = k₀ + 2 + m by omega, ← sub_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          split_ifs with hm
          · subst hm; rwa [hidx_eq]
          · have h1 : (0 : ℝ) ≤ (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) := Nat.cast_nonneg _
            have h2 : (ternaryDigit x (k₀ + 2 + m) : ℝ) ≤ 2 := by
              have := ternaryDigit_lt_three x (k₀ + 2 + m); exact_mod_cast (show _ ≤ 2 by omega)
            linarith
        have hsumm_lhs : Summable fun m : ℕ ↦
            (if m = idx then (-1 : ℝ) else -2) / (3 : ℝ) ^ (k₀ + 1 + 1 + m) := by
          refine Summable.of_norm_bounded (g := fun m : ℕ ↦ 2 * (1 / 3 : ℝ) ^ m)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2) fun m ↦ ?_
          rw [Real.norm_eq_abs, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k₀ + 1 + 1 + m))]
          have hnum_le : |if m = idx then (-1 : ℝ) else -2| ≤ 2 := by split_ifs <;> norm_num
          have hden_ge : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (k₀ + 1 + 1 + m) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc |if m = idx then (-1 : ℝ) else -2| / (3 : ℝ) ^ (k₀ + 1 + 1 + m)
              ≤ 2 / (3 : ℝ) ^ m :=
                div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
            _ = 2 * (1 / 3 : ℝ) ^ m := by rw [one_div, inv_pow, div_eq_mul_inv]
        have hsumm_rhs : Summable fun m : ℕ ↦
            (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) -
              (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
          have ha := ((Real.summable_ofDigitsTerm
            (digits := Real.digits (x + h) 3)).comp_injective (add_left_injective (k₀ + 1)))
          have hb := ((Real.summable_ofDigitsTerm
            (digits := Real.digits x 3)).comp_injective (add_left_injective (k₀ + 1)))
          have ha' : Summable fun m : ℕ ↦
              (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
            convert ha using 1; ext m
            have hm2 : 1 ≤ k₀ + 2 + m := by omega
            have hidx_m : m + (k₀ + 1) + 1 = k₀ + 2 + m := by omega
            simp only [Function.comp_apply, Real.ofDigitsTerm, hidx_m,
              ternaryDigit_of_ne_one hxh1.ne hm2, div_eq_mul_inv]
            congr 1
            exact congrArg (fun idx ↦ ((Real.digits (x + h) 3 idx : ℕ) : ℝ)) (by omega)
          have hb' : Summable fun m : ℕ ↦
              (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
            convert hb using 1; ext m
            have hm2 : 1 ≤ k₀ + 2 + m := by omega
            have hidx_m : m + (k₀ + 1) + 1 = k₀ + 2 + m := by omega
            simp only [Function.comp_apply, Real.ofDigitsTerm, hidx_m,
              ternaryDigit_of_ne_one hx1.ne hm2, div_eq_mul_inv]
            congr 1
            exact congrArg (fun idx ↦ ((Real.digits x 3 idx : ℕ) : ℝ)) (by omega)
          exact ha'.sub hb'
        have htsum_le := hsumm_lhs.tsum_le_tsum hterm_bound hsumm_rhs
        have hlhs_eq : (∑' m : ℕ, (if m = idx then (-1 : ℝ) else -2) / (3 : ℝ) ^ (k₀ + 1 + 1 + m)) =
            (1 / 3 : ℝ) ^ (j + 1) - (1 / 3 : ℝ) ^ (k₀ + 1) := by
          have hdecomp : ∀ m : ℕ,
              (if m = idx then (-1 : ℝ) else -2) / (3 : ℝ) ^ (k₀ + 1 + 1 + m) =
                -((2 : ℝ) / (3 : ℝ) ^ (k₀ + 1 + 1 + m)) +
                  if m = idx then (1 : ℝ) / (3 : ℝ) ^ (k₀ + 1 + 1 + m) else 0 := fun m ↦ by
            split_ifs <;> ring
          simp_rw [hdecomp]
          have hs1 : Summable fun m : ℕ ↦ -((2 : ℝ) / (3 : ℝ) ^ (k₀ + 1 + 1 + m)) := by
            have := ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
              (by norm_num)).mul_left ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k₀ + 1))).neg
            convert this using 1; ext m
            simp only [pow_add, pow_one, div_eq_mul_inv, mul_inv]
            ring_nf
            simp [one_div, inv_pow]
          have hs2 : Summable fun m : ℕ ↦
              if m = idx then (1 : ℝ) / (3 : ℝ) ^ (k₀ + 1 + 1 + m) else 0 :=
            summable_of_ne_finset_zero (s := {idx}) fun m hm ↦ by
              simp [Finset.notMem_singleton.mp hm]
          rw [hs1.tsum_add hs2, tsum_neg, tsum_inv_three_pow_tail (k₀ + 1),
            tsum_ite_eq idx fun m ↦ (1 : ℝ) / (3 : ℝ) ^ (k₀ + 1 + 1 + m),
            show k₀ + 1 + 1 + idx = j + 1 by omega]
          simp only [one_div, inv_pow]
          ring
        have hge_pow : (1 / 3 : ℝ) ^ (p - 1) ≤ h := by
          have hk0_term : (1 / 3 : ℝ) ^ (k₀ + 1) ≤
              (ternaryDigit (x + h) (k₀ + 1) : ℝ) / (3 : ℝ) ^ (k₀ + 1) -
                (ternaryDigit x (k₀ + 1) : ℝ) / (3 : ℝ) ^ (k₀ + 1) := by
            rw [← sub_div, one_div, inv_pow, div_eq_mul_inv]
            simpa using mul_le_mul_of_nonneg_right hdiff_k0
              (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (k₀ + 1)))
          have hp_pow : (1 / 3 : ℝ) ^ (p - 1) ≤ (1 / 3 : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hsub_eq : h = ((x + h) - x) := by ring
          rw [hsub_eq, hxh_tail, hsum_pre, hx_tail]
          have hdiff_series :
              (∑' m : ℕ, (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m)) -
                (∑' m : ℕ, (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m)) =
              ∑' m : ℕ, ((ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) -
                (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m)) := by
            have ha' : Summable fun m : ℕ ↦
                (ternaryDigit (x + h) (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
              have ha := ((Real.summable_ofDigitsTerm
                (digits := Real.digits (x + h) 3)).comp_injective (add_left_injective (k₀ + 1)))
              convert ha using 1; ext m
              have hm2 : 1 ≤ k₀ + 2 + m := by omega
              have hidx_m : m + (k₀ + 1) + 1 = k₀ + 2 + m := by omega
              simp only [Function.comp_apply, Real.ofDigitsTerm, hidx_m,
                ternaryDigit_of_ne_one hxh1.ne hm2, div_eq_mul_inv]
              congr 1
              exact congrArg (fun idx ↦ ((Real.digits (x + h) 3 idx : ℕ) : ℝ)) (by omega)
            have hb' : Summable fun m : ℕ ↦
                (ternaryDigit x (k₀ + 2 + m) : ℝ) / (3 : ℝ) ^ (k₀ + 2 + m) := by
              have hb := ((Real.summable_ofDigitsTerm
                (digits := Real.digits x 3)).comp_injective (add_left_injective (k₀ + 1)))
              convert hb using 1; ext m
              have hm2 : 1 ≤ k₀ + 2 + m := by omega
              have hidx_m : m + (k₀ + 1) + 1 = k₀ + 2 + m := by omega
              simp only [Function.comp_apply, Real.ofDigitsTerm, hidx_m,
                ternaryDigit_of_ne_one hx1.ne hm2, div_eq_mul_inv]
              congr 1
              exact congrArg (fun idx ↦ ((Real.digits x 3 idx : ℕ) : ℝ)) (by omega)
            exact (ha'.tsum_sub hb').symm
          linarith [hlhs_eq, htsum_le, hdiff_series, hk0_term, hp_pow]
        linarith
      -- Next deduce `D_n(x, h) = 3` for `k₀ + 2 ≤ n ≤ p - 2`.
      have hSigma3_term : ∀ n : ℕ, k₀ + 2 ≤ n → n ≤ p - 2 → kawamuraDiffTerm x h n = 3 := by
        intro n hn1 hn2
        have hdn := hmid_digits n (by omega) hn2
        let M : ℤ := ∑ j ∈ Finset.range n, (ternaryDigit x (j + 1) : ℤ) * (3 : ℤ) ^ (n - 1 - j)
        let M' : ℤ :=
          ∑ j ∈ Finset.range n, (ternaryDigit (x + h) (j + 1) : ℤ) * (3 : ℤ) ^ (n - 1 - j)
        obtain ⟨hx_lo, hx_hi⟩ := three_pow_mul_sub_block_mem hx_mem n
        obtain ⟨hxh_lo, hxh_hi⟩ := three_pow_mul_sub_block_mem hxh_mem n
        rw [hdn.1] at hx_lo hx_hi
        rw [hdn.2] at hxh_lo hxh_hi
        simp only [Nat.cast_ofNat, Nat.cast_zero, zero_div, zero_add] at hx_lo hx_hi hxh_lo hxh_hi
        -- Show `M' = M + 1` since `0 < 3^n h < 1/3`.
        have h3nh_pos : 0 < (3 : ℝ) ^ n * h := by positivity
        have h3nh_lt : (3 : ℝ) ^ n * h < 1 / 3 := by
          have hp_mul : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ (p - 1) ≤ 1 / 3 := by
            have hp_eq : p - 1 = n + (p - 1 - n) := by omega
            rw [hp_eq, pow_add, one_div, inv_pow, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
            have h1_le : 1 ≤ p - 1 - n := by omega
            have hpow3 : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ (p - 1 - n) :=
              pow_le_pow_right₀ (by norm_num) h1_le
            rw [pow_one] at hpow3
            rw [inv_pow]
            exact inv_anti₀ (by norm_num) hpow3
          exact (mul_lt_mul_of_pos_left hp_hi (by positivity)).trans_le hp_mul
        have hM_diff : (M' : ℝ) - (M : ℝ) =
            (3 : ℝ) ^ n * h + ((3 : ℝ) ^ n * x - (M : ℝ)) - ((3 : ℝ) ^ n * (x + h) - (M' : ℝ)) := by
          ring
        have hM_int : M' = M + 1 := by
          have hgt0 : (0 : ℤ) < M' - M := by
            have : (0 : ℝ) < ((M' - M : ℤ) : ℝ) := by push_cast; linarith
            exact Int.cast_pos.mp this
          have hlt2 : M' - M < 2 := by
            have : ((M' - M : ℤ) : ℝ) < (2 : ℝ) := by push_cast; linarith
            exact Int.cast_lt.mp this
          omega
        have hx_shift : (3 : ℝ) ^ n * x = ((3 : ℝ) ^ n * x - (M : ℝ)) + (M : ℝ) := by ring
        have hxh_shift : (3 : ℝ) ^ n * (x + h) = ((3 : ℝ) ^ n * (x + h) - (M' : ℝ)) + (M' : ℝ) := by
          ring
        rw [kawamuraDiffTerm_def, hxh_shift, hx_shift, phiSawtooth_add_intCast,
          phiSawtooth_add_intCast, phiSawtooth_eq_left hxh_lo hxh_hi,
          phiSawtooth_eq_right hx_lo (by linarith)]
        have hM_cast : (M' : ℝ) = (M : ℝ) + 1 := by exact_mod_cast hM_int
        have hnum_eq : 3 * ((3 : ℝ) ^ n * (x + h) - (M' : ℝ)) -
            3 * ((3 : ℝ) ^ n * x - (M : ℝ) - 1) = 3 * ((3 : ℝ) ^ n * h) := by linarith
        rw [hnum_eq, mul_div_cancel_right₀ _ h3nh_pos.ne']
      -- Assemble `∑_{n < p - 1} D_n = Σ₁ + D_{k₀} + D_{k₀ + 1} + ∑_{n ∈ Ico (k₀ + 2) (p - 1)} D_n`.
      have hsum_split : ∑ n ∈ Finset.range (p - 1), kawamuraDiffTerm x h n =
          ternaryScore 1 k₀ x + kawamuraDiffTerm x h k₀ + kawamuraDiffTerm x h (k₀ + 1) +
            ∑ n ∈ Finset.Ico (k₀ + 2) (p - 1), kawamuraDiffTerm x h n := by
        rw [← Finset.sum_range_add_sum_Ico _ (show k₀ + 2 ≤ p - 1 by omega),
          Finset.sum_range_succ, Finset.sum_range_succ, hSigma1_sum]
      have hSigma3_tail : ∑ n ∈ Finset.Ico (k₀ + 2) (p - 1), kawamuraDiffTerm x h n =
          (∑ n ∈ Finset.Ico (k₀ + 2) (p - 1),
            if ternaryDigit x (n + 1) = 1 then (-6 : ℝ) else 3) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_mem := Finset.mem_Ico.mp hn
        have hdn := hmid_digits n (by omega) (by omega)
        rw [hSigma3_term n hn_mem.1 (by omega), hdn.1]
        simp
      have hscore_split : ternaryScore 1 (p - 1) x =
          ternaryScore 1 k₀ x + (if ternaryDigit x (k₀ + 1) = 1 then (-6 : ℝ) else 3) + 3 +
            (∑ n ∈ Finset.Ico (k₀ + 2) (p - 1),
              if ternaryDigit x (n + 1) = 1 then (-6 : ℝ) else 3) := by
        rw [ternaryScore_eq_sum_range, ternaryScore_eq_sum_range,
          ← Finset.sum_range_add_sum_Ico _ (show k₀ + 2 ≤ p - 1 by omega),
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hdn_k01 := hmid_digits (k₀ + 1) le_rfl (by omega)
        rw [hdn_k01.1]
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      have hD_k0 := kawamuraDiffTerm_bounds (x := x) hh0 k₀
      have hD_k01 := kawamuraDiffTerm_bounds (x := x) hh0 (k₀ + 1)
      have hlast_bounds : -6 ≤ (if ternaryDigit x (k₀ + 1) = 1 then (-6 : ℝ) else 3) ∧
          (if ternaryDigit x (k₀ + 1) = 1 then (-6 : ℝ) else 3) ≤ 3 := by
        split_ifs <;> norm_num
      rw [← hsplit_p1, hsum_split, hSigma3_tail, hscore_split]
      exact ⟨by linarith [hD_k0.1, hD_k01.1, hlast_bounds.2, hSigma4_bounds.1],
        by linarith [hD_k0.2, hD_k01.2, hlast_bounds.1, hSigma4_bounds.2]⟩

end FourSumDecomposition

/-! ### 3. Complete Characterization of Infinite Derivatives (Theorem 1.1) -/

section MainTheorem

private lemma not_tendsto_atTop_and_atBot {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ}
    (htop : Tendsto f l atTop) (hbot : Tendsto f l atBot) : False := by
  obtain ⟨x, hx1, hx2⟩ := ((tendsto_atTop.mp htop 1).and (tendsto_atBot.mp hbot 0)).exists
  linarith

/-- At `x = 0` and `x = 1`, `n - 3 I_1(1, n; x) = n → +∞`. -/
theorem tendsto_sub_three_mul_ternaryOneCount_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n 0 : ℝ)) atTop atTop := by
  have heq : (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n 0 : ℝ)) = fun n : ℕ ↦ (n : ℝ) := by
    ext n
    have h0 : ternaryOneCount 1 n 0 = 0 := by
      rw [ternaryOneCount_def, ternaryDigitCount_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro j _
      simp
    simp [h0]
  rw [heq]
  exact tendsto_natCast_atTop_atTop

theorem tendsto_sub_three_mul_ternaryOneCount_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n 1 : ℝ)) atTop atTop := by
  have heq : (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n 1 : ℝ)) = fun n : ℕ ↦ (n : ℝ) := by
    ext n
    have h0 : ternaryOneCount 1 n 1 = 0 := by
      rw [ternaryOneCount_def, ternaryDigitCount_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro j _ ⟨hj1, hdig⟩
      rw [ternaryDigit_one_of_pos hj1] at hdig
      omega
    simp [h0]
  rw [heq]
  exact tendsto_natCast_atTop_atTop

/-- **Theorem 1.1 (``, right-hand derivative `+∞`)**:
for every `x ∈ [0, 1]`, `K'_+(x) = +∞ ↔ n - 3 I_1(1, n; x) → +∞` as `n → ∞`. -/
theorem tendsto_kawamuraFun_right_atTop_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[>] 0) atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · -- At `x = 1`, `1`-periodicity reduces `K'_+(1)` to `K'_+(0)`.
    have h0_iff : Tendsto (fun h : ℝ ↦ (kawamuraFun (0 + h) - kawamuraFun 0) / h) (𝓝[>] 0) atTop ↔
        Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n 0 : ℝ)) atTop atTop := by
      constructor
      · intro _; exact tendsto_sub_three_mul_ternaryOneCount_zero
      · intro hlim
        have hlim3 : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) - 3 * (ternaryOneCount 1 n 0 : ℝ)) - 27)
            atTop atTop :=
          (hlim.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
        rw [tendsto_atTop]
        intro B
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim3 B)
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < (1 / 3 : ℝ) ^ (N + 1))] with h hh
        obtain ⟨p, hp1, hp_lo, hp_hi⟩ := exists_ternary_scale hh.1
          (hh.2.trans (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
        have hp_gt : N < p - 1 := by
          by_contra hle
          have hpow : (1 / 3 : ℝ) ^ (N + 1) ≤ (1 / 3 : ℝ) ^ p :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith [hh.2]
        have hb := (kawamuraFun_right_diff_quot_bounds le_rfl hh.1
          (by linarith [hh.2.trans (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))])
          hp1 hp_lo hp_hi).1
        rw [ternaryScore_one_eq] at hb
        exact (hN (p - 1) hp_gt.le).trans hb
    have hcongr : (fun h : ℝ ↦ (kawamuraFun (1 + h) - kawamuraFun 1) / h) =
        fun h : ℝ ↦ (kawamuraFun (0 + h) - kawamuraFun 0) / h := by
      ext h
      rw [show (1 : ℝ) + h = h + 1 by ring, kawamuraFun_add_one, kawamuraFun_one,
        kawamuraFun_zero, zero_add]
    rw [hcongr]
    exact ⟨fun _ ↦ tendsto_sub_three_mul_ternaryOneCount_one,
      fun _ ↦ h0_iff.mpr tendsto_sub_three_mul_ternaryOneCount_zero⟩
  · constructor
    · intro hlim
      rw [tendsto_atTop] at hlim ⊢
      intro B
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hlim (3 * B + 18))
      have hpow_tend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hpow_tend.eventually (gt_mem_nhds hδ_pos))
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (hpow_tend.eventually (gt_mem_nhds (sub_pos.mpr hx1)))
      refine Filter.eventually_atTop.mpr ⟨max N₁ N₂ + 1, fun n hn ↦ ?_⟩
      let h : ℝ := (1 / 3 : ℝ) ^ (n + 1)
      have hh0 : 0 < h := by positivity
      have hh_lt_δ : h < δ := hN₁ (n + 1) (by omega)
      have hxh1 : x + h < 1 := by linarith [hN₂ (n + 1) (by omega)]
      have hh_ball : h ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact hh_lt_δ
      have hq_ge : 3 * B + 18 ≤ (kawamuraFun (x + h) - kawamuraFun x) / h := hδ ⟨hh_ball, hh0⟩
      have hp_hi : h < (1 / 3 : ℝ) ^ (n + 1 - 1) := by
        dsimp only [h]; rw [Nat.add_sub_cancel]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hb := (kawamuraFun_right_diff_quot_bounds hx.1 hh0 hxh1 (by omega) le_rfl hp_hi).2
      rw [Nat.add_sub_cancel, ternaryScore_one_eq] at hb
      linarith
    · intro hlim
      have hlim3 : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) - 27)
          atTop atTop :=
        (hlim.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
      rw [tendsto_atTop]
      intro B
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim3 B)
      let δ : ℝ := min (1 - x) ((1 / 3 : ℝ) ^ (N + 1))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hx1) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      have hxh1 : x + h < 1 := by linarith [hh.2.trans_le (min_le_left _ _)]
      have hh_lt_pow : h < (1 / 3 : ℝ) ^ (N + 1) := hh.2.trans_le (min_le_right _ _)
      have hh1 : h < 1 := hh_lt_pow.trans (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      obtain ⟨p, hp1, hp_lo, hp_hi⟩ := exists_ternary_scale hh.1 hh1
      have hp_gt : N < p - 1 := by
        by_contra hle
        have hpow : (1 / 3 : ℝ) ^ (N + 1) ≤ (1 / 3 : ℝ) ^ p :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hb := (kawamuraFun_right_diff_quot_bounds hx.1 hh.1 hxh1 hp1 hp_lo hp_hi).1
      rw [ternaryScore_one_eq] at hb
      exact (hN (p - 1) hp_gt.le).trans hb

/-- **Theorem 1.1 (``, right-hand derivative `-∞`)**:
for every `x ∈ [0, 1]`, `K'_+(x) = -∞ ↔ n - 3 I_1(1, n; x) → -∞` as `n → ∞`. -/
theorem tendsto_kawamuraFun_right_atBot_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[>] 0) atBot ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · constructor
    · intro hlim
      exfalso
      have hpos := (tendsto_kawamuraFun_right_atTop_iff ⟨zero_le_one, le_rfl⟩).mpr
        tendsto_sub_three_mul_ternaryOneCount_one
      exact not_tendsto_atTop_and_atBot hpos hlim
    · intro hlim
      exfalso
      exact not_tendsto_atTop_and_atBot tendsto_sub_three_mul_ternaryOneCount_one hlim
  · constructor
    · intro hlim
      rw [tendsto_atBot] at hlim ⊢
      intro B
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hlim (3 * B - 27))
      have hpow_tend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hpow_tend.eventually (gt_mem_nhds hδ_pos))
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (hpow_tend.eventually (gt_mem_nhds (sub_pos.mpr hx1)))
      refine Filter.eventually_atTop.mpr ⟨max N₁ N₂ + 1, fun n hn ↦ ?_⟩
      let h : ℝ := (1 / 3 : ℝ) ^ (n + 1)
      have hh0 : 0 < h := by positivity
      have hh_lt_δ : h < δ := hN₁ (n + 1) (by omega)
      have hxh1 : x + h < 1 := by linarith [hN₂ (n + 1) (by omega)]
      have hh_ball : h ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact hh_lt_δ
      have hq_le : (kawamuraFun (x + h) - kawamuraFun x) / h ≤ 3 * B - 27 := hδ ⟨hh_ball, hh0⟩
      have hp_hi : h < (1 / 3 : ℝ) ^ (n + 1 - 1) := by
        dsimp only [h]; rw [Nat.add_sub_cancel]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hb := (kawamuraFun_right_diff_quot_bounds hx.1 hh0 hxh1 (by omega) le_rfl hp_hi).1
      rw [Nat.add_sub_cancel, ternaryScore_one_eq] at hb
      linarith
    · intro hlim
      have hlim3 : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) + 18)
          atTop atBot :=
        (hlim.const_mul_atBot (by norm_num : (0 : ℝ) < 3)).atBot_add tendsto_const_nhds
      rw [tendsto_atBot]
      intro B
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atBot.mp hlim3 B)
      let δ : ℝ := min (1 - x) ((1 / 3 : ℝ) ^ (N + 1))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hx1) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      have hxh1 : x + h < 1 := by linarith [hh.2.trans_le (min_le_left _ _)]
      have hh_lt_pow : h < (1 / 3 : ℝ) ^ (N + 1) := hh.2.trans_le (min_le_right _ _)
      have hh1 : h < 1 := hh_lt_pow.trans (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      obtain ⟨p, hp1, hp_lo, hp_hi⟩ := exists_ternary_scale hh.1 hh1
      have hp_gt : N < p - 1 := by
        by_contra hle
        have hpow : (1 / 3 : ℝ) ^ (N + 1) ≤ (1 / 3 : ℝ) ^ p :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hb := (kawamuraFun_right_diff_quot_bounds hx.1 hh.1 hxh1 hp1 hp_lo hp_hi).2
      rw [ternaryScore_one_eq] at hb
      exact hb.trans (hN (p - 1) hp_gt.le)

/-- For any ternary rational `x ∈ [0, 1)` (`Real.IsTerminatingDigits (Real.digits x 3)`),
`n - 3 I_1(1, n; x) → +∞` as `n → ∞`. -/
theorem tendsto_sub_three_mul_ternaryOneCount_of_terminating {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hterm : Real.IsTerminatingDigits (Real.digits x 3)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop := by
  obtain ⟨N, hN⟩ := hterm
  have hle_N : ∀ n ≥ N, ternaryOneCount 1 n x ≤ N := by
    intro n hn
    rw [ternaryOneCount_def, ternaryDigitCount_def]
    calc ((Finset.Icc 1 n).filter fun j ↦ 1 ≤ j ∧ ternaryDigit x j = 1).card
        ≤ (Finset.Icc 1 N).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨hj.1.1, ?_⟩
          by_contra hgt
          have hdig0 : ternaryDigit x j = 0 := by
            rw [ternaryDigit_of_ne_one hx.2.ne hj.2.1]
            exact hN (j - 1) (by omega)
          omega
      _ = N := by simp
  rw [tendsto_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_ge (B + 3 * (N : ℝ))
  refine Filter.eventually_atTop.mpr ⟨max N M, fun n hn ↦ ?_⟩
  have h1 : (ternaryOneCount 1 n x : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hle_N n (by omega))
  have h2 : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  linarith

/-- Reflection invariance of `n - 3 I_1(1, n; x) → +∞` under `x ↦ 1 - x` on `[0, 1]`. -/
theorem tendsto_sub_three_mul_ternaryOneCount_one_sub_atTop_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n (1 - x) : ℝ)) atTop atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [tendsto_sub_three_mul_ternaryOneCount_zero, tendsto_sub_three_mul_ternaryOneCount_one]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [tendsto_sub_three_mul_ternaryOneCount_zero, tendsto_sub_three_mul_ternaryOneCount_one]
    · have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
      have h1x_ico : 1 - x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      by_cases hterm : Real.IsTerminatingDigits (Real.digits x 3)
      · -- Both `x` and `1 - x` are terminating ternary rationals, so both tend to `+∞`.
        obtain ⟨m, N, hmN⟩ := (Real.isTerminatingDigits_digits_iff (b := 3) (by norm_num)
          hx_ico).mp hterm
        push_cast at hmN
        have hm_lt : m < 3 ^ N := by
          have : (m : ℝ) < (3 : ℝ) ^ N := by
            have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
            rw [hmN, div_lt_one hpow_pos] at hx1
            exact hx1
          exact_mod_cast this
        have h1x_term : Real.IsTerminatingDigits (Real.digits (1 - x) 3) := by
          refine (Real.isTerminatingDigits_digits_iff (b := 3) (by norm_num) h1x_ico).mpr
            ⟨3 ^ N - m, N, ?_⟩
          have hpow_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
          rw [Nat.cast_sub hm_lt.le, Nat.cast_pow, Nat.cast_ofNat, sub_div,
            div_self hpow_ne, hmN]
        exact ⟨fun _ ↦ tendsto_sub_three_mul_ternaryOneCount_of_terminating hx_ico hterm,
          fun _ ↦ tendsto_sub_three_mul_ternaryOneCount_of_terminating h1x_ico h1x_term⟩
      · -- `x` is non-terminating, so `ε_k(1 - x) = 2 - ε_k(x)` for all `k ≥ 1`.
        let c : ℕ → Fin 3 := fun i ↦
          ⟨2 - (Real.digits x 3 i : ℕ), by have := (Real.digits x 3 i).isLt; omega⟩
        have hc_prop : Real.IsProperDigits c := by
          rw [Real.isProperDigits_iff]
          intro N
          by_contra hall
          push Not at hall
          have hterm' : Real.IsTerminatingDigits (Real.digits x 3) := by
            refine ⟨N, fun n hn ↦ ?_⟩
            have hge := hall n hn
            dsimp only [c] at hge
            have hlt := (Real.digits x 3 n).isLt
            omega
          exact hterm hterm'
        have hc_ofDigits : Real.ofDigits c = 1 - x := by
          have hones := (Real.ofDigits_eq_one_iff (b := 3) (by norm_num)
            (a := fun _ ↦ (2 : Fin 3))).mpr (fun _ ↦ rfl)
          have hx_eq := Real.ofDigits_digits (b := 3) (by norm_num) hx_ico
          have hsum_add : Real.ofDigits c + Real.ofDigits (Real.digits x 3) =
              Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) := by
            simp only [Real.ofDigits]
            rw [← (Real.summable_ofDigitsTerm (digits := c)).tsum_add
              (Real.summable_ofDigitsTerm (digits := Real.digits x 3))]
            refine tsum_congr fun i ↦ ?_
            have hd_lt : (Real.digits x 3 i : ℕ) ≤ 2 := by
              have := (Real.digits x 3 i).isLt; omega
            simp only [Real.ofDigitsTerm, c, Nat.cast_sub hd_lt, Fin.val_two, Nat.cast_ofNat]
            ring
          linarith
        have hdig_1x : ∀ i : ℕ, Real.digits (1 - x) 3 i = c i := by
          intro i
          rw [← hc_ofDigits, Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hc_prop]
        have hcount_eq : ∀ n : ℕ, ternaryOneCount 1 n (1 - x) = ternaryOneCount 1 n x := by
          intro n
          rw [ternaryOneCount_def, ternaryOneCount_def, ternaryDigitCount_def,
            ternaryDigitCount_def]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine and_congr_right fun hj ↦ and_congr_right fun hj1 ↦ ?_
          rw [ternaryDigit_of_ne_one h1x_ico.2.ne hj1, ternaryDigit_of_ne_one hx_ico.2.ne hj1,
            hdig_1x (j - 1)]
          dsimp only [c]
          have hlt := (Real.digits x 3 (j - 1)).isLt
          omega
        simp_rw [hcount_eq]

/-- Reflection invariance of `n - 3 I_1(1, n; x) → -∞` under `x ↦ 1 - x` on `[0, 1]`. -/
theorem tendsto_sub_three_mul_ternaryOneCount_one_sub_atBot_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n (1 - x) : ℝ)) atTop atBot ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot := by
  have hatTop := tendsto_sub_three_mul_ternaryOneCount_one_sub_atTop_iff hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · constructor
    · intro h; exfalso; exact not_tendsto_atTop_and_atBot
        (hatTop.mpr tendsto_sub_three_mul_ternaryOneCount_zero) h
    · intro h; exfalso; exact not_tendsto_atTop_and_atBot
        tendsto_sub_three_mul_ternaryOneCount_zero h
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · constructor
      · intro h; exfalso; exact not_tendsto_atTop_and_atBot
          (hatTop.mpr tendsto_sub_three_mul_ternaryOneCount_one) h
      · intro h; exfalso; exact not_tendsto_atTop_and_atBot
          tendsto_sub_three_mul_ternaryOneCount_one h
    · have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
      have h1x_ico : 1 - x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      by_cases hterm : Real.IsTerminatingDigits (Real.digits x 3)
      · have htop_x := tendsto_sub_three_mul_ternaryOneCount_of_terminating hx_ico hterm
        have htop_1x := hatTop.mpr htop_x
        exact ⟨fun h ↦ absurd (not_tendsto_atTop_and_atBot htop_1x h) False.elim,
          fun h ↦ absurd (not_tendsto_atTop_and_atBot htop_x h) False.elim⟩
      · -- Reuse the non-terminating digit-complement identity from the `atTop` proof.
        let c : ℕ → Fin 3 := fun i ↦
          ⟨2 - (Real.digits x 3 i : ℕ), by have := (Real.digits x 3 i).isLt; omega⟩
        have hc_prop : Real.IsProperDigits c := by
          rw [Real.isProperDigits_iff]
          intro N
          by_contra hall
          push Not at hall
          exact hterm ⟨N, fun n hn ↦ by
            have hge := hall n hn; dsimp only [c] at hge
            have hlt := (Real.digits x 3 n).isLt; omega⟩
        have hc_ofDigits : Real.ofDigits c = 1 - x := by
          have hones := (Real.ofDigits_eq_one_iff (b := 3) (by norm_num)
            (a := fun _ ↦ (2 : Fin 3))).mpr (fun _ ↦ rfl)
          have hx_eq := Real.ofDigits_digits (b := 3) (by norm_num) hx_ico
          have hsum_add : Real.ofDigits c + Real.ofDigits (Real.digits x 3) =
              Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) := by
            simp only [Real.ofDigits]
            rw [← (Real.summable_ofDigitsTerm (digits := c)).tsum_add
              (Real.summable_ofDigitsTerm (digits := Real.digits x 3))]
            refine tsum_congr fun i ↦ ?_
            have hd_lt : (Real.digits x 3 i : ℕ) ≤ 2 := by
              have := (Real.digits x 3 i).isLt; omega
            simp only [Real.ofDigitsTerm, c, Nat.cast_sub hd_lt, Fin.val_two, Nat.cast_ofNat]
            ring
          linarith
        have hdig_1x : ∀ i : ℕ, Real.digits (1 - x) 3 i = c i := fun i ↦ by
          rw [← hc_ofDigits, Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hc_prop]
        have hcount_eq : ∀ n : ℕ, ternaryOneCount 1 n (1 - x) = ternaryOneCount 1 n x := by
          intro n
          rw [ternaryOneCount_def, ternaryOneCount_def, ternaryDigitCount_def,
            ternaryDigitCount_def]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine and_congr_right fun hj ↦ and_congr_right fun hj1 ↦ ?_
          rw [ternaryDigit_of_ne_one h1x_ico.2.ne hj1, ternaryDigit_of_ne_one hx_ico.2.ne hj1,
            hdig_1x (j - 1)]
          dsimp only [c]
          have hlt := (Real.digits x 3 (j - 1)).isLt; omega
        simp_rw [hcount_eq]

private lemma tendsto_neg_nhdsLT_zero :
    Tendsto (fun h : ℝ ↦ -h) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Filter.Tendsto.neg (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_pos.mpr hh

private lemma tendsto_neg_nhdsGT_zero :
    Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Filter.Tendsto.neg (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_neg_of_pos hh

private lemma left_diff_quot_eq_right_one_sub (x h : ℝ) :
    (kawamuraFun (x + h) - kawamuraFun x) / h =
      (kawamuraFun ((1 - x) + (-h)) - kawamuraFun (1 - x)) / (-h) := by
  have h1 : x + h = 1 - ((1 - x) + (-h)) := by ring
  have h2 : x = 1 - (1 - x) := by ring
  conv_lhs => arg 1; arg 1; rw [h1]
  conv_lhs => arg 1; arg 2; rw [h2]
  rw [kawamuraFun_one_sub, kawamuraFun_one_sub]
  ring

/-- **Theorem 1.1 (``, left-hand derivative `+∞`)**:
for every `x ∈ [0, 1]`, `K'_-(x) = +∞ ↔ n - 3 I_1(1, n; x) → +∞` as `n → ∞`. -/
theorem tendsto_kawamuraFun_left_atTop_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop := by
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp :
      Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atTop ↔
        Tendsto (fun k : ℝ ↦ (kawamuraFun ((1 - x) + k) - kawamuraFun (1 - x)) / k)
          (𝓝[>] 0) atTop := by
    constructor
    · intro hlim
      have h' := hlim.comp tendsto_neg_nhdsGT_zero
      convert h' using 1; ext k
      rw [Function.comp_apply, left_diff_quot_eq_right_one_sub]
      ring_nf
    · intro hlim
      have h' := hlim.comp tendsto_neg_nhdsLT_zero
      convert h' using 1; ext h
      rw [Function.comp_apply, left_diff_quot_eq_right_one_sub]
  rw [hcomp, tendsto_kawamuraFun_right_atTop_iff h1x,
    tendsto_sub_three_mul_ternaryOneCount_one_sub_atTop_iff hx]

/-- **Theorem 1.1 (``, left-hand derivative `-∞`)**:
for every `x ∈ [0, 1]`, `K'_-(x) = -∞ ↔ n - 3 I_1(1, n; x) → -∞` as `n → ∞`. -/
theorem tendsto_kawamuraFun_left_atBot_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atBot ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot := by
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp :
      Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atBot ↔
        Tendsto (fun k : ℝ ↦ (kawamuraFun ((1 - x) + k) - kawamuraFun (1 - x)) / k)
          (𝓝[>] 0) atBot := by
    constructor
    · intro hlim
      have h' := hlim.comp tendsto_neg_nhdsGT_zero
      convert h' using 1; ext k
      rw [Function.comp_apply, left_diff_quot_eq_right_one_sub]
      ring_nf
    · intro hlim
      have h' := hlim.comp tendsto_neg_nhdsLT_zero
      convert h' using 1; ext h
      rw [Function.comp_apply, left_diff_quot_eq_right_one_sub]
  rw [hcomp, tendsto_kawamuraFun_right_atBot_iff h1x,
    tendsto_sub_three_mul_ternaryOneCount_one_sub_atBot_iff hx]

/-- **Theorem 1.1 (``, full `+∞` characterization)**:
for every `x ∈ [0, 1]`, `K'_+(x) = +∞`, `K'_-(x) = +∞`, two-sided `K'(x) = +∞`, and
`n - 3 I_1(1, n; x) → +∞` are all equivalent. -/
theorem kawamuraFun_hasPosInfDeriv_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop) ∧
    (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[>] 0) atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop) ∧
    (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop) := by
  have hR := tendsto_kawamuraFun_right_atTop_iff hx
  have hL := tendsto_kawamuraFun_left_atTop_iff hx
  have hsup : (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
    rw [← Iio_union_Ioi, nhdsWithin_union]
  refine ⟨⟨fun h ↦ hR.mp (h.mono_left (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)),
    fun h ↦ ?_⟩, hR, hL⟩
  rw [hsup]
  exact Tendsto.sup (hL.mpr h) (hR.mpr h)

/-- **Theorem 1.1 (``, full `-∞` characterization)**:
for every `x ∈ [0, 1]`, `K'_+(x) = -∞`, `K'_-(x) = -∞`, two-sided `K'(x) = -∞`, and
`n - 3 I_1(1, n; x) → -∞` are all equivalent. -/
theorem kawamuraFun_hasNegInfDeriv_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atBot ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot) ∧
    (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[>] 0) atBot ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot) ∧
    (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atBot ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot) := by
  have hR := tendsto_kawamuraFun_right_atBot_iff hx
  have hL := tendsto_kawamuraFun_left_atBot_iff hx
  have hsup : (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
    rw [← Iio_union_Ioi, nhdsWithin_union]
  refine ⟨⟨fun h ↦ hR.mp (h.mono_left (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)),
    fun h ↦ ?_⟩, hR, hL⟩
  rw [hsup]
  exact Tendsto.sup (hL.mpr h) (hR.mpr h)

end MainTheorem

end Papers.arxiv_2110_11555
