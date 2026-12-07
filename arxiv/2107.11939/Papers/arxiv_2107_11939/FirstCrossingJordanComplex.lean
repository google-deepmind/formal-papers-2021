module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import «Papers».arxiv_2107_11939.FirstCrossingReal
public import «Papers».arxiv_2107_11939.Indexability
public import «Papers».arxiv_2107_11939.RelaxedIndexability
public import «Papers».arxiv_2107_11939.SpectralK3

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Crossing Time Formulas: Jordan-Block and Complex-Eigenvalue Cases (Theorem 4, Cases 2–3)

Completes Theorem 4 (`thm: firstCross`) of Liu (2025) for the remaining two spectral regimes of
3-state primitive row-stochastic transition matrices, provides a compiling 3-state primitive
counterexample for the source Case 2.1 threshold test, and establishes joint intended-domain
non-vacuity tying together Theorems 2–4 and Lemmas 1 and 4 on a concrete primitive 3-state POMDP:

1. **Case 2 (Jordan block, $h(k) = a b^k + c k b^{k-1} + d$, $|b| < 1$):**
   `firstCrossing_case2_1` (repaired peak test at $\lceil z_3 \rceil$), `firstCrossing_case2_2`,
   `firstCrossing_case2_3`, `firstCrossing_case2_4`, `firstCrossing_case2_5_c_zero`, and
   `firstCrossing_case2_5_b_zero`.
2. **Case 3 (complex conjugate eigenvalues, $h(k) = a' A^k \sin(k \theta + b') + c'$):**
   `firstCrossing_case3_1` through `firstCrossing_case3_8`, plus the degenerate amplitude case
   `firstCrossing_case3_zero` ($a' = 0$).
3. **Case 2.1 counterexample (`counterexampleP21`, `counterexampleB21`, `counterexample_case2_1`):**
   primitive 3-state Jordan-block chain with $z_3 = 15/7 \notin \mathbb{Z}$, $\lceil z_3 \rceil =
   3$, both $h(4) < r^*$ and the real-argument value $h_{\mathbb{R}}(z_3 + 1) < r^*$, yet
   $L(\omega, \omega^*) = 3 \ne \top$.
4. **Joint intended-domain non-vacuity (`joint_intended_domain_nonvacuity`):** simultaneous
   verification of classical indexability (Theorem 2), Whittle index bounds and boundary attainment
   (Lemma 1), relaxed indexability and unique threshold indifference (Theorem 3), Lemma 4 Case 1,
   and explicit Theorem 4 first-crossing evaluation on `(counterexampleP12, counterexampleB12)` at
   $\beta = 1/3$.

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 4.3
  (Theorem `thm: firstCross`, Case 2.1–2.5 and Case 3.1–3.8) and Appendix `proof:thmFC`.

## Formalization Notes
- Case 2.1: source peak test $h(z_3 + 1)$ (where $z_3$ need not be an integer, and both
  $h(\lceil z_3 \rceil + 1)$ and the real-argument extension $h_{\mathbb{R}}(z_3 + 1)$ can fall
  below $r^*$) repaired to $h(\lceil z_3 \rceil)$ (`counterexample_case2_1`).
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity Filter
open scoped Matrix NNReal

/-! ### Private Sequence, Parity, Algebraic, and Trigonometric Helpers -/

section Helpers

private lemma sq_lt_one_of_abs_lt_one {b : ℝ} (hb : |b| < 1) : b ^ 2 < 1 := by
  nlinarith [sq_abs b, abs_nonneg b]

private lemma tendsto_jordan {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ} {B ω : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : |b| < 1) :
    Tendsto (fun k : ℕ ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) atTop (nhds d) := by
  have h1 : Tendsto (fun k : ℕ ↦ a * b ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).const_mul a
  have hshift : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * b ^ k) atTop (nhds 0) := by
    have hsum : Tendsto (fun k : ℕ ↦ (k : ℝ) * b ^ k + b ^ k) atTop (nhds 0) := by
      simpa using (tendsto_self_mul_const_pow_of_abs_lt_one hb).add
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb)
    exact hsum.congr fun k ↦ by push_cast; ring
  have hkpow : Tendsto (fun k : ℕ ↦ (k : ℝ) * b ^ (k - 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.add_sub_cancel] using hshift)
  have h2 : Tendsto (fun k : ℕ ↦ c * (k : ℝ) * b ^ (k - 1)) atTop (nhds 0) := by
    simpa [mul_assoc] using hkpow.const_mul c
  simpa only [hh, add_zero, zero_add] using (h1.add h2).add (tendsto_const_nhds (x := d))

private lemma tendsto_complex {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ} {B ω : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 ≤ A) (hA₁ : A < 1) :
    Tendsto (fun k : ℕ ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) atTop (nhds c') := by
  have h0 : Tendsto (fun k : ℕ ↦ a' * A ^ k * Real.sin (k * θ + b')) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hA₀ hA₁).const_mul |a'|)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hA₀ k)]
    calc
      |a'| * A ^ k * |Real.sin ((k : ℝ) * θ + b')|
        ≤ |a'| * A ^ k * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (mul_nonneg (abs_nonneg a') (pow_nonneg hA₀ k))
      _ = |a'| * A ^ k := mul_one _
  simpa only [hh, zero_add] using h0.add (tendsto_const_nhds (x := c'))

private lemma tendsto_parity_subseq {f : ℕ → ℝ} {c : ℝ} (s : ℕ) (ht : Tendsto f atTop (nhds c)) :
    Tendsto (fun j : ℕ ↦ f (2 * j + s)) atTop (nhds c) :=
  ht.comp (tendsto_atTop_mono (fun j : ℕ ↦ by change j ≤ 2 * j + s; omega) tendsto_id)

private lemma step_le_trans {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      exact (ih fun j h1 h2 ↦ hstep j h1 (Nat.lt_succ_of_lt h2)).trans
        (hstep m hm m.lt_succ_self)

private lemma step_ge_trans {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f (j + 1) ≤ f j) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      exact (hstep m hm m.lt_succ_self).trans
        (ih fun j h1 h2 ↦ hstep j h1 (Nat.lt_succ_of_lt h2))

private lemma le_zero_of_antitone {f : ℕ → ℝ} (hdec : ∀ i : ℕ, f (i + 1) ≤ f i) (j : ℕ) :
    f j ≤ f 0 :=
  step_ge_trans (Nat.zero_le j) fun i _ _ ↦ hdec i

private lemma unimodal_le_peak {f : ℕ → ℝ} (p : ℕ)
    (hinc : ∀ j < p, f j ≤ f (j + 1)) (hdec : ∀ j ≥ p, f (j + 1) ≤ f j) (j : ℕ) :
    f j ≤ f p := by
  rcases le_total j p with hjp | hpj
  · exact step_le_trans hjp fun i _ hip ↦ hinc i hip
  · exact step_ge_trans hpj fun i hip _ ↦ hdec i hip

private lemma limit_le_of_antitone_from {f : ℕ → ℝ} {c : ℝ} (p : ℕ)
    (hdec : ∀ j ≥ p, f (j + 1) ≤ f j) (htend : Tendsto f atTop (nhds c)) : c ≤ f p :=
  le_of_tendsto htend
    (eventually_atTop.mpr ⟨p, fun _ hj ↦ step_ge_trans hj fun i hip _ ↦ hdec i hip⟩)

private lemma le_limit_of_monotone_from {f : ℕ → ℝ} {c : ℝ} (p : ℕ)
    (hinc : ∀ j ≥ p, f j ≤ f (j + 1)) (htend : Tendsto f atTop (nhds c)) {j : ℕ} (hj : p ≤ j) :
    f j ≤ c :=
  ge_of_tendsto htend
    (eventually_atTop.mpr ⟨j, fun _ hm ↦ step_le_trans hm fun i hij _ ↦ hinc i (hj.trans hij)⟩)

private lemma vshaped_le_max {f : ℕ → ℝ} {c : ℝ} (p : ℕ)
    (hdec : ∀ j < p, f (j + 1) ≤ f j) (hinc : ∀ j ≥ p, f j ≤ f (j + 1))
    (htend : Tendsto f atTop (nhds c)) (j : ℕ) : f j ≤ max (f 0) c := by
  rcases le_total j p with hjp | hpj
  · exact (step_ge_trans (Nat.zero_le j) fun i _ hij ↦ hdec i (hij.trans_le hjp)).trans
      (le_max_left _ _)
  · exact (le_limit_of_monotone_from p hinc htend hpj).trans (le_max_right _ _)

private lemma unimodal_parity_peak {f : ℕ → ℝ} {L c : ℝ} (s : ℕ) (hL : (s : ℝ) < L)
    (hinc : ∀ i : ℕ, ((2 * i + s : ℕ) : ℝ) ≤ L → f (2 * i + s) ≤ f (2 * (i + 1) + s))
    (hdec : ∀ i : ℕ, L ≤ ((2 * i + s : ℕ) : ℝ) → f (2 * (i + 1) + s) ≤ f (2 * i + s))
    (htend : Tendsto f atTop (nhds c)) :
    let p := ⌊(L - s) / 2⌋.toNat + 1
    (∀ j : ℕ, f (2 * j + s) ≤ f (2 * p + s)) ∧ c ≤ f (2 * p + s) := by
  intro p
  have hfl : 0 ≤ ⌊(L - s) / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hinc' : ∀ i < p, f (2 * i + s) ≤ f (2 * (i + 1) + s) := fun i hi ↦ by
    have hir : (i : ℝ) ≤ (L - s) / 2 := by
      exact_mod_cast Int.le_floor.mp (by dsimp only [p] at hi; omega : (i : ℤ) ≤ _)
    exact hinc i (by push_cast; linarith)
  have hdec' : ∀ i ≥ p, f (2 * (i + 1) + s) ≤ f (2 * i + s) := fun i hi ↦ by
    have h2 : (⌊(L - s) / 2⌋ : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast (by dsimp only [p] at hi; omega : ⌊(L - s) / 2⌋ + 1 ≤ (i : ℤ))
    exact hdec i (by push_cast; linarith [Int.lt_floor_add_one ((L - s) / 2)])
  exact ⟨fun j ↦ unimodal_le_peak (f := fun i ↦ f (2 * i + s)) p hinc' hdec' j,
    limit_le_of_antitone_from (f := fun i ↦ f (2 * i + s)) p hdec' (tendsto_parity_subseq s htend)⟩

private lemma unimodal_even_peak {f : ℕ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hinc : ∀ i : ℕ, ((2 * i : ℕ) : ℝ) ≤ L → f (2 * i) ≤ f (2 * (i + 1)))
    (hdec : ∀ i : ℕ, L ≤ ((2 * i : ℕ) : ℝ) → f (2 * (i + 1)) ≤ f (2 * i))
    (htend : Tendsto f atTop (nhds c)) :
    (∀ j : ℕ, f (2 * j) ≤ f ((floorEven L).toNat + 2)) ∧ c ≤ f ((floorEven L).toNat + 2) := by
  have hfl : 0 ≤ ⌊L / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hidx : 2 * (⌊(L - (0 : ℕ)) / 2⌋.toNat + 1) + 0 = (floorEven L).toNat + 2 := by
    simp only [Nat.cast_zero, sub_zero, add_zero]; unfold floorEven; omega
  have h := unimodal_parity_peak (f := f) 0 (by simpa using hL)
    (fun i hi ↦ by simpa only [add_zero] using hinc i (by simpa only [add_zero] using hi))
    (fun i hi ↦ by simpa only [add_zero] using hdec i (by simpa only [add_zero] using hi)) htend
  simpa only [hidx, add_zero] using h

private lemma unimodal_odd_peak {f : ℕ → ℝ} {L c : ℝ} (hL : 1 < L)
    (hinc : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) ≤ L → f (2 * i + 1) ≤ f (2 * (i + 1) + 1))
    (hdec : ∀ i : ℕ, L ≤ ((2 * i + 1 : ℕ) : ℝ) → f (2 * (i + 1) + 1) ≤ f (2 * i + 1))
    (htend : Tendsto f atTop (nhds c)) :
    (∀ j : ℕ, f (2 * j + 1) ≤ f ((floorOdd L).toNat + 2)) ∧ c ≤ f ((floorOdd L).toNat + 2) := by
  have hfl : 0 ≤ ⌊(L - 1) / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hidx : 2 * (⌊(L - (1 : ℕ)) / 2⌋.toNat + 1) + 1 = (floorOdd L).toNat + 2 := by
    simp only [Nat.cast_one]; unfold floorOdd; omega
  have h := unimodal_parity_peak (f := f) 1 (by simpa using hL) hinc hdec htend
  simpa only [hidx] using h

private lemma vshaped_parity_le_max {f : ℕ → ℝ} {L c : ℝ} (s : ℕ)
    (hdec : ∀ i : ℕ, ((2 * i + s : ℕ) : ℝ) < L → f (2 * (i + 1) + s) ≤ f (2 * i + s))
    (hinc : ∀ i : ℕ, L ≤ ((2 * i + s : ℕ) : ℝ) → f (2 * i + s) ≤ f (2 * (i + 1) + s))
    (htend : Tendsto f atTop (nhds c)) (j : ℕ) :
    f (2 * j + s) ≤ max (f s) c := by
  set p := ⌈(L - s) / 2⌉.toNat
  have hdec' : ∀ i < p, f (2 * (i + 1) + s) ≤ f (2 * i + s) := fun i hi ↦ by
    have hir : (i : ℝ) < (L - s) / 2 := by simpa using Int.lt_ceil.mp (by omega : (i : ℤ) < _)
    exact hdec i (by push_cast; linarith)
  have hinc' : ∀ i ≥ p, f (2 * i + s) ≤ f (2 * (i + 1) + s) := fun i hi ↦ by
    have hir : (L - s) / 2 ≤ (i : ℝ) := by simpa using Int.ceil_le.mp (by omega : _ ≤ (i : ℤ))
    exact hinc i (by push_cast; linarith)
  simpa using vshaped_le_max (f := fun i ↦ f (2 * i + s)) p hdec' hinc'
    (tendsto_parity_subseq s htend) j

private lemma firstCrossing_eq_top_of_parity {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ}
    {B ω ωStar : Fin K → ℝ}
    (he : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)
    (ho : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) :=
  firstCrossing_eq_top_of_forall_le fun k ↦ by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul]; exact he j
    · exact ho j

/-- Exact 1-step difference identity for Case 2, uniformly valid at `k = 0` and `k ≥ 1`. -/
private lemma jordan_step1_mul {a b c d : ℝ} (hc : c ≠ 0) (hb1 : b ≠ 1) (k : ℕ) :
    let f : ℕ → ℝ := fun n ↦ a * b ^ n + c * (n : ℝ) * b ^ (n - 1) + d
    let z₃ := (a * b - a * b ^ 2 - c * b) / (c * (b - 1))
    b * (f (k + 1) - f k) = b ^ k * c * (1 - b) * (z₃ - (k : ℝ)) := by
  intro f z₃
  have hden : c * (b - 1) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hb1)
  have hlin : a * b * (b - 1) + c * b + c * (k : ℝ) * (b - 1) = c * (1 - b) * (z₃ - (k : ℝ)) := by
    dsimp only [z₃]; field_simp [hden]; ring
  rw [mul_assoc (b ^ k), mul_assoc (b ^ k), ← hlin]
  dsimp only [f]
  cases k with
  | zero => simp; ring
  | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show b ^ (m + 1 + 1) = b ^ (m + 1) * b from pow_succ b (m + 1),
        show b ^ (m + 1) = b ^ m * b from pow_succ b m]
      ring

/-- Exact 2-step difference identity for Case 2, uniformly valid at `k = 0` and `k ≥ 1`. -/
private lemma jordan_step2_mul {a b c d : ℝ} (hc : c ≠ 0) (hb : |b| < 1) (k : ℕ) :
    let f : ℕ → ℝ := fun n ↦ a * b ^ n + c * (n : ℝ) * b ^ (n - 1) + d
    let z₄ := (a * b - a * b ^ 3 - 2 * c * b ^ 2) / (c * (b ^ 2 - 1))
    b * (f (k + 2) - f k) = b ^ k * c * (b ^ 2 - 1) * ((k : ℝ) - z₄) := by
  intro f z₄
  have hb2 : b ^ 2 - 1 ≠ 0 := (sub_neg.mpr (sq_lt_one_of_abs_lt_one hb)).ne
  have hden : c * (b ^ 2 - 1) ≠ 0 := mul_ne_zero hc hb2
  have hlin : a * b * (b ^ 2 - 1) + 2 * c * b ^ 2 + c * (k : ℝ) * (b ^ 2 - 1) =
      c * (b ^ 2 - 1) * ((k : ℝ) - z₄) := by
    dsimp only [z₄]; field_simp [hden]; ring
  rw [mul_assoc (b ^ k), mul_assoc (b ^ k), ← hlin]
  dsimp only [f]
  cases k with
  | zero => simp; ring
  | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have hp1 : b ^ (m + 1 + 2) = b ^ m * b ^ 3 := by
        rw [show m + 1 + 2 = m + 3 by omega, pow_add]
      have hp2 : b ^ (m + 1 + 2 - 1) = b ^ m * b ^ 2 := by
        rw [show m + 1 + 2 - 1 = m + 2 by omega, pow_add]
      have hp3 : b ^ (m + 1) = b ^ m * b := pow_succ b m
      rw [hp1, hp2, hp3]; ring

private lemma jordan_case2_even_odd_steps {a b c d : ℝ} (hb : |b| < 1) (hb_neg : b < 0)
    (hc : c ≠ 0) :
    let f : ℕ → ℝ := fun n ↦ a * b ^ n + c * (n : ℝ) * b ^ (n - 1) + d
    let z₄ := (a * b - a * b ^ 3 - 2 * c * b ^ 2) / (c * (b ^ 2 - 1))
    (∀ j : ℕ, 0 ≤ c * (1 - b ^ 2) * (((2 * j : ℕ) : ℝ) - z₄) → f (2 * j) ≤ f (2 * (j + 1))) ∧
    (∀ j : ℕ, c * (1 - b ^ 2) * (((2 * j : ℕ) : ℝ) - z₄) ≤ 0 → f (2 * (j + 1)) ≤ f (2 * j)) ∧
    (∀ j : ℕ, 0 ≤ c * (b ^ 2 - 1) * (((2 * j + 1 : ℕ) : ℝ) - z₄) →
      f (2 * j + 1) ≤ f (2 * (j + 1) + 1)) ∧
    (∀ j : ℕ, c * (b ^ 2 - 1) * (((2 * j + 1 : ℕ) : ℝ) - z₄) ≤ 0 →
      f (2 * (j + 1) + 1) ≤ f (2 * j + 1)) := by
  intro f z₄
  have hsq : ∀ j : ℕ, 0 < b ^ (2 * j) := fun j ↦ by
    rw [pow_mul]; exact pow_pos (sq_pos_of_neg hb_neg) j
  have hodd : ∀ j : ℕ, b ^ (2 * j + 1) < 0 := fun j ↦ by
    rw [pow_succ]; exact mul_neg_of_pos_of_neg (hsq j) hb_neg
  refine ⟨fun j h ↦ ?_, fun j h ↦ ?_, fun j h ↦ ?_, fun j h ↦ ?_⟩
  · have hm := jordan_step2_mul (a := a) (d := d) hc hb (2 * j)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    have hprod : b * (f (2 * j + 2) - f (2 * j)) ≤ 0 := by
      rw [hm]; nlinarith [hsq j]
    nlinarith
  · have hm := jordan_step2_mul (a := a) (d := d) hc hb (2 * j)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    have hprod : 0 ≤ b * (f (2 * j + 2) - f (2 * j)) := by
      rw [hm]; nlinarith [hsq j]
    nlinarith
  · have hm := jordan_step2_mul (a := a) (d := d) hc hb (2 * j + 1)
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring]
    have hprod : b * (f (2 * j + 1 + 2) - f (2 * j + 1)) ≤ 0 := by
      rw [hm]; nlinarith [hodd j]
    nlinarith
  · have hm := jordan_step2_mul (a := a) (d := d) hc hb (2 * j + 1)
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring]
    have hprod : 0 ≤ b * (f (2 * j + 1 + 2) - f (2 * j + 1)) := by
      rw [hm]; nlinarith [hodd j]
    nlinarith

private lemma sin_nonpos_of_pi_le_of_le_two_pi {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h
  linarith

end Helpers

/-! ### Part 1: Theorem 4, Case 2 (Jordan Block $h(k) = a b^k + c k b^{k-1} + d$) -/

section Case2

variable {K : ℕ}

/-- Theorem 4, Case 2.1 (repaired): $0 < b < 1$ and $c > 0$.
Repairs the source peak test $h(z_3 + 1)$ to $h(\lceil z_3 \rceil)$ (see `counterexample_case2_1`).
-/
theorem firstCrossing_case2_1 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : |b| < 1) (hb_pos : 0 < b) (hc_pos : 0 < c) :
    let z₃ := (a * b - a * b ^ 2 - c * b) / (c * (b - 1))
    let kMax := ⌈z₃⌉.toNat
    (0 < z₃ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kMax) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 ≤ n ∧ n ≤ kMax) ∧
    (((0 < z₃ ∧ (ω ᵥ* P ^ kMax) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) ∨
      (z₃ ≤ 0 ∧ (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₃ kMax
  have h1mb : 0 < 1 - b := sub_pos.mpr (abs_lt.mp hb).2
  have hstep : ∀ k : ℕ, b * ((ω ᵥ* P ^ (k + 1)) ⬝ᵥ B - (ω ᵥ* P ^ k) ⬝ᵥ B) =
      b ^ k * c * (1 - b) * (z₃ - (k : ℝ)) := fun k ↦ by
    rw [hh (k + 1), hh k]; exact jordan_step1_mul hc_pos.ne' (by linarith) k
  refine ⟨fun _ h0 hmax ↦ firstCrossing_eq_of_bounds (N := 1) (M := kMax)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kMax, le_rfl, hmax⟩, ?_⟩
  rintro (⟨hz, hmax⟩ | ⟨hz, h0⟩)
  · have hceil : 0 ≤ ⌈z₃⌉ := Int.ceil_nonneg hz.le
    refine firstCrossing_eq_top_of_forall_le fun k ↦
      (unimodal_le_peak (f := fun j ↦ (ω ᵥ* P ^ j) ⬝ᵥ B) kMax ?_ ?_ k).trans hmax
    · intro j hj
      have hjr : (j : ℝ) < z₃ := Int.lt_ceil.mp (by dsimp only [kMax] at hj; omega)
      have hpos : 0 < b ^ j * c * (1 - b) * (z₃ - (j : ℝ)) :=
        mul_pos (mul_pos (mul_pos (pow_pos hb_pos j) hc_pos) h1mb) (sub_pos.mpr hjr)
      nlinarith [hstep j]
    · intro j hj
      have hjr : z₃ ≤ (j : ℝ) := Int.ceil_le.mp (by dsimp only [kMax] at hj; omega)
      have hle : b ^ j * c * (1 - b) * (z₃ - (j : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (pow_pos hb_pos j).le hc_pos.le) h1mb.le) (sub_nonpos.mpr hjr)
      nlinarith [hstep j]
  · refine firstCrossing_eq_top_of_forall_le fun k ↦
      (le_zero_of_antitone (f := fun j ↦ (ω ᵥ* P ^ j) ⬝ᵥ B) (fun j ↦ ?_) k).trans h0
    have hjr : z₃ ≤ (j : ℝ) := hz.trans (Nat.cast_nonneg j)
    have hle : b ^ j * c * (1 - b) * (z₃ - (j : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (pow_pos hb_pos j).le hc_pos.le) h1mb.le) (sub_nonpos.mpr hjr)
    nlinarith [hstep j]

/-- Theorem 4, Case 2.2: $0 < b < 1$ and $c < 0$. -/
theorem firstCrossing_case2_2 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : |b| < 1) (hb_pos : 0 < b) (hc_neg : c < 0) :
    let z₃ := (a * b - a * b ^ 2 - c * b) / (c * (b - 1))
    let kLo := max (⌈z₃⌉ + 1) 0
    ((ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < d →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ kLo ≤ (n : ℤ)) ∧
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) d ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₃ kLo
  have h1mb : 0 < 1 - b := sub_pos.mpr (abs_lt.mp hb).2
  have hstep : ∀ k : ℕ, b * ((ω ᵥ* P ^ (k + 1)) ⬝ᵥ B - (ω ᵥ* P ^ k) ⬝ᵥ B) =
      b ^ k * (-c) * (1 - b) * ((k : ℝ) - z₃) := fun k ↦ by
    rw [hh (k + 1), hh k]
    have hm := jordan_step1_mul (a := a) (b := b) (c := c) (d := d) hc_neg.ne (by linarith) k
    linarith [show b ^ k * c * (1 - b) * (z₃ - (k : ℝ)) =
      b ^ k * (-c) * (1 - b) * ((k : ℝ) - z₃) by ring]
  have hdec : ∀ j < ⌈z₃⌉.toNat, (ω ᵥ* P ^ (j + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ j) ⬝ᵥ B := fun j hj ↦ by
    have hjr : (j : ℝ) < z₃ := Int.lt_ceil.mp (by omega : (j : ℤ) < ⌈z₃⌉)
    have hneg : b ^ j * (-c) * (1 - b) * ((j : ℝ) - z₃) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos (pow_pos hb_pos j) (by linarith)) h1mb)
        (sub_neg.mpr hjr)
    nlinarith [hstep j]
  have hinc : ∀ j ≥ ⌈z₃⌉.toNat, (ω ᵥ* P ^ j) ⬝ᵥ B ≤ (ω ᵥ* P ^ (j + 1)) ⬝ᵥ B := fun j hj ↦ by
    have hjr : z₃ ≤ (j : ℝ) := Int.ceil_le.mp (by omega : ⌈z₃⌉ ≤ (j : ℤ))
    have hnn : 0 ≤ b ^ j * (-c) * (1 - b) * ((j : ℝ) - z₃) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_pos hb_pos j).le (by linarith)) h1mb.le)
        (sub_nonneg.mpr hjr)
    nlinarith [hstep j]
  have htend := tendsto_jordan hh hb
  refine ⟨fun h0 hrd ↦ ?_, fun h0d ↦ firstCrossing_eq_top_of_forall_le fun k ↦
    (vshaped_le_max (f := fun j ↦ (ω ᵥ* P ^ j) ⬝ᵥ B) ⌈z₃⌉.toNat hdec hinc htend k).trans h0d⟩
  have hle_prefix : ∀ k < kLo.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := fun k hk ↦ by
    cases k with
    | zero => exact h0
    | succ m =>
        have hmle : m + 1 ≤ ⌈z₃⌉.toNat := by dsimp only [kLo] at hk; omega
        exact (step_ge_trans (f := fun j ↦ (ω ᵥ* P ^ j) ⬝ᵥ B) (Nat.zero_le (m + 1))
          fun j _ hjm ↦ hdec j (hjm.trans_le hmle)).trans h0
  rcases firstCrossing_eq_of_bdd_below hle_prefix (exists_lt_of_tendsto htend hrd) with ⟨n, hn, hge⟩
  have hnn : 0 ≤ kLo := le_max_right _ _
  exact ⟨n, hn, by omega⟩

/-- Theorem 4, Case 2.3: $-1 < b < 0$ and $c < 0$. -/
theorem firstCrossing_case2_3 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : |b| < 1) (hb_neg : b < 0) (hc_neg : c < 0) :
    let z₄ := (a * b - a * b ^ 3 - 2 * c * b ^ 2) / (c * (b ^ 2 - 1))
    let kHi := (floorEven z₄).toNat + 2
    (0 < z₄ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 ≤ n ∧ n ≤ kHi) ∧
    (((0 < z₄ ∧
        max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ kHi) ⬝ᵥ B) ≤
          ωStar ⬝ᵥ B) ∨
      (z₄ ≤ 0 ∧ (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₄ kHi
  have h1mb2 : 0 < 1 - b ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hb)
  have hsteps := jordan_case2_even_odd_steps (a := a) (d := d) hb hb_neg hc_neg.ne
  have hev_inc : ∀ i : ℕ, ((2 * i : ℕ) : ℝ) ≤ z₄ →
      (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * (i + 1))) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i), hh (2 * (i + 1))]
    exact hsteps.1 i (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hc_neg.le h1mb2.le) (sub_nonpos.mpr hi))
  have hev_dec : ∀ i : ℕ, z₄ ≤ ((2 * i : ℕ) : ℝ) →
      (ω ᵥ* P ^ (2 * (i + 1))) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i), hh (2 * (i + 1))]
    exact hsteps.2.1 i (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hc_neg.le h1mb2.le) (sub_nonneg.mpr hi))
  have hodd_inc : ∀ i : ℕ, z₄ ≤ ((2 * i + 1 : ℕ) : ℝ) →
      (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * (i + 1) + 1)) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
    exact hsteps.2.2.1 i (mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos hc_neg.le (by linarith)) (sub_nonneg.mpr hi))
  have hodd_dec : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) < z₄ →
      (ω ᵥ* P ^ (2 * (i + 1) + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
    exact hsteps.2.2.2 i (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos hc_neg.le (by linarith)) (sub_nonpos.mpr hi.le))
  have htend := tendsto_jordan hh hb
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h01hi⟩ | ⟨hz, h0⟩)
  · rcases max_le_iff.mp h01hi with ⟨h01, hhi⟩
    have h1 : (ω ᵥ* P ^ 1) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := (le_max_right _ _).trans h01
    have hpeak := unimodal_even_peak (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) hz hev_inc hev_dec htend
    have hodd_le := vshaped_parity_le_max (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (L := z₄) 1
      hodd_dec hodd_inc htend
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hpeak.1 j).trans hhi)
      (fun j ↦ (hodd_le j).trans (max_le h1 (hpeak.2.trans hhi)))
  · have hdec0 : ∀ i : ℕ, (ω ᵥ* P ^ (2 * (i + 1))) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B :=
      fun i ↦ hev_dec i (hz.trans (Nat.cast_nonneg _))
    have hd_le : d ≤ (ω ᵥ* P ^ 0) ⬝ᵥ B := limit_le_of_antitone_from
      (f := fun i ↦ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B) 0 (fun i _ ↦ hdec0 i)
      (by simpa using tendsto_parity_subseq 0 htend)
    exact firstCrossing_eq_top_of_parity
      (fun j ↦ (le_zero_of_antitone (f := fun i ↦ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B) hdec0 j).trans h0)
      (fun j ↦ (le_limit_of_monotone_from (f := fun i ↦ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B) 0
        (fun i _ ↦ hodd_inc i (hz.trans (Nat.cast_nonneg _)))
        (tendsto_parity_subseq 1 htend) (Nat.zero_le j)).trans (hd_le.trans h0))

/-- Theorem 4, Case 2.4: $-1 < b < 0$ and $c > 0$. -/
theorem firstCrossing_case2_4 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : |b| < 1) (hb_neg : b < 0) (hc_pos : 0 < c) :
    let z₄ := (a * b - a * b ^ 3 - 2 * c * b ^ 2) / (c * (b ^ 2 - 1))
    let kHi := (floorOdd z₄).toNat + 2
    (1 < z₄ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 ≤ n ∧ n ≤ kHi) ∧
    (((z₄ ≤ 1 ∧ max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B) ∨
      (1 < z₄ ∧
        max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ kHi) ⬝ᵥ B) ≤
          ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₄ kHi
  have h1mb2 : 0 < 1 - b ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hb)
  have hsteps := jordan_case2_even_odd_steps (a := a) (d := d) hb hb_neg hc_pos.ne'
  have hev_dec : ∀ i : ℕ, ((2 * i : ℕ) : ℝ) < z₄ →
      (ω ᵥ* P ^ (2 * (i + 1))) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i), hh (2 * (i + 1))]
    exact hsteps.2.1 i (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hc_pos.le h1mb2.le) (sub_nonpos.mpr hi.le))
  have hev_inc : ∀ i : ℕ, z₄ ≤ ((2 * i : ℕ) : ℝ) →
      (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * (i + 1))) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i), hh (2 * (i + 1))]
    exact hsteps.1 i (mul_nonneg (mul_nonneg hc_pos.le h1mb2.le) (sub_nonneg.mpr hi))
  have hodd_inc : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) ≤ z₄ →
      (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * (i + 1) + 1)) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
    exact hsteps.2.2.1 i (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith)) (sub_nonpos.mpr hi))
  have hodd_dec : ∀ i : ℕ, z₄ ≤ ((2 * i + 1 : ℕ) : ℝ) →
      (ω ᵥ* P ^ (2 * (i + 1) + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B := fun i hi ↦ by
    rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
    exact hsteps.2.2.2 i (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith)) (sub_nonneg.mpr hi))
  have htend := tendsto_jordan hh hb
  have hev_le : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B ≤ max ((ω ᵥ* P ^ 0) ⬝ᵥ B) d := fun j ↦ by
    simpa using vshaped_parity_le_max (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (L := z₄) 0
      (fun i hi ↦ by simpa only [add_zero] using hev_dec i (by simpa only [add_zero] using hi))
      (fun i hi ↦ by simpa only [add_zero] using hev_inc i (by simpa only [add_zero] using hi))
      htend j
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h01⟩ | ⟨hz, h01hi⟩)
  · rcases max_le_iff.mp h01 with ⟨h0, h1⟩
    have hdec1 : ∀ i : ℕ, (ω ᵥ* P ^ (2 * (i + 1) + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B :=
      fun i ↦ hodd_dec i (hz.trans (by exact_mod_cast (by omega : 1 ≤ 2 * i + 1)))
    have hd_le : d ≤ (ω ᵥ* P ^ 1) ⬝ᵥ B := limit_le_of_antitone_from
      (f := fun i ↦ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B) 0 (fun i _ ↦ hdec1 i)
      (tendsto_parity_subseq 1 htend)
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hev_le j).trans (max_le h0 (hd_le.trans h1)))
      (fun j ↦ (le_zero_of_antitone (f := fun i ↦ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B) hdec1 j).trans h1)
  · rcases max_le_iff.mp h01hi with ⟨h01, hhi⟩
    have h0 : (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := (le_max_left _ _).trans h01
    have hpeak := unimodal_odd_peak (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) hz hodd_inc hodd_dec htend
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hev_le j).trans (max_le h0 (hpeak.2.trans hhi)))
      (fun j ↦ (hpeak.1 j).trans hhi)

/-- Theorem 4, Case 2.5 ($c = 0$): $h(k) = a b^k + d$ reduces directly to Case 1
($a_1 = a, b_1 = b, a_2 = 0, b_2 = 0, c' = d$) and Cases 1.1–1.2. -/
theorem firstCrossing_case2_5_c_zero {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : |b| < 1) (hc : c = 0) :
    (∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + 0 * (0 : ℝ) ^ k + d) ∧
    (0 < b → a < 0 →
      ((ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < d →
        firstCrossing P B ω ωStar =
          ((⌊Real.logb b ((d - ωStar ⬝ᵥ B) / -a)⌋.toNat + 1 : ℕ) : ℕ∞)) ∧
      (d ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞))) ∧
    ((b ≤ 0 ∨ 0 ≤ a) →
      max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  subst hc
  have h1 : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + 0 * b ^ k + d := fun k ↦ by
    rw [hh k]; ring
  refine ⟨fun k ↦ by rw [hh k]; ring,
    fun hb_pos ha ↦ by
      simpa only [add_zero] using
        firstCrossing_case1_1 (ωStar := ωStar) h1 hb rfl hb_pos (by linarith : a + 0 < 0),
    fun hcase h01 ↦ ?_⟩
  rcases hcase with hble | ha
  · rcases hble.eq_or_lt with rfl | hb_neg
    · rcases max_le_iff.mp h01 with ⟨h0, h1'⟩
      refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
      cases k with
      | zero => exact h0
      | succ m =>
          have hkeq : (ω ᵥ* P ^ (m + 1)) ⬝ᵥ B = (ω ᵥ* P ^ 1) ⬝ᵥ B := by
            rw [hh (m + 1), hh 1]; simp
          rwa [hkeq]
    · exact firstCrossing_case1_2 h1 hb rfl (Or.inl hb_neg) h01
  · exact firstCrossing_case1_2 h1 hb rfl (Or.inr (by linarith : 0 ≤ a + 0)) h01

/-- Theorem 4, Case 2.5 ($b = 0$): $h(0) = a + d$, $h(1) = c + d$, and $h(k) = d$ for all
$k \ge 2$, so $\max\{h(0), h(1), h(2)\} \le r^*$ implies $L(\omega, \omega^*) = \infty$. -/
theorem firstCrossing_case2_5_b_zero {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c d : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d)
    (hb : b = 0) :
    (ω ᵥ* P ^ 0) ⬝ᵥ B = a + d ∧
    (ω ᵥ* P ^ 1) ⬝ᵥ B = c + d ∧
    (∀ k ≥ 2, (ω ᵥ* P ^ k) ⬝ᵥ B = d) ∧
    (max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ 2) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  subst hb
  have hge2 : ∀ k ≥ 2, (ω ᵥ* P ^ k) ⬝ᵥ B = d := fun k hk ↦ by
    rw [hh k, zero_pow (by omega), zero_pow (by omega)]; ring
  refine ⟨by rw [hh 0]; simp, by rw [hh 1]; simp, hge2, fun h012 ↦ ?_⟩
  rcases max_le_iff.mp h012 with ⟨h01, h2⟩
  rcases max_le_iff.mp h01 with ⟨h0, h1⟩
  refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | m + 2 => rw [hge2 (m + 2) (by omega), ← hge2 2 le_rfl]; exact h2

end Case2

/-! ### Part 2: Theorem 4, Case 3 (Complex Conjugate Eigenvalues
$h(k) = a' A^k \sin(k \theta + b') + c'$) -/

section Case3

variable {K : ℕ}

/-- Theorem 4, Case 3.1: $d' = (r^* - c') / a' > 0$. -/
theorem firstCrossing_case3_1 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (hA₁ : A < 1) (ha' : 0 < a')
    (hd' : 0 < (ωStar ⬝ᵥ B - c') / a') :
    let d' := (ωStar ⬝ᵥ B - c') / a'
    (0 < Real.logb A d' → (∃ k < ⌈Real.logb A d'⌉.toNat, ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B) →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ n < ⌈Real.logb A d'⌉.toNat) ∧
    ((Real.logb A d' ≤ 0 ∨
        ∀ k < ⌈Real.logb A d'⌉.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro d'
  have hle_of_log : ∀ k : ℕ, Real.logb A d' ≤ (k : ℝ) → (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B :=
    fun k hk ↦ by
      have hpow : A ^ k ≤ d' := (pow_le_iff_logb_le_of_lt_one hA₀ hA₁ hd' k).mpr hk
      have hsin : a' * A ^ k * Real.sin (k * θ + b') ≤ a' * A ^ k := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.sin_le_one _) (mul_pos ha' (pow_pos hA₀ k)).le
      have hmul : a' * A ^ k ≤ ωStar ⬝ᵥ B - c' := by
        have := (le_div_iff₀ ha').mp hpow; linarith
      rw [hh k]; linarith
  refine ⟨fun _ ⟨k, hklt, hkgt⟩ ↦ ?_, ?_⟩
  · have hpos : 0 < ⌈Real.logb A d'⌉.toNat := Nat.pos_of_ne_zero (by omega)
    rcases firstCrossing_eq_of_bdd_above (M := ⌈Real.logb A d'⌉.toNat - 1)
        ⟨k, by omega, hkgt⟩ with ⟨n, hn, hnle⟩
    exact ⟨n, hn, by omega⟩
  · rintro (hlog | hall)
    · exact firstCrossing_eq_top_of_forall_le fun k ↦
        hle_of_log k (hlog.trans (Nat.cast_nonneg k))
    · refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
      by_cases hlt : k < ⌈Real.logb A d'⌉.toNat
      · exact hall k hlt
      · exact hle_of_log k (Int.ceil_le.mp (by omega : ⌈Real.logb A d'⌉ ≤ (k : ℤ)))

/-- Theorem 4, Case 3.2: $d' = (r^* - c') / a' < 0$ implies finite first-crossing time. -/
theorem firstCrossing_case3_2 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (hA₁ : A < 1) (ha' : 0 < a')
    (hd' : (ωStar ⬝ᵥ B - c') / a' < 0) :
    ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) := by
  have hrc : ωStar ⬝ᵥ B < c' := by
    have := (div_neg_iff.mp hd').resolve_left (fun h ↦ by linarith [h.2])
    linarith [this.1]
  rcases firstCrossing_eq_of_bdd_below (N := 0) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
      (exists_lt_of_tendsto (tendsto_complex hh hA₀.le hA₁) hrc) with ⟨n, hn, _⟩
  exact ⟨n, hn⟩

/-- Theorem 4, Case 3.3: $d' = 0$ and $b' \in (0, \pi)$ implies $L(\omega, \omega^*) = 0$. -/
theorem firstCrossing_case3_3 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0)
    (hb'₀ : 0 < b') (hb'₁ : b' < Real.pi) :
    firstCrossing P B ω ωStar = (0 : ℕ∞) := by
  have hrc : ωStar ⬝ᵥ B = c' := sub_eq_zero.mp ((div_eq_zero_iff.mp hd').resolve_right ha'.ne')
  refine firstCrossing_eq_zero ?_
  rw [hh 0, hrc, pow_zero, Nat.cast_zero, zero_mul, zero_add, mul_one]
  linarith [mul_pos ha' (Real.sin_pos_of_pos_of_lt_pi hb'₀ hb'₁)]

/-- Theorem 4, Case 3.4: $d' = 0$, $\theta = \pi$, and $b' \in \{0, \pi\}$ implies
$L(\omega, \omega^*) = \infty$. -/
theorem firstCrossing_case3_4 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0)
    (hθ : θ = Real.pi) (hb' : b' = 0 ∨ b' = Real.pi) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  have hrc : ωStar ⬝ᵥ B = c' := sub_eq_zero.mp ((div_eq_zero_iff.mp hd').resolve_right ha'.ne')
  refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
  rw [hh k, hrc, hθ]
  rcases hb' with rfl | rfl
  · simp [Real.sin_nat_mul_pi]
  · rw [show (k : ℝ) * Real.pi + Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp

/-- Helper reducing $r^* < h(k)$ to $0 < \sin(k \theta + b')$ when $d' = 0$, $A > 0$, $a' > 0$. -/
private lemma case3_gt_iff_sin_pos {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0) (k : ℕ) :
    ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B ↔ 0 < Real.sin ((k : ℝ) * θ + b') := by
  have hrc : ωStar ⬝ᵥ B = c' := sub_eq_zero.mp ((div_eq_zero_iff.mp hd').resolve_right ha'.ne')
  rw [hh k, hrc, lt_add_iff_pos_left, mul_pos_iff_of_pos_left (mul_pos ha' (pow_pos hA₀ k))]

/-- Theorem 4, Case 3.5: $d' = 0$, $\theta \in (0, 2\pi) \setminus \{\pi\}$, and $b' = 0$ implies
$L(\omega, \omega^*) = \lfloor \pi / (2\pi - \theta) \rfloor + 1$. -/
theorem firstCrossing_case3_5 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 2 * Real.pi) (hθne : θ ≠ Real.pi) (hb' : b' = 0) :
    firstCrossing P B ω ωStar = ((⌊Real.pi / (2 * Real.pi - θ)⌋.toNat + 1 : ℕ) : ℕ∞) := by
  subst hb'
  have hgt : ∀ k : ℕ, ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B ↔ 0 < Real.sin ((k : ℝ) * θ) := fun k ↦ by
    simpa only [add_zero] using case3_gt_iff_sin_pos hh hA₀ ha' hd' k
  set α : ℝ := 2 * Real.pi - θ
  have hα_pos : 0 < α := sub_pos.mpr hθ₁
  have hfl_nn : 0 ≤ ⌊Real.pi / α⌋ := Int.floor_nonneg.mpr (div_pos Real.pi_pos hα_pos).le
  have hsin_neg : ∀ k : ℕ, Real.sin ((k : ℝ) * θ) = -Real.sin ((k : ℝ) * α) := fun k ↦ by
    have harg : (k : ℝ) * θ = -((k : ℝ) * α) + (k : ℕ) * (2 * Real.pi) := by
      dsimp only [α]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  rw [firstCrossing_eq_coe_iff]
  rcases lt_or_gt_of_ne hθne with hlt | hgt_pi
  · have hfl0 : ⌊Real.pi / α⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨(div_pos Real.pi_pos hα_pos).le, (div_lt_one hα_pos).mpr (by dsimp only [α]; linarith)⟩
    simp only [hfl0, Int.toNat_zero, zero_add]
    refine ⟨(hgt 1).mpr (by simpa using Real.sin_pos_of_pos_of_lt_pi hθ₀ hlt), fun k hk ↦ ?_⟩
    rw [Nat.lt_one_iff.mp hk, ← not_lt, hgt 0]; simp
  · have hα_lt : α < Real.pi := by dsimp only [α]; linarith
    set m : ℕ := ⌊Real.pi / α⌋.toNat
    have hm_coe : (m : ℝ) = (⌊Real.pi / α⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hm_le : (m : ℝ) * α ≤ Real.pi :=
      (le_div_iff₀ hα_pos).mp (hm_coe ▸ Int.floor_le (Real.pi / α))
    have hlt_m1 : Real.pi < ((m + 1 : ℕ) : ℝ) * α := by
      rw [Nat.cast_add, Nat.cast_one, hm_coe]
      exact (div_lt_iff₀ hα_pos).mp (Int.lt_floor_add_one (Real.pi / α))
    refine ⟨(hgt (m + 1)).mpr ?_, fun k hk ↦ ?_⟩
    · rw [hsin_neg (m + 1), neg_pos]
      have harg_lt : ((m + 1 : ℕ) : ℝ) * α < 2 * Real.pi := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
      have hpos := Real.sin_pos_of_pos_of_lt_pi
        (x := ((m + 1 : ℕ) : ℝ) * α - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos; linarith
    · rw [← not_lt, hgt k, hsin_neg k, not_lt, neg_nonpos]
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg k) hα_pos.le)
        ((mul_le_mul_of_nonneg_right hkm hα_pos.le).trans hm_le)

/-- Theorem 4, Case 3.6: $d' = 0$, $\theta \in (0, 2\pi) \setminus \{\pi\}$, and $b' = \pi$ implies
$L(\omega, \omega^*) = \lfloor \pi / \theta \rfloor + 1$. -/
theorem firstCrossing_case3_6 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 2 * Real.pi) (hθne : θ ≠ Real.pi) (hb' : b' = Real.pi) :
    firstCrossing P B ω ωStar = ((⌊Real.pi / θ⌋.toNat + 1 : ℕ) : ℕ∞) := by
  subst hb'
  have hh' : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B =
      a' * A ^ k * Real.sin (k * (2 * Real.pi - θ) + 0) + c' := fun k ↦ by
    rw [hh k, add_zero, Real.sin_add_pi]
    have harg : (k : ℝ) * (2 * Real.pi - θ) = -((k : ℝ) * θ) + (k : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hres := firstCrossing_case3_5 (θ := 2 * Real.pi - θ) (b' := 0) hh' hA₀ ha' hd'
    (by linarith) (by linarith) (by intro h; apply hθne; linarith) rfl
  rwa [show 2 * Real.pi - (2 * Real.pi - θ) = θ by ring] at hres

/-- Theorem 4, Case 3.7: $d' = 0$, $\theta \in (0, \pi]$, and $b' \in (\pi, 2\pi)$ implies
$L(\omega, \omega^*) = \lfloor (2\pi - b') / \theta \rfloor + 1$. -/
theorem firstCrossing_case3_7 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi) (hb'₀ : Real.pi < b') (hb'₁ : b' < 2 * Real.pi) :
    firstCrossing P B ω ωStar = ((⌊(2 * Real.pi - b') / θ⌋.toNat + 1 : ℕ) : ℕ∞) := by
  have hgt := case3_gt_iff_sin_pos hh hA₀ ha' hd'
  have hfl_nn : 0 ≤ ⌊(2 * Real.pi - b') / θ⌋ :=
    Int.floor_nonneg.mpr (div_pos (sub_pos.mpr hb'₁) hθ₀).le
  set m : ℕ := ⌊(2 * Real.pi - b') / θ⌋.toNat
  have hm_coe : (m : ℝ) = (⌊(2 * Real.pi - b') / θ⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hm_le : (m : ℝ) * θ ≤ 2 * Real.pi - b' :=
    (le_div_iff₀ hθ₀).mp (hm_coe ▸ Int.floor_le _)
  have hlt_m1 : 2 * Real.pi - b' < ((m + 1 : ℕ) : ℝ) * θ := by
    rw [Nat.cast_add, Nat.cast_one, hm_coe]
    exact (div_lt_iff₀ hθ₀).mp (Int.lt_floor_add_one _)
  have hupper : ((m + 1 : ℕ) : ℝ) * θ + b' < 3 * Real.pi := by
    rcases hθ₁.eq_or_lt with rfl | hθlt
    · have hm0 : ⌊(2 * Real.pi - b') / Real.pi⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨(div_pos (sub_pos.mpr hb'₁) Real.pi_pos).le, (div_lt_one Real.pi_pos).mpr (by linarith)⟩
      have hm_zero : m = 0 := by dsimp only [m]; rw [hm0]; rfl
      rw [hm_zero]; simp; linarith
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
  rw [firstCrossing_eq_coe_iff]
  refine ⟨(hgt (m + 1)).mpr ?_, fun k hk ↦ ?_⟩
  · have harg : ((m + 1 : ℕ) : ℝ) * θ + b' =
        (((m + 1 : ℕ) : ℝ) * θ + b' - 2 * Real.pi) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · rw [← not_lt, hgt k, not_lt]
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
    exact sin_nonpos_of_pi_le_of_le_two_pi
      (by nlinarith [mul_nonneg (Nat.cast_nonneg k) hθ₀.le])
      (by linarith [mul_le_mul_of_nonneg_right hkm hθ₀.le])

/-- Theorem 4, Case 3.8: $d' = 0$, $\theta \in (\pi, 2\pi)$, and $b' \in (\pi, 2\pi)$ implies
$L(\omega, \omega^*) = \lfloor (b' - \pi) / (2\pi - \theta) \rfloor + 1$. -/
theorem firstCrossing_case3_8 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (hA₀ : 0 < A) (ha' : 0 < a') (hd' : (ωStar ⬝ᵥ B - c') / a' = 0)
    (hθ₀ : Real.pi < θ) (hθ₁ : θ < 2 * Real.pi) (hb'₀ : Real.pi < b') (hb'₁ : b' < 2 * Real.pi) :
    firstCrossing P B ω ωStar =
      ((⌊(b' - Real.pi) / (2 * Real.pi - θ)⌋.toNat + 1 : ℕ) : ℕ∞) := by
  have hh' : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B =
      a' * A ^ k * Real.sin (k * (2 * Real.pi - θ) + (3 * Real.pi - b')) + c' := fun k ↦ by
    rw [hh k]
    have harg : (k : ℝ) * (2 * Real.pi - θ) + (3 * Real.pi - b') =
        (Real.pi - ((k : ℝ) * θ + b')) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hres := firstCrossing_case3_7 (θ := 2 * Real.pi - θ) (b' := 3 * Real.pi - b') hh'
    hA₀ ha' hd' (by linarith) (by linarith) (by linarith) (by linarith)
  rwa [show 2 * Real.pi - (3 * Real.pi - b') = b' - Real.pi by ring] at hres

/-- Theorem 4, Case 3 (degenerate amplitude $a' = 0$): $h(k) \equiv c'$, so
$L(\omega, \omega^*) = 0$ if $r^* < c'$ and $\infty$ if $c' \le r^*$. -/
theorem firstCrossing_case3_zero {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a' A b' c' θ : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a' * A ^ k * Real.sin (k * θ + b') + c')
    (ha' : a' = 0) :
    (ωStar ⬝ᵥ B < c' → firstCrossing P B ω ωStar = (0 : ℕ∞)) ∧
    (c' ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  subst ha'
  refine ⟨fun hlt ↦ firstCrossing_eq_zero (by rw [hh 0]; simpa using hlt),
    fun hle ↦ firstCrossing_eq_top_of_forall_le fun k ↦ by rw [hh k]; simpa using hle⟩

end Case3

/-! ### Part 3: Compiling 3-State Primitive Counterexample for Case 2.1 -/

section CounterexampleCase21

/-- Primitive 3-state doubly-stochastic transition matrix for the Case 2.1 counterexample, with
eigenvalue $1$ and a non-diagonalizable $2 \times 2$ Jordan block for eigenvalue $1/2$. -/
noncomputable def counterexampleP21 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 17 / 24 | 0, 1 => 5 / 24 | 0, 2 => 1 / 12
    | 1, 0 => 1 / 8 | 1, 1 => 5 / 8 | 1, 2 => 1 / 4
    | 2, 0 => 1 / 6 | 2, 1 => 1 / 6 | 2, 2 => 2 / 3

/-- Strictly increasing reward vector $B_{21} = (0, 1, 4)$ for `counterexampleP21`. -/
noncomputable def counterexampleB21 : Fin 3 → ℝ := ![0, 1, 4]

lemma counterexampleP21_mem_rowStochastic :
    counterexampleP21 ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [counterexampleP21],
    fun i ↦ by fin_cases i <;> norm_num [counterexampleP21, Fin.sum_univ_three]⟩

lemma counterexampleP21_isPrimitive : counterexampleP21.IsPrimitive := by
  refine ⟨fun i j ↦ Matrix.nonneg_of_mem_rowStochastic counterexampleP21_mem_rowStochastic,
    ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> norm_num [counterexampleP21]

/-- Counterexample refuting the source threshold test $h(z_3 + 1)$ in Theorem 4, Case 2.1:
on the primitive 3-state Jordan-block chain `(counterexampleP21, counterexampleB21)` with
$\omega = (0, 1, 0)$ and $\omega^* = (2/384, 279/384, 103/384)$, we have
$h(k) = -\frac{2}{3}(\frac{1}{2})^k + \frac{7}{24} k (\frac{1}{2})^{k-1} + \frac{5}{3}$,
$z_3 = 15/7 \notin \mathbb{Z}$ with $\lceil z_3 \rceil = 3$, both $h(4) < r^*$ and the
real-argument extension $h_{\mathbb{R}}(z_3 + 1) < r^*$, yet $h(3) > r^*$ and
$L(\omega, \omega^*) = 3 \ne \top$. -/
theorem counterexample_case2_1 :
    let ω : Fin 3 → ℝ := ![0, 1, 0]
    let ωStar : Fin 3 → ℝ := ![2 / 384, 279 / 384, 103 / 384]
    let z₃ : ℝ :=
      ((-2 / 3 : ℝ) * (1 / 2) - (-2 / 3) * (1 / 2) ^ 2 - (7 / 24) * (1 / 2)) /
        ((7 / 24) * ((1 / 2) - 1))
    counterexampleP21 ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    counterexampleP21.IsPrimitive ∧
    (0 = counterexampleB21 0 ∧ counterexampleB21 0 < counterexampleB21 1 ∧
      counterexampleB21 1 < counterexampleB21 2) ∧
    ((∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1) ∧
    ((∀ i, 0 < ωStar i) ∧ ∑ i, ωStar i = 1) ∧
    (∀ k : ℕ, (ω ᵥ* counterexampleP21 ^ k) ⬝ᵥ counterexampleB21 =
      (-2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k + (7 / 24 : ℝ) * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) + 5 / 3) ∧
    ωStar ⬝ᵥ counterexampleB21 = 691 / 384 ∧
    z₃ = 15 / 7 ∧ 0 < z₃ ∧ ⌈z₃⌉ = 3 ∧
    z₃ ∉ Set.range ((↑) : ℤ → ℝ) ∧
    (ω ᵥ* counterexampleP21 ^ 0) ⬝ᵥ counterexampleB21 ≤ ωStar ⬝ᵥ counterexampleB21 ∧
    (ω ᵥ* counterexampleP21 ^ 4) ⬝ᵥ counterexampleB21 < ωStar ⬝ᵥ counterexampleB21 ∧
    (-2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (z₃ + 1) +
      (7 / 24 : ℝ) * (z₃ + 1) * (1 / 2 : ℝ) ^ z₃ + 5 / 3 < ωStar ⬝ᵥ counterexampleB21 ∧
    firstCrossing counterexampleP21 counterexampleB21 ω ωStar = (3 : ℕ∞) ∧
    firstCrossing counterexampleP21 counterexampleB21 ω ωStar ≠ (⊤ : ℕ∞) := by
  intro ω ωStar z₃
  have hvec : ∀ k : ℕ, ω ᵥ* counterexampleP21 ^ k =
      ![1 / 3 - (1 / 3 : ℝ) * (1 / 2) ^ k - (1 / 24) * (k : ℝ) * (1 / 2) ^ (k - 1),
        1 / 3 + (2 / 3 : ℝ) * (1 / 2) ^ k - (1 / 24) * (k : ℝ) * (1 / 2) ^ (k - 1),
        1 / 3 - (1 / 3 : ℝ) * (1 / 2) ^ k + (1 / 12) * (k : ℝ) * (1 / 2) ^ (k - 1)] := by
    intro k
    induction k with
    | zero => ext j; fin_cases j <;> norm_num [ω]
    | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
        cases k with
        | zero =>
            ext j
            fin_cases j <;>
              norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, counterexampleP21]
        | succ m =>
            ext j
            fin_cases j <;>
              simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, counterexampleP21,
                pow_succ, Nat.cast_add, Nat.cast_one] <;>
              ring
  have hh : ∀ k : ℕ, (ω ᵥ* counterexampleP21 ^ k) ⬝ᵥ counterexampleB21 =
      (-2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k + (7 / 24 : ℝ) * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) + 5 / 3 :=
    fun k ↦ by rw [hvec k]; simp [dotProduct, Fin.sum_univ_three, counterexampleB21]; ring
  have hr : ωStar ⬝ᵥ counterexampleB21 = 691 / 384 := by
    norm_num [dotProduct, Fin.sum_univ_three, ωStar, counterexampleB21]
  have hz₃_eq : z₃ = 15 / 7 := by dsimp only [z₃]; norm_num
  have hceil : ⌈z₃⌉ = 3 := by
    rw [hz₃_eq, Int.ceil_eq_iff]; norm_num
  have hnot_int : z₃ ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨n, hn⟩
    rw [hz₃_eq] at hn
    have h7 : (7 * n : ℤ) = 15 := by
      have : ((7 * n : ℤ) : ℝ) = (15 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hreal_ext : (-2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (z₃ + 1) +
      (7 / 24 : ℝ) * (z₃ + 1) * (1 / 2 : ℝ) ^ z₃ + 5 / 3 < ωStar ⬝ᵥ counterexampleB21 := by
    rw [hz₃_eq, hr]
    have hsplit : (1 / 2 : ℝ) ^ ((15 / 7 : ℝ) + 1) = (1 / 2 : ℝ) ^ (15 / 7 : ℝ) * (1 / 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
    have hpow_lt : (1 / 2 : ℝ) ^ (15 / 7 : ℝ) < 51 / 224 := by
      rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        (by norm_num : (7 : ℕ) ≠ 0)]
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (15 / 7 : ℝ)) 7,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hsplit]
    linarith
  have hfc : firstCrossing counterexampleP21 counterexampleB21 ω ωStar = (3 : ℕ∞) := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
    refine ⟨by rw [hh 3, hr]; norm_num, fun k hk ↦ ?_⟩
    interval_cases k <;> (rw [hh, hr]; norm_num)
  refine ⟨counterexampleP21_mem_rowStochastic, counterexampleP21_isPrimitive,
    by norm_num [counterexampleB21],
    ⟨fun i ↦ by fin_cases i <;> norm_num [ω], by norm_num [Fin.sum_univ_three, ω]⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [ωStar], by norm_num [Fin.sum_univ_three, ωStar]⟩,
    hh, hr, hz₃_eq, by rw [hz₃_eq]; norm_num, hceil, hnot_int,
    by rw [hh 0, hr]; norm_num, by rw [hh 4, hr]; norm_num, hreal_ext,
    hfc, by rw [hfc]; exact ENat.natCast_ne_top 3⟩

end CounterexampleCase21

/-! ### Part 4: Joint Intended-Domain Non-Vacuity Verification -/

section JointNonVacuity

/-- Joint intended-domain non-vacuity on the primitive 3-state POMDP
`(counterexampleP12, counterexampleB12, β = 1/3)`: simultaneously verifies row-stochasticity,
primitivity, strictly increasing rewards $0 = B_0 < B_1 < B_2$, classical indexability (Theorem 2),
Whittle index bounds and decision-boundary attainment at $\omega = (1/3, 1/3, 1/3)$ (Lemma 1),
relaxed indexability, nonvanishing denominator, and unique threshold-indifference characterization
of `approxWhittleIndex` (Theorem 3), Lemma 4 Case 1 closed form of `kStepReward`, and explicit
first-crossing computation via Theorem 4 (Case 1.12). -/
theorem joint_intended_domain_nonvacuity :
    let hP := counterexampleP12_mem_rowStochastic
    let hβ₀ : (0 : ℝ) < 1 / 3 := by norm_num
    let hβ₁ : (1 / 3 : ℝ) < 1 := by norm_num
    let ω : StdSimplex ℝ (Fin 3) := mkBelief ![1 / 3, 1 / 3, 1 / 3]
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
    let ω₀ : Fin 3 → ℝ := ![2 / 5, 3 / 5, 0]
    counterexampleP12 ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    counterexampleP12.IsPrimitive ∧
    (0 = counterexampleB12 0 ∧ counterexampleB12 0 < counterexampleB12 1 ∧
      counterexampleB12 1 < counterexampleB12 2) ∧
    IsIndexable counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ ∧
    whittleIndex counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ ω ∈ Set.Icc (0 : ℝ) 10 ∧
    ω ∈ decisionBoundary counterexampleP12 hP counterexampleB12 hβ₀ hβ₁
      (whittleIndex counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ ω) ∧
    IsRelaxedIndexable counterexampleP12 hP counterexampleB12 (1 / 3) ∧
    approxWhittleDenom counterexampleP12 counterexampleB12 (1 / 3) ω.weights ≠ 0 ∧
    (thresholdActiveValue counterexampleP12 hP counterexampleB12 (1 / 3)
        (approxWhittleIndex counterexampleP12 counterexampleB12 (1 / 3) ω.weights) ω =
      thresholdPassiveValue counterexampleP12 hP counterexampleB12 (1 / 3)
        (approxWhittleIndex counterexampleP12 counterexampleB12 (1 / 3) ω.weights) ω ∧
      ∀ m : ℝ,
        thresholdActiveValue counterexampleP12 hP counterexampleB12 (1 / 3) m ω =
          thresholdPassiveValue counterexampleP12 hP counterexampleB12 (1 / 3) m ω →
        m = approxWhittleIndex counterexampleP12 counterexampleB12 (1 / 3) ω.weights) ∧
    (∀ k : ℕ, kStepReward counterexampleP12 counterexampleB12 ω₀ k =
      (1 / 10 : ℝ) * (-1 / 2 : ℝ) ^ k + (-19 / 6 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3) ∧
    firstCrossing counterexampleP12 counterexampleB12 ω₀ ω.weights = (6 : ℕ∞) ∧
    firstCrossing counterexampleP12 counterexampleB12
      ((ω.weights : Fin 3 → ℝ) ᵥ* counterexampleP12) ω.weights = (⊤ : ℕ∞) := by
  intro hP hβ₀ hβ₁ ω ω₀
  have hBinf : Finset.univ.inf' Finset.univ_nonempty counterexampleB12 = 0 :=
    le_antisymm
      ((Finset.inf'_le counterexampleB12 (Finset.mem_univ (0 : Fin 3))).trans_eq
        (by norm_num [counterexampleB12]))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [counterexampleB12])
  have hBsup : Finset.univ.sup' Finset.univ_nonempty counterexampleB12 = 10 :=
    le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [counterexampleB12])
      ((by norm_num [counterexampleB12] : (10 : ℝ) = counterexampleB12 2).trans_le
        (Finset.le_sup' counterexampleB12 (Finset.mem_univ (2 : Fin 3))))
  have hW_Icc : whittleIndex counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ ω ∈
      Set.Icc (0 : ℝ) 10 := by
    simpa only [hBinf, hBsup] using
      whittleIndex_mem_Icc counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ ω
  have hden : approxWhittleDenom counterexampleP12 counterexampleB12 (1 / 3) ω.weights ≠ 0 :=
    (approxWhittleDenom_pos_of_lt_half counterexampleP12 hP counterexampleB12
      hβ₀.le (by norm_num) ω).ne'
  have h12 := counterexample_case1_12
  have hh : ∀ k : ℕ, kStepReward counterexampleP12 counterexampleB12 ω₀ k =
      (1 / 10 : ℝ) * (-1 / 2 : ℝ) ^ k + (-19 / 6 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3 := h12.2.2.2.2.2.1
  have hfc_eq : firstCrossing counterexampleP12 counterexampleB12 ω₀ ω.weights = (6 : ℕ∞) := by
    simpa [ω, mkBelief_weights_fun] using h12.2.2.2.2.2.2.2.2.2.2.2.1
  have hω_stat : (ω.weights : Fin 3 → ℝ) ᵥ* counterexampleP12 = ω.weights := by
    have h0 := counterexampleP12_vecMul_pow 0 0 1
    simpa [ω, mkBelief_weights_fun] using h0
  have hω_hh : ∀ k : ℕ, (((ω.weights : Fin 3 → ℝ) ᵥ* counterexampleP12) ᵥ*
      counterexampleP12 ^ k) ⬝ᵥ counterexampleB12 =
      (0 : ℝ) * (1 / 4 : ℝ) ^ k + (0 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3 := fun k ↦ by
    rw [hω_stat]
    have hk := counterexampleP12_vecMul_pow 0 0 k
    have hwk : (ω.weights : Fin 3 → ℝ) ᵥ* counterexampleP12 ^ k = ω.weights := by
      simpa [ω, mkBelief_weights_fun] using hk
    rw [hwk]
    norm_num [ω, mkBelief_weights_fun, dotProduct, Fin.sum_univ_three, counterexampleB12]
  have hfc_stat : firstCrossing counterexampleP12 counterexampleB12
      ((ω.weights : Fin 3 → ℝ) ᵥ* counterexampleP12) ω.weights = (⊤ : ℕ∞) :=
    firstCrossing_case1_2 hω_hh (by norm_num) rfl (Or.inr (by norm_num)) (by
      rw [hω_hh 0, hω_hh 1]
      norm_num [ω, mkBelief_weights_fun, dotProduct, Fin.sum_univ_three, counterexampleB12])
  refine ⟨hP, counterexampleP12_isPrimitive, by norm_num [counterexampleB12],
    isIndexable_of_beta_le_half counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ (by norm_num),
    hW_Icc, whittleIndex_mem_decisionBoundary counterexampleP12 hP counterexampleB12 hβ₀ hβ₁ ω,
    isRelaxedIndexable_of_lt_half counterexampleP12 hP counterexampleB12 hβ₀.le (by norm_num),
    hden,
    approxWhittleIndex_eq_unique_subsidy counterexampleP12 hP counterexampleB12 hβ₀.le hβ₁ ω hden,
    hh, hfc_eq, hfc_stat⟩

end JointNonVacuity

end Papers.arxiv_2107_11939
