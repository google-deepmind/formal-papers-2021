module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Rational approximations to
   two irrational numbers", arXiv:2104.03405, https://arxiv.org/abs/2104.03405, DOI:
   https://doi.org/10.2140/moscow.2022.11.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03405.Defs

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Optimality of Shulga's Constant for `arXiv:2104.03405v2`

Proves Part 2 of Theorem 1 (``) under standard Lean axioms, showing that Shulga's
constant $C = \sqrt{5}(1 - \sqrt{\phi})$ is optimal: for every $\varepsilon > 0$ there exist
irrational numbers $\alpha, \beta$ with $\alpha \pm \beta \notin \mathbb{Z}$ such that
$|1/\psi_\alpha(t) - 1/\psi_\beta(t)| \le (C + \varepsilon) t$ for all sufficiently large $t$.

## Main declarations

- `exists_coprime_int_add_mul_phi_approx`: coprime integers `U, V` approximating `√τ` via
  `V + U / τ`.
- `fibShiftSeq`, `fibShiftSeq_succ_eq`, `fibShiftSeq_coprime`, `fibShiftSeq_succ_mul_tau_add`,
  `fibShiftSeq_binet`, `tendsto_fib_div_tau_pow`, `tendsto_fib_succ_div_tau_pow`,
  `tendsto_fibShiftSeq_div_tau_pow`, `eventually_fib_lt_fibShiftSeq_lt_fib_succ`: Fibonacci-type
  sequence `X_n`, exact linear-form identity, Binet formula, and interleaving `F_n < X_n < F_{n+1}`.
- `exists_continuant_eq_pair`, `appendOnesSeq`, `one_le_appendOnesSeq`,
  `irrational_infEvalInt_appendOnesSeq`, `cfPartQuotNat_infEvalInt_appendOnesSeq`,
  `cfIter_infEvalInt_appendOnesSeq_eq_tau`, `convDen_infEvalInt_appendOnesSeq_eq_fibShiftSeq`:
  construction of `θ = [0; b₁, …, b_w, 1, 1, …]` realizing `(X_n)` as convergent denominators.
- `cfIter_tau`, `cfPartQuotNat_tau`, `convDen_tau`, `inv_irrationalityMeasure_tau`,
  `inv_irrationalityMeasure_theta`, `tau_sub_add_ne_intCast_of_measure`: exact reciprocal
  irrationality measure formulas on convergent intervals and `τ ± θ ∉ ℤ`.
- `theorem_one_part_two`: Theorem 1, part 2 (`` optimality).

## Source correspondence

- `main.tex` (`arXiv:2104.03405v2`, L146-150, Section 4, L513-548,
  ``, ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03405

open Filter GenContFract Dynamics

/-! ### Coprime Diophantine Approximation to `√τ` -/

section CoprimeApprox

private lemma fib_cassini (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
      rw [show n + 3 = (n + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (n + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib n := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [h2] at ih
    rw [h1, h2, pow_succ]
    linear_combination -ih

private lemma fib_succ_mul_phi_sub_fib (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) * phi - (Nat.fib n : ℝ) = (-1 : ℝ) ^ n * phi ^ (n + 1) := by
  have hfib := Real.fib_succ_sub_goldenRatio_mul_fib n
  have hconj : Real.goldenConj = -phi := by rw [Real.goldenConj, phi_def]; ring
  rw [← tau_def, hconj] at hfib
  have hmul := congrArg (· * phi) hfib
  have hL : ((Nat.fib (n + 1) : ℝ) - tau * (Nat.fib n : ℝ)) * phi =
      (Nat.fib (n + 1) : ℝ) * phi - (Nat.fib n : ℝ) := by
    calc ((Nat.fib (n + 1) : ℝ) - tau * (Nat.fib n : ℝ)) * phi
        = (Nat.fib (n + 1) : ℝ) * phi - (Nat.fib n : ℝ) * (tau * phi) := by ring
      _ = (Nat.fib (n + 1) : ℝ) * phi - (Nat.fib n : ℝ) := by rw [tau_mul_phi, mul_one]
  have hR : (-phi) ^ n * phi = (-1 : ℝ) ^ n * phi ^ (n + 1) := by
    rw [show -phi = (-1 : ℝ) * phi by ring, mul_pow, pow_succ']; ring
  rwa [hL, hR] at hmul

/-- For every `δ > 0`, there exist coprime integers `U, V : ℤ` such that
`|V + U / τ - √τ| < δ`. -/
theorem exists_coprime_int_add_mul_phi_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ U V : ℤ, IsCoprime U V ∧ |(V : ℝ) + (U : ℝ) / tau - √tau| < δ := by
  have ht : Tendsto (fun k : ℕ ↦ phi ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one phi_pos.le phi_lt_one
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht δ hδ
  have hpow : phi ^ (n + 1) < δ := by
    have hdist := hn (n + 1) (Nat.le_succ n)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos phi_pos _)] at hdist
  set x : ℝ := (Nat.fib (n + 1) : ℝ) * phi - (Nat.fib n : ℝ)
  set y : ℝ := (Nat.fib (n + 2) : ℝ) * phi - (Nat.fib (n + 1) : ℝ)
  have hx_eq : x = (-1 : ℝ) ^ n * phi ^ (n + 1) := fib_succ_mul_phi_sub_fib n
  have hx_abs : |x| = phi ^ (n + 1) := by
    rw [hx_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos phi_pos _)]
  have hx_pos : 0 < |x| := by rw [hx_abs]; exact pow_pos phi_pos _
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  set a : ℤ := round ((√tau - y) / x)
  refine ⟨a * (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ),
    -(a * (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ)), ?_, ?_⟩
  · refine ⟨(-1 : ℤ) ^ (n + 1) * (Nat.fib n : ℤ),
      (-1 : ℤ) ^ (n + 1) * (Nat.fib (n + 1) : ℤ), ?_⟩
    have hcas := fib_cassini n
    have hsq : ((-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1)) = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℤ) ^ (n + 1)) * hcas + hsq
  · have hdiv : ((a * (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) : ℤ) : ℝ) / tau =
        ((a : ℝ) * (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ)) * phi := by
      rw [div_eq_mul_inv, tau_inv_eq_phi]; push_cast; ring
    have hlin : ((-(a * (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ)) : ℤ) : ℝ) +
          ((a * (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) : ℤ) : ℝ) / tau - √tau =
        x * ((a : ℝ) - (√tau - y) / x) := by
      rw [hdiv]; push_cast; field_simp [hx_ne]; dsimp only [x, y]; ring
    have hround : |(a : ℝ) - (√tau - y) / x| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_sub_round ((√tau - y) / x)
    rw [hlin, abs_mul]
    calc |x| * |(a : ℝ) - (√tau - y) / x|
        ≤ |x| * (1 / 2) := mul_le_mul_of_nonneg_left hround hx_pos.le
      _ < |x| := by linarith
      _ = phi ^ (n + 1) := hx_abs
      _ < δ := hpow

end CoprimeApprox

/-! ### Linear Recurrence `X_n`, Binet Formula, and Interleaving -/

section FibShiftSequence

/-- Fibonacci-type linear recurrence `X_0 = U`, `X_1 = V`, `X_{n+2} = X_{n+1} + X_n`. -/
def fibShiftSeq (U V : ℤ) : ℕ → ℤ
  | 0 => U
  | 1 => V
  | n + 2 => fibShiftSeq U V (n + 1) + fibShiftSeq U V n

/-- Definitional formula for `fibShiftSeq`. -/
theorem fibShiftSeq_def (U V : ℤ) (n : ℕ) :
    fibShiftSeq U V n = match n with
      | 0 => U
      | 1 => V
      | k + 2 => fibShiftSeq U V (k + 1) + fibShiftSeq U V k := by
  rcases n with _ | _ | k <;> rfl

/-- Base value `fibShiftSeq U V 0 = U`. -/
@[simp, grind =] theorem fibShiftSeq_zero (U V : ℤ) : fibShiftSeq U V 0 = U := by rfl

/-- Initial step value `fibShiftSeq U V 1 = V`. -/
@[simp, grind =] theorem fibShiftSeq_one (U V : ℤ) : fibShiftSeq U V 1 = V := by rfl

/-- Two-step recurrence `fibShiftSeq U V (n + 2) = fibShiftSeq U V (n + 1) + fibShiftSeq U V n`.
-/
@[simp, grind =]
theorem fibShiftSeq_add_two (U V : ℤ) (n : ℕ) :
    fibShiftSeq U V (n + 2) = fibShiftSeq U V (n + 1) + fibShiftSeq U V n := by rfl

/-- Closed-form expression `X_{n+1} = V * F_{n+1} + U * F_n` for all `n : ℕ`. -/
theorem fibShiftSeq_succ_eq (U V : ℤ) (n : ℕ) :
    fibShiftSeq U V (n + 1) = V * (Nat.fib (n + 1) : ℤ) + U * (Nat.fib n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [show k + 2 + 1 = (k + 1) + 2 by omega, fibShiftSeq_add_two,
        ih (k + 1) (by omega), ih k (by omega),
        show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
      push_cast; ring

/-- Adjacent values `X_n` and `X_{n+1}` remain coprime whenever `IsCoprime U V`. -/
theorem fibShiftSeq_coprime {U V : ℤ} (hUV : IsCoprime U V) (n : ℕ) :
    IsCoprime (fibShiftSeq U V n) (fibShiftSeq U V (n + 1)) := by
  induction n with
  | zero => simpa using hUV
  | succ n ih =>
    rcases ih with ⟨a, b, hab⟩
    refine ⟨b - a, a, ?_⟩
    rw [fibShiftSeq_add_two]; linear_combination hab

/-- Exact linear-form identity `X_{n+1} * τ + X_n = (V + U / τ) * τ ^ (n + 1)` for all `n : ℕ`.
-/
theorem fibShiftSeq_succ_mul_tau_add (U V : ℤ) (n : ℕ) :
    (fibShiftSeq U V (n + 1) : ℝ) * tau + (fibShiftSeq U V n : ℝ) =
      ((V : ℝ) + (U : ℝ) / tau) * tau ^ (n + 1) := by
  have hτ : tau ≠ 0 := tau_pos.ne'
  cases n with
  | zero => simp only [fibShiftSeq_one, fibShiftSeq_zero, zero_add, pow_one]; field_simp [hτ]
  | succ m =>
    rw [fibShiftSeq_succ_eq, fibShiftSeq_succ_eq]
    have hF1 : tau * (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 1) : ℝ) = tau ^ (m + 2) := by
      simpa [tau_def] using Real.goldenRatio_mul_fib_succ_add_fib (m + 1)
    have hF0 : tau * (Nat.fib (m + 1) : ℝ) + (Nat.fib m : ℝ) = tau ^ (m + 1) := by
      simpa [tau_def] using Real.goldenRatio_mul_fib_succ_add_fib m
    push_cast
    calc ((V : ℝ) * (Nat.fib (m + 2) : ℝ) + (U : ℝ) * (Nat.fib (m + 1) : ℝ)) * tau +
          ((V : ℝ) * (Nat.fib (m + 1) : ℝ) + (U : ℝ) * (Nat.fib m : ℝ))
        = (V : ℝ) * (tau * (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 1) : ℝ)) +
            (U : ℝ) * (tau * (Nat.fib (m + 1) : ℝ) + (Nat.fib m : ℝ)) := by ring
      _ = (V : ℝ) * tau ^ (m + 2) + (U : ℝ) * tau ^ (m + 1) := by rw [hF1, hF0]
      _ = ((V : ℝ) + (U : ℝ) / tau) * tau ^ (m + 1 + 1) := by
            rw [show m + 1 + 1 = m + 2 by omega, pow_succ' tau (m + 1)]; field_simp [hτ]

/-- Binet formula for `fibShiftSeq U V n` in terms of `τ` and `Real.goldenConj`. -/
theorem fibShiftSeq_binet (U V : ℤ) (n : ℕ) :
    (fibShiftSeq U V n : ℝ) =
      (((V : ℝ) + (U : ℝ) / tau) * tau ^ n -
        ((V : ℝ) - (U : ℝ) * tau) * Real.goldenConj ^ n) / √5 := by
  have hτ : tau ≠ 0 := tau_pos.ne'
  have hs5 : √5 ≠ 0 := by norm_num
  cases n with
  | zero =>
    simp only [fibShiftSeq_zero, pow_zero, mul_one]
    have hdiv : (U : ℝ) / tau = (U : ℝ) * phi := by rw [div_eq_mul_inv, tau_inv_eq_phi]
    calc (U : ℝ) = (U : ℝ) * (tau + phi) / √5 := by rw [tau_add_phi]; field_simp [hs5]
      _ = (((V : ℝ) + (U : ℝ) * phi) - ((V : ℝ) - (U : ℝ) * tau)) / √5 := by ring
      _ = (((V : ℝ) + (U : ℝ) / tau) - ((V : ℝ) - (U : ℝ) * tau)) / √5 := by rw [← hdiv]
  | succ m =>
    rw [fibShiftSeq_succ_eq]
    push_cast
    rw [Real.coe_fib_eq (m + 1), Real.coe_fib_eq m, ← tau_def]
    have hmul : tau * Real.goldenConj = -1 := by
      rw [tau_def]; exact Real.goldenRatio_mul_goldenConj
    rw [pow_succ' tau m, pow_succ' Real.goldenConj m]
    have h1 : (V : ℝ) * ((tau * tau ^ m - Real.goldenConj * Real.goldenConj ^ m) / √5) +
        (U : ℝ) * ((tau ^ m - Real.goldenConj ^ m) / √5) =
        (((V : ℝ) * tau + (U : ℝ)) * tau ^ m -
          ((V : ℝ) * Real.goldenConj + (U : ℝ)) * Real.goldenConj ^ m) / √5 := by ring
    have h2 : (V : ℝ) * tau + (U : ℝ) = ((V : ℝ) + (U : ℝ) / tau) * tau := by field_simp [hτ]
    have h3 : (V : ℝ) * Real.goldenConj + (U : ℝ) =
        ((V : ℝ) - (U : ℝ) * tau) * Real.goldenConj := by linear_combination (U : ℝ) * hmul
    rw [h1, h2, h3]
    ring

private lemma abs_goldenConj_div_tau_lt_one : |Real.goldenConj / tau| < 1 := by
  have hconj : Real.goldenConj = -phi := by rw [Real.goldenConj, phi_def]; ring
  rw [hconj, abs_div, abs_neg, abs_of_pos phi_pos, abs_of_pos tau_pos, div_lt_one tau_pos]
  exact phi_lt_one.trans one_lt_tau

private lemma tendsto_goldenConj_div_tau_pow :
    Tendsto (fun n : ℕ ↦ (Real.goldenConj / tau) ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_goldenConj_div_tau_lt_one

/-- Limit `F_n / τ ^ n → 1 / √5`. -/
theorem tendsto_fib_div_tau_pow :
    Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ) / tau ^ n) atTop (nhds (1 / √5)) := by
  have heq : (fun n : ℕ ↦ (Nat.fib n : ℝ) / tau ^ n) =
      fun n : ℕ ↦ (1 - (Real.goldenConj / tau) ^ n) / √5 := by
    ext n
    rw [Real.coe_fib_eq n, ← tau_def, div_right_comm, sub_div,
      div_self (pow_pos tau_pos n).ne', (div_pow Real.goldenConj tau n).symm]
  have hlim : (1 : ℝ) / √5 = (1 - 0) / √5 := by ring
  rw [heq, hlim]
  exact (tendsto_const_nhds.sub tendsto_goldenConj_div_tau_pow).div_const √5

/-- Shifted limit `F_{n+1} / τ ^ n → τ / √5`. -/
theorem tendsto_fib_succ_div_tau_pow :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / tau ^ n) atTop (nhds (tau / √5)) := by
  have heq : (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / tau ^ n) =
      fun n : ℕ ↦ tau * ((Nat.fib (n + 1) : ℝ) / tau ^ (n + 1)) := by
    ext n; rw [pow_succ']; field_simp [tau_pos.ne', (pow_pos tau_pos n).ne']
  rw [heq, show tau / √5 = tau * (1 / √5) by ring]
  exact tendsto_const_nhds.mul (tendsto_fib_div_tau_pow.comp (tendsto_add_atTop_nat 1))

/-- Asymptotic limit `X_n / τ ^ n → (V + U / τ) / √5`. -/
theorem tendsto_fibShiftSeq_div_tau_pow (U V : ℤ) :
    Tendsto (fun n : ℕ ↦ (fibShiftSeq U V n : ℝ) / tau ^ n) atTop
      (nhds (((V : ℝ) + (U : ℝ) / tau) / √5)) := by
  have heq : (fun n : ℕ ↦ (fibShiftSeq U V n : ℝ) / tau ^ n) =
      fun n : ℕ ↦ (((V : ℝ) + (U : ℝ) / tau) -
        ((V : ℝ) - (U : ℝ) * tau) * (Real.goldenConj / tau) ^ n) / √5 := by
    ext n
    have hτn : tau ^ n ≠ 0 := (pow_pos tau_pos n).ne'
    rw [fibShiftSeq_binet U V n, div_right_comm, sub_div, mul_div_cancel_right₀ _ hτn,
      mul_div_assoc, (div_pow Real.goldenConj tau n).symm]
  rw [heq]
  have h0 : Tendsto (fun n : ℕ ↦ ((V : ℝ) - (U : ℝ) * tau) * (Real.goldenConj / tau) ^ n)
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_goldenConj_div_tau_pow
  simpa using (tendsto_const_nhds.sub h0).div_const √5

/-- When `1 < V + U / τ < τ`, the sequence `X_n` eventually interleaves strictly between
consecutive Fibonacci numbers: `F_n < X_n < F_{n+1}`. -/
theorem eventually_fib_lt_fibShiftSeq_lt_fib_succ {U V : ℤ}
    (hlo : 1 < (V : ℝ) + (U : ℝ) / tau) (hhi : (V : ℝ) + (U : ℝ) / tau < tau) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.fib n : ℤ) < fibShiftSeq U V n ∧ fibShiftSeq U V n < (Nat.fib (n + 1) : ℤ) := by
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop,
      (Nat.fib n : ℝ) / tau ^ n < (fibShiftSeq U V n : ℝ) / tau ^ n :=
    tendsto_fib_div_tau_pow.eventually_lt (tendsto_fibShiftSeq_div_tau_pow U V)
      (div_lt_div_of_pos_right hlo hs5)
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (fibShiftSeq U V n : ℝ) / tau ^ n < (Nat.fib (n + 1) : ℝ) / tau ^ n :=
    (tendsto_fibShiftSeq_div_tau_pow U V).eventually_lt tendsto_fib_succ_div_tau_pow
      (div_lt_div_of_pos_right hhi hs5)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hpow : 0 < tau ^ n := pow_pos tau_pos n
  exact ⟨by exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp h1,
    by exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp h2⟩

end FibShiftSequence

/-! ### Construction of `θ = [0; b₁, …, b_w, 1, 1, …]` -/

section ThetaConstruction

/-- Any coprime pair `0 < p < q` admits a nonempty list `l` of positive integers with
`continuant l = q` and `continuant l.tail = p`. -/
theorem exists_continuant_eq_pair {p q : ℕ} (hp0 : 0 < p) (hpq : p < q)
    (hcop : Nat.Coprime p q) :
    ∃ l : List ℕ, l ≠ [] ∧ (∀ d ∈ l, 1 ≤ d) ∧ continuant l = q ∧ continuant l.tail = p := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    by_cases hrem : q % p = 0
    · have hp_dvd1 : p ∣ 1 := by
        simpa [hcop.gcd_eq_one] using Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero hrem)
      have hp1 : p = 1 := Nat.dvd_one.mp hp_dvd1
      refine ⟨[q], List.cons_ne_nil q [], fun d hd ↦ ?_, by simp, by simp [hp1]⟩
      rw [List.mem_singleton] at hd; omega
    · have hr0 : 0 < q % p := Nat.pos_of_ne_zero hrem
      have hrp : q % p < p := Nat.mod_lt q hp0
      have hcop_r : Nat.Coprime (q % p) p := by
        rw [Nat.Coprime, ← Nat.gcd_rec p q]; exact hcop.gcd_eq_one
      obtain ⟨l', hl'ne, hl'1, hcl', hcl't⟩ := ih p hpq hr0 hrp hcop_r
      have hd1 : 1 ≤ q / p := Nat.div_pos hpq.le hp0
      refine ⟨(q / p) :: l', List.cons_ne_nil _ _, fun d hd ↦ ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hmem
        · exact hd1
        · exact hl'1 d hmem
      · rcases hl_cases : l' with _ | ⟨b, rest⟩
        · exact absurd hl_cases hl'ne
        · have hrest : continuant rest = q % p := by simpa [hl_cases] using hcl't
          rw [continuant_cons_cons, ← hl_cases, hcl', hrest, mul_comm (q / p) p, Nat.div_add_mod]
      · simpa using hcl'

/-- `1`-indexed continued-fraction digit sequence `[0; r₀, …, r_{w-1}, 1, 1, …]`. -/
def appendOnesSeq (r : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if h : m < r.length then r[m] else 1

/-- Definitional formula for `appendOnesSeq`. -/
theorem appendOnesSeq_def (r : List ℕ) (n : ℕ) :
    appendOnesSeq r n = match n with
      | 0 => 0
      | m + 1 => if h : m < r.length then r[m] else 1 := by
  cases n <;> rfl

/-- Initial zero entry `appendOnesSeq r 0 = 0`. -/
@[simp, grind =] theorem appendOnesSeq_zero (r : List ℕ) : appendOnesSeq r 0 = 0 := by rfl

/-- Prefix entry `appendOnesSeq r (m + 1) = r[m]` for `m < r.length`. -/
@[simp, grind =]
theorem appendOnesSeq_succ_lt {r : List ℕ} {m : ℕ} (hm : m < r.length) :
    appendOnesSeq r (m + 1) = r[m] := by
  simp [appendOnesSeq_def, hm]

/-- Tail entry `appendOnesSeq r (m + 1) = 1` for `r.length ≤ m`. -/
@[simp, grind =]
theorem appendOnesSeq_succ_ge {r : List ℕ} {m : ℕ} (hm : r.length ≤ m) :
    appendOnesSeq r (m + 1) = 1 := by
  simp [appendOnesSeq_def, Nat.not_lt.mpr hm]

/-- Every positive-indexed entry of `appendOnesSeq r` is at least `1` when `∀ d ∈ r, 1 ≤ d`. -/
theorem one_le_appendOnesSeq {r : List ℕ} (hr : ∀ d ∈ r, 1 ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ appendOnesSeq r i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  by_cases hm : m < r.length
  · rw [appendOnesSeq_succ_lt hm]; exact hr _ (List.getElem_mem hm)
  · rw [appendOnesSeq_succ_ge (Nat.not_lt.mp hm)]

/-- Irrationality of `θ = infEvalInt 0 (appendOnesSeq r)` when `∀ d ∈ r, 1 ≤ d`. -/
theorem irrational_infEvalInt_appendOnesSeq {r : List ℕ} (hr : ∀ d ∈ r, 1 ≤ d) :
    Irrational (infEvalInt 0 (appendOnesSeq r)) :=
  irrational_infEvalInt 0 fun _ hi ↦ one_le_appendOnesSeq hr hi

/-- Partial quotients of `θ = infEvalInt 0 (appendOnesSeq r)` recover `appendOnesSeq r m`. -/
theorem cfPartQuotNat_infEvalInt_appendOnesSeq {r : List ℕ} (hr : ∀ d ∈ r, 1 ≤ d)
    {m : ℕ} (hm : 1 ≤ m) :
    cfPartQuotNat (infEvalInt 0 (appendOnesSeq r)) m = appendOnesSeq r m := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ appendOnesSeq r i := fun _ hi ↦ one_le_appendOnesSeq hr hi
  have hmem : infEvalInt 0 (appendOnesSeq r) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← cfDigit_eq_cfPartQuotNat hmem j, cfDigit_infEvalInt_zero ha (by omega)]

/-- Every tail complete quotient `cfIter θ (m + 1)` for `m ≥ r.length` equals `τ`. -/
theorem cfIter_infEvalInt_appendOnesSeq_eq_tau {r : List ℕ} (hr : ∀ d ∈ r, 1 ≤ d)
    {m : ℕ} (hm : r.length ≤ m) :
    cfIter (infEvalInt 0 (appendOnesSeq r)) (m + 1) = tau := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ appendOnesSeq r i := fun _ hi ↦ one_le_appendOnesSeq hr hi
  set θ := infEvalInt 0 (appendOnesSeq r)
  have hfr : Int.fract θ = θ :=
    Int.fract_eq_self.mpr ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩
  have hshift : infEvalInt 0 (fun i ↦ appendOnesSeq r (m + i)) = infEvalInt 0 (fun _ ↦ 1) := by
    have hfin : finEvalInt 0 (fun i ↦ appendOnesSeq r (m + i)) = finEvalInt 0 (fun _ ↦ 1) := by
      ext n
      rw [finEvalInt_def, finEvalInt_def]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      rw [show m + (i + 1) = (m + i) + 1 by omega, appendOnesSeq_succ_ge (by omega)]
    rw [infEvalInt_def, infEvalInt_def, hfin]
  have hgold : infEvalInt 0 (fun _ ↦ 1) = phi := by rw [golden_ratio_infEval_witness.1, phi_def]
  rw [cfIter_succ_eq_inv_iterate_gaussMap, hfr, iterate_gaussMap_infEvalInt_zero ha m, hshift,
    hgold, ← tau_inv_eq_phi, inv_inv]

/-- Convergent denominators of `θ = infEvalInt 0 (appendOnesSeq l.reverse)` satisfy
`convDen θ (n + l.length - k) = (X n).natAbs` for all `n ≥ k - 1`. -/
theorem convDen_infEvalInt_appendOnesSeq_eq_fibShiftSeq {U V : ℤ} {k : ℕ} {l : List ℕ}
    (hk : 1 ≤ k) (hl_ne : l ≠ []) (hl1 : ∀ d ∈ l, 1 ≤ d)
    (hX_prev : 1 ≤ fibShiftSeq U V (k - 1)) (hX_cur : 1 ≤ fibShiftSeq U V k)
    (hcq : continuant l = (fibShiftSeq U V k).natAbs)
    (hcp : continuant l.tail = (fibShiftSeq U V (k - 1)).natAbs)
    {n : ℕ} (hn : k - 1 ≤ n) :
    convDen (infEvalInt 0 (appendOnesSeq l.reverse)) (n + l.length - k) =
      (fibShiftSeq U V n).natAbs := by
  set r := l.reverse
  set w := r.length
  set θ := infEvalInt 0 (appendOnesSeq r)
  have hr1 : ∀ d ∈ r, 1 ≤ d := fun d hd ↦ hl1 d (List.mem_reverse.mp hd)
  have hw : 1 ≤ w := List.length_pos_iff.mpr (by simpa [r] using hl_ne)
  have hlen : r.length = l.length := List.length_reverse
  have hcw : convDen θ w = (fibShiftSeq U V k).natAbs := by
    rw [convDen_def, cfDen_eq_continuant]
    have hlist : ((List.range w).map fun j ↦ cfPartQuotNat θ (j + 1)) = r := by
      refine List.ext_getElem (by simp [w]) fun i hi _ ↦ ?_
      have hiw : i < w := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [cfPartQuotNat_infEvalInt_appendOnesSeq hr1 (by omega), appendOnesSeq_succ_lt hiw]
    rw [hlist, ← hcq, continuant_reverse]
  have hcw_prev : convDen θ (w - 1) = (fibShiftSeq U V (k - 1)).natAbs := by
    rcases hl_cases : l with _ | ⟨a, tl⟩
    · exact absurd hl_cases hl_ne
    · have hr_eq : r = tl.reverse ++ [a] := by simp [r, hl_cases]
      have hw_eq : w = tl.length + 1 := by simp [w, hr_eq]
      rw [convDen_def, cfDen_eq_continuant]
      have hlist : ((List.range (w - 1)).map fun j ↦ cfPartQuotNat θ (j + 1)) = tl.reverse := by
        refine List.ext_getElem (by simp [hw_eq]) fun i hi _ ↦ ?_
        have hiw : i < w - 1 := by simpa using hi
        have hitlr : i < tl.reverse.length := by simp; omega
        simp only [List.getElem_map, List.getElem_range]
        rw [cfPartQuotNat_infEvalInt_appendOnesSeq hr1 (by omega),
          appendOnesSeq_succ_lt (by omega)]
        simpa [hr_eq] using List.getElem_append_left hitlr
      rw [hlist, ← hcp, hl_cases, List.tail_cons, continuant_reverse]
  have hX_ge1 : ∀ j : ℕ, 1 ≤ fibShiftSeq U V (k - 1 + j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | m
      · simpa using hX_prev
      · simpa [Nat.sub_add_cancel hk] using hX_cur
      · rw [show k - 1 + (m + 2) = (k - 1 + m) + 2 by omega, fibShiftSeq_add_two]
        have hm1 : 1 ≤ fibShiftSeq U V (k - 1 + m + 1) := by
          simpa [Nat.add_assoc] using ih (m + 1) (by omega)
        have hm0 : 1 ≤ fibShiftSeq U V (k - 1 + m) := ih m (by omega)
        omega
  have hstep : ∀ j : ℕ, convDen θ (w - 1 + j) = (fibShiftSeq U V (k - 1 + j)).natAbs := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | m
      · simpa using hcw_prev
      · simpa [Nat.sub_add_cancel hw, Nat.sub_add_cancel hk] using hcw
      · have hpq1 : cfPartQuotNat θ ((w - 1 + m) + 2) = 1 := by
          rw [show (w - 1 + m) + 2 = (w + m) + 1 by omega,
            cfPartQuotNat_infEvalInt_appendOnesSeq hr1 (by omega),
            appendOnesSeq_succ_ge (by omega)]
        have hp1 : 0 ≤ fibShiftSeq U V (k - 1 + m + 1) := by
          simpa [Nat.add_assoc] using le_trans (by norm_num) (hX_ge1 (m + 1))
        have hp0 : 0 ≤ fibShiftSeq U V (k - 1 + m) := le_trans (by norm_num) (hX_ge1 m)
        rw [show w - 1 + (m + 2) = (w - 1 + m) + 2 by omega, convDen_add_two, hpq1, one_mul,
          show w - 1 + m + 1 = w - 1 + (m + 1) by omega, ih (m + 1) (by omega), ih m (by omega),
          show k - 1 + (m + 2) = (k - 1 + m) + 2 by omega, fibShiftSeq_add_two]
        zify
        rw [show k - 1 + (m + 1) = k - 1 + m + 1 by omega,
          abs_of_nonneg hp1, abs_of_nonneg hp0, abs_of_nonneg (by omega)]
  have hshift := hstep (n - (k - 1))
  have hidx1 : w - 1 + (n - (k - 1)) = n + l.length - k := by rw [← hlen]; omega
  have hidx2 : k - 1 + (n - (k - 1)) = n := by omega
  rwa [hidx1, hidx2] at hshift

end ThetaConstruction

/-! ### Exact Reciprocal Measure Formulas and `τ ± θ ∉ ℤ` -/

section MeasureAsymptotics

/-- Every complete quotient `cfIter tau n` equals `tau`. -/
theorem cfIter_tau (n : ℕ) : cfIter tau n = tau := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfl : ⌊tau⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact one_lt_tau.le,
      by norm_num; exact tau_lt_two⟩
    have hfr : Int.fract tau = phi := by rw [Int.fract, hfl, Int.cast_one, phi_eq_tau_sub_one]
    rw [cfIter_succ, ih, hfr, ← tau_inv_eq_phi, inv_inv]

/-- Every natural partial quotient `cfPartQuotNat tau n` equals `1`. -/
theorem cfPartQuotNat_tau (n : ℕ) : cfPartQuotNat tau n = 1 := by
  have hfl : ⌊tau⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact one_lt_tau.le,
    by norm_num; exact tau_lt_two⟩
  rw [cfPartQuotNat_def, cfPartQuot_def, cfIter_tau, hfl]; rfl

/-- Convergent denominators of `tau` satisfy `convDen tau n = Nat.fib (n + 1)`. -/
theorem convDen_tau (n : ℕ) : convDen tau n = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [cfPartQuotNat_tau]
    · rw [convDen_add_two, cfPartQuotNat_tau, one_mul, ih (k + 1) (by omega), ih k (by omega),
        show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1), add_comm]

/-- Exact reciprocal measure of `tau`: for `1 ≤ n` and `F_n ≤ t < F_{n+1}`,
`(irrationalityMeasure tau t)⁻¹ = τ ^ n`. -/
theorem inv_irrationalityMeasure_tau {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hlo : (Nat.fib n : ℝ) ≤ t) (hhi : t < (Nat.fib (n + 1) : ℝ)) :
    (irrationalityMeasure tau t)⁻¹ = tau ^ n := by
  rcases n with _ | _ | m
  · omega
  · norm_num at hlo hhi; linarith
  · have h1 : (1 : ℝ) ≤ t :=
      le_trans (by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (m + 1))) hlo
    have htau_irr : Irrational tau := tau_def ▸ Real.goldenRatio_irrational
    have hlo' : (convDen tau (m + 1) : ℝ) ≤ t := by rw [convDen_tau]; exact hlo
    have hhi' : t < (convDen tau (m + 2) : ℝ) := by rw [convDen_tau]; exact hhi
    have hconv := inv_irrationalityMeasure_eq_cfIter htau_irr h1 hlo' hhi'
    rw [hconv, cfIter_tau, convDen_tau, convDenPred_succ, convDen_tau]
    have hgold := Real.goldenRatio_mul_fib_succ_add_fib (m + 1)
    rw [← tau_def] at hgold
    linarith

/-- Exact reciprocal measure of `θ = infEvalInt 0 (appendOnesSeq l.reverse)`:
for `n ≥ k` and `X_n ≤ t < X_{n+1}`, `(irrationalityMeasure θ t)⁻¹ = (V + U / τ) * τ ^ n`. -/
theorem inv_irrationalityMeasure_theta {U V : ℤ} {k n : ℕ} {l : List ℕ}
    (hk : 1 ≤ k) (hn : k ≤ n) (hl_ne : l ≠ []) (hl1 : ∀ d ∈ l, 1 ≤ d)
    (hX_all : ∀ j, k - 1 ≤ j → 1 ≤ fibShiftSeq U V j)
    (hcq : continuant l = (fibShiftSeq U V k).natAbs)
    (hcp : continuant l.tail = (fibShiftSeq U V (k - 1)).natAbs)
    {t : ℝ} (hlo : (fibShiftSeq U V n : ℝ) ≤ t) (hhi : t < (fibShiftSeq U V (n + 1) : ℝ)) :
    (irrationalityMeasure (infEvalInt 0 (appendOnesSeq l.reverse)) t)⁻¹ =
      ((V : ℝ) + (U : ℝ) / tau) * tau ^ n := by
  set r := l.reverse
  set θ := infEvalInt 0 (appendOnesSeq r)
  have hr1 : ∀ d ∈ r, 1 ≤ d := fun d hd ↦ hl1 d (List.mem_reverse.mp hd)
  have hθ_irr : Irrational θ := irrational_infEvalInt_appendOnesSeq hr1
  have hden_fn : ∀ j, k - 1 ≤ j → convDen θ (j + l.length - k) = (fibShiftSeq U V j).natAbs :=
    fun j hj ↦ convDen_infEvalInt_appendOnesSeq_eq_fibShiftSeq hk hl_ne hl1
      (hX_all (k - 1) le_rfl) (hX_all k (by omega)) hcq hcp hj
  set m := n + l.length - k
  have hlen_pos : 1 ≤ l.length := List.length_pos_iff.mpr hl_ne
  have hm_ge_r : r.length ≤ m := by rw [List.length_reverse]; omega
  have hm1 : 1 ≤ m := le_trans (by simpa [r] using hlen_pos) hm_ge_r
  have hcast_eq :
      ∀ j, k - 1 ≤ j → ((fibShiftSeq U V j).natAbs : ℝ) = (fibShiftSeq U V j : ℝ) := by
    intro j hj
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_trans (by norm_num) (hX_all j hj))]
  have hlo' : (convDen θ m : ℝ) ≤ t := by
    rw [hden_fn n (by omega), hcast_eq n (by omega)]; exact hlo
  have hhi' : t < (convDen θ (m + 1) : ℝ) := by
    rw [show m + 1 = (n + 1) + l.length - k by omega, hden_fn (n + 1) (by omega),
      hcast_eq (n + 1) (by omega)]
    exact hhi
  have ht1 : 1 ≤ t :=
    (by exact_mod_cast hX_all n (by omega) : (1 : ℝ) ≤ fibShiftSeq U V n).trans hlo
  have hconv := inv_irrationalityMeasure_eq_cfIter hθ_irr ht1 hlo' hhi'
  have hpred : convDenPred θ m = (fibShiftSeq U V (n - 1)).natAbs := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm1
    rw [hm', convDenPred_succ, show m' = (n - 1) + l.length - k by omega]
    exact hden_fn (n - 1) (by omega)
  rw [hconv, cfIter_infEvalInt_appendOnesSeq_eq_tau hr1 hm_ge_r,
    hden_fn n (by omega), hcast_eq n (by omega), hpred, hcast_eq (n - 1) (by omega)]
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (le_trans hk hn)
  rw [hn', show n' + 1 - 1 = n' by omega]
  exact fibShiftSeq_succ_mul_tau_add U V n'

/-- If `(irrationalityMeasure tau t₀)⁻¹ = τ ^ n` and `(irrationalityMeasure θ t₀)⁻¹ = A * τ ^ n`
with `A ≠ 1`, then `τ ± θ ∉ ℤ`. -/
theorem tau_sub_add_ne_intCast_of_measure {θ t₀ A : ℝ} {n : ℕ}
    (htau : (irrationalityMeasure tau t₀)⁻¹ = tau ^ n)
    (htheta : (irrationalityMeasure θ t₀)⁻¹ = A * tau ^ n) (hAne : A ≠ 1) :
    (∀ m : ℤ, tau - θ ≠ m) ∧ (∀ m : ℤ, tau + θ ≠ m) := by
  have hpow : tau ^ n ≠ 0 := (pow_pos tau_pos n).ne'
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have htau_eq : tau = θ + m := by linarith
    have hm_eq := irrationalityMeasure_add_intCast θ m t₀
    rw [← htau_eq] at hm_eq
    have hinv : (irrationalityMeasure tau t₀)⁻¹ = (irrationalityMeasure θ t₀)⁻¹ := by rw [hm_eq]
    rw [htau, htheta] at hinv
    exact hAne (mul_right_cancel₀ hpow (by linarith))
  · have htau_eq : tau = -θ + m := by linarith
    have hm_eq := (irrationalityMeasure_add_intCast (-θ) m t₀).trans (irrationalityMeasure_neg θ t₀)
    rw [← htau_eq] at hm_eq
    have hinv : (irrationalityMeasure tau t₀)⁻¹ = (irrationalityMeasure θ t₀)⁻¹ := by rw [hm_eq]
    rw [htau, htheta] at hinv
    exact hAne (mul_right_cancel₀ hpow (by linarith))

end MeasureAsymptotics

/-! ### Main Theorem: Optimality of Shulga's Constant (``, Part 2) -/

section MainTheorem

private lemma approx_ineq_lower {A ε : ℝ} (hε : 0 < ε) (hA1 : 1 < A)
    (happrox : |A - √tau| < ε / (2 * √5)) :
    A - 1 < (shulgaC + ε / 2) * (A / √5) := by
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hst : (0 : ℝ) < √tau := Real.sqrt_pos.mpr tau_pos
  have h1st : 1 < √tau := by rw [Real.lt_sqrt (by norm_num)]; simpa using one_lt_tau
  have hphi : √phi = (√tau)⁻¹ := by rw [← tau_inv_eq_phi, Real.sqrt_inv]
  have hmul : √5 * (A - √tau) < ε / 2 := by
    calc √5 * (A - √tau) < √5 * (ε / (2 * √5)) :=
          mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt happrox) hs5
      _ = ε / 2 := by field_simp [hs5.ne']
  have hlt : √5 * (A - √tau) < (ε / 2) * A * √tau := by
    calc √5 * (A - √tau) < ε / 2 := hmul
      _ = (ε / 2) * 1 := (mul_one _).symm
      _ < (ε / 2) * (A * √tau) := mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
      _ = (ε / 2) * A * √tau := by ring
  have hnum : 0 < (ε / 2) * A - √5 * (A - √tau) / √tau := by
    rw [sub_pos, div_lt_iff₀ hst]; exact hlt
  have hid : (shulgaC + ε / 2) * (A / √5) - (A - 1) =
      ((ε / 2) * A - √5 * (A - √tau) / √tau) / √5 := by
    rw [shulgaC_def, hphi]
    field_simp [hs5.ne', hst.ne']
    ring
  linarith [div_pos hnum hs5]

private lemma approx_ineq_upper {A ε : ℝ} (hε : 0 < ε)
    (happrox : |A - √tau| < ε / (2 * √5)) :
    tau - A < (shulgaC + ε / 2) * (tau / √5) := by
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hst : (0 : ℝ) < √tau := Real.sqrt_pos.mpr tau_pos
  have hphi : √phi = (√tau)⁻¹ := by rw [← tau_inv_eq_phi, Real.sqrt_inv]
  have hsub : √tau - A < ε / (2 * √5) := by
    rw [abs_sub_comm] at happrox; exact (le_abs_self _).trans_lt happrox
  have hmul : √5 * (√tau - A) < ε / 2 := by
    calc √5 * (√tau - A) < √5 * (ε / (2 * √5)) := mul_lt_mul_of_pos_left hsub hs5
      _ = ε / 2 := by field_simp [hs5.ne']
  have hnum : 0 < (ε / 2) * tau - √5 * (√tau - A) := by
    nlinarith [one_lt_tau]
  have hid : (shulgaC + ε / 2) * (tau / √5) - (tau - A) =
      ((ε / 2) * tau - √5 * (√tau - A)) / √5 := by
    rw [shulgaC_def, hphi]
    have hsq : √tau ^ 2 = tau := Real.sq_sqrt tau_pos.le
    field_simp [hs5.ne', hst.ne']
    linear_combination 2 * √5 * hsq
  linarith [div_pos hnum hs5]

/-- Optimality of Shulga's constant `shulgaC`:
for every `ε > 0`, there exist irrationals `α, β` with `α ± β ∉ ℤ` such that
`|1 / ψ_α(t) - 1 / ψ_β(t)| ≤ (shulgaC + ε) * t` for all sufficiently large `t`. -/
theorem theorem_one_part_two {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, Irrational α ∧ Irrational β ∧
      (∀ k : ℤ, α - β ≠ k) ∧ (∀ k : ℤ, α + β ≠ k) ∧
      ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
        |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| ≤ (shulgaC + ε) * t := by
  have h1st : 1 < √tau := by rw [Real.lt_sqrt (by norm_num)]; simpa using one_lt_tau
  have hstlt : √tau < tau := by rw [Real.sqrt_lt' tau_pos]; nlinarith [one_lt_tau]
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hδ : 0 < min (min (√tau - 1) (tau - √tau)) (ε / (2 * √5)) :=
    lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  obtain ⟨U, V, hUV_cop, hUV_approx⟩ := exists_coprime_int_add_mul_phi_approx hδ
  set A : ℝ := (V : ℝ) + (U : ℝ) / tau
  have hA_d1 : |A - √tau| < √tau - 1 :=
    hUV_approx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hA_d2 : |A - √tau| < tau - √tau :=
    hUV_approx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hA_d3 : |A - √tau| < ε / (2 * √5) := hUV_approx.trans_le (min_le_right _ _)
  have hA1 : 1 < A := by
    have : √tau - A ≤ |A - √tau| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hAtau : A < tau := by have : A - √tau ≤ |A - √tau| := le_abs_self _; linarith
  have hlow' : A - 1 < (shulgaC + ε) * (A / √5) :=
    (approx_ineq_lower hε hA1 hA_d3).trans
      (mul_lt_mul_of_pos_right (by linarith) (div_pos (by linarith) hs5))
  have hupp' : tau - A < (shulgaC + ε) * (tau / √5) :=
    (approx_ineq_upper hε hA_d3).trans
      (mul_lt_mul_of_pos_right (by linarith) (div_pos tau_pos hs5))
  have hev_inter : ∀ᶠ n : ℕ in atTop,
      (Nat.fib n : ℤ) < fibShiftSeq U V n ∧ fibShiftSeq U V n < (Nat.fib (n + 1) : ℤ) := by
    obtain ⟨N, hN⟩ := eventually_fib_lt_fibShiftSeq_lt_fib_succ hA1 hAtau
    exact eventually_atTop.mpr ⟨N, hN⟩
  have hev_b1 : ∀ᶠ n : ℕ in atTop,
      A - 1 < (shulgaC + ε) * ((fibShiftSeq U V n : ℝ) / tau ^ n) :=
    tendsto_const_nhds.eventually_lt
      (tendsto_const_nhds.mul (tendsto_fibShiftSeq_div_tau_pow U V)) hlow'
  have hev_b2 : ∀ᶠ n : ℕ in atTop,
      tau - A < (shulgaC + ε) * ((Nat.fib (n + 1) : ℝ) / tau ^ n) :=
    tendsto_const_nhds.eventually_lt
      (tendsto_const_nhds.mul tendsto_fib_succ_div_tau_pow) hupp'
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_inter.and (hev_b1.and hev_b2))
  set k := max N₁ 2 + 1
  have hk1 : 1 ≤ k := by omega
  have hX_all : ∀ j, k - 1 ≤ j → 1 ≤ fibShiftSeq U V j := fun j hj ↦
    (by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < j) : (1 : ℤ) ≤ Nat.fib j).trans_lt
      (hN₁ j (by omega)).1.1 |>.le
  have hp0 : 0 < (fibShiftSeq U V (k - 1)).natAbs := by have := hX_all (k - 1) le_rfl; omega
  have hpq : (fibShiftSeq U V (k - 1)).natAbs < (fibShiftSeq U V k).natAbs := by
    have h1 := hX_all (k - 1) le_rfl; have h2 := hX_all k (by omega)
    have hlt : fibShiftSeq U V (k - 1) < fibShiftSeq U V k :=
      (hN₁ (k - 1) (by omega)).1.2.trans
        (by simpa [Nat.sub_add_cancel hk1] using (hN₁ k (by omega)).1.1)
    omega
  have hcop : Nat.Coprime (fibShiftSeq U V (k - 1)).natAbs (fibShiftSeq U V k).natAbs := by
    have hic := fibShiftSeq_coprime hUV_cop (k - 1)
    rw [Nat.sub_add_cancel hk1] at hic
    exact Int.isCoprime_iff_gcd_eq_one.mp hic
  obtain ⟨l, hl_ne, hl1, hcq, hcp⟩ := exists_continuant_eq_pair hp0 hpq hcop
  set r := l.reverse
  set θ := infEvalInt 0 (appendOnesSeq r)
  have hr1 : ∀ d ∈ r, 1 ≤ d := fun d hd ↦ hl1 d (List.mem_reverse.mp hd)
  have htau_irr : Irrational tau := tau_def ▸ Real.goldenRatio_irrational
  have hθ_irr : Irrational θ := irrational_infEvalInt_appendOnesSeq hr1
  have hθ_k := inv_irrationalityMeasure_theta hk1 le_rfl hl_ne hl1 hX_all hcq hcp
    (t := (fibShiftSeq U V k : ℝ)) le_rfl (by
      exact_mod_cast (hN₁ k (by omega)).1.2.trans (hN₁ (k + 1) (by omega)).1.1)
  have htau_k : (irrationalityMeasure tau (fibShiftSeq U V k : ℝ))⁻¹ = tau ^ k :=
    inv_irrationalityMeasure_tau hk1 (by exact_mod_cast (hN₁ k (by omega)).1.1.le)
      (by exact_mod_cast (hN₁ k (by omega)).1.2)
  obtain ⟨hsub_ne, hadd_ne⟩ := tau_sub_add_ne_intCast_of_measure htau_k hθ_k hA1.ne'
  refine ⟨tau, θ, htau_irr, hθ_irr, hsub_ne, hadd_ne, (fibShiftSeq U V k : ℝ),
    by exact_mod_cast hX_all k (by omega), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (by exact_mod_cast hX_all k (by omega) : (1 : ℝ) ≤ fibShiftSeq U V k).trans ht
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_convDen_interval hθ_irr ht1
  have hden_fn : ∀ j, k - 1 ≤ j → convDen θ (j + l.length - k) = (fibShiftSeq U V j).natAbs :=
    fun j hj ↦ convDen_infEvalInt_appendOnesSeq_eq_fibShiftSeq hk1 hl_ne hl1
      (hX_all (k - 1) le_rfl) (hX_all k (by omega)) hcq hcp hj
  have hlen_pos : 1 ≤ l.length := List.length_pos_iff.mpr hl_ne
  have hcast_eq : ∀ j, k - 1 ≤ j → ((fibShiftSeq U V j).natAbs : ℝ) = (fibShiftSeq U V j : ℝ) := by
    intro j hj
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_trans (by norm_num) (hX_all j hj))]
  have h_le_m : l.length ≤ m := by
    by_contra hlt
    have hmon : (convDen θ (m + 1) : ℝ) ≤ (convDen θ (k + l.length - k) : ℝ) := by
      exact_mod_cast convDen_mono hθ_irr (by omega : m + 1 ≤ k + l.length - k)
    rw [hden_fn k (by omega), hcast_eq k (by omega)] at hmon
    linarith
  set n := m + k - l.length
  have hkn : k ≤ n := by omega
  have hn_N1 : N₁ ≤ n := by omega
  have hXn_lo : (fibShiftSeq U V n : ℝ) ≤ t := by
    rwa [← hcast_eq n (by omega), ← hden_fn n (by omega), show n + l.length - k = m by omega]
  have hXn_hi : t < (fibShiftSeq U V (n + 1) : ℝ) := by
    rwa [← hcast_eq (n + 1) (by omega), ← hden_fn (n + 1) (by omega),
      show (n + 1) + l.length - k = m + 1 by omega]
  have hθ_t := inv_irrationalityMeasure_theta hk1 hkn hl_ne hl1 hX_all hcq hcp hXn_lo hXn_hi
  have hpow : 0 < tau ^ n := pow_pos tau_pos n
  have hCpos : 0 ≤ shulgaC + ε := by linarith [shulgaC_pos]
  rcases lt_or_ge t (Nat.fib (n + 1) : ℝ) with hlt_fib | hge_fib
  · have hFn_lo : (Nat.fib n : ℝ) ≤ t :=
      (by exact_mod_cast (hN₁ n hn_N1).1.1.le : (Nat.fib n : ℝ) ≤ fibShiftSeq U V n).trans hXn_lo
    rw [inv_irrationalityMeasure_tau (by omega : 1 ≤ n) hFn_lo hlt_fib, hθ_t,
      show tau ^ n - A * tau ^ n = -((A - 1) * tau ^ n) by ring, abs_neg,
      abs_of_pos (mul_pos (by linarith) hpow)]
    have hb : A - 1 < (shulgaC + ε) * (fibShiftSeq U V n : ℝ) / tau ^ n := by
      simpa [mul_div_assoc] using (hN₁ n hn_N1).2.1
    exact ((lt_div_iff₀ hpow).mp hb).le.trans (mul_le_mul_of_nonneg_left hXn_lo hCpos)
  · have hXn1_lt : (fibShiftSeq U V (n + 1) : ℝ) < (Nat.fib (n + 2) : ℝ) := by
      exact_mod_cast (hN₁ (n + 1) (by omega)).1.2
    rw [inv_irrationalityMeasure_tau (by omega : 1 ≤ n + 1) hge_fib (hXn_hi.trans hXn1_lt), hθ_t,
      pow_succ', show tau * tau ^ n - A * tau ^ n = (tau - A) * tau ^ n by ring,
      abs_of_pos (mul_pos (by linarith) hpow)]
    have hb : tau - A < (shulgaC + ε) * (Nat.fib (n + 1) : ℝ) / tau ^ n := by
      simpa [mul_div_assoc] using (hN₁ n hn_N1).2.2
    exact ((lt_div_iff₀ hpow).mp hb).le.trans (mul_le_mul_of_nonneg_left hge_fib hCpos)

end MainTheorem

end Papers.arxiv_2104_03405
