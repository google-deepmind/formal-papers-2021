module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragos Ghioca, Alina Ostafe, Sina Saleh,
   and Igor E. Shparlinski, "On sparsity of representations of polynomials as linear
   combinations of exponential functions", arXiv:2102.01949v1, https://arxiv.org/abs/2102.01949
   (Journal of the London Mathematical Society, 2022, https://doi.org/10.1112/jlms.12554).
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.MulChar.DiagonalCharacterSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Character Sum Bounds with Diagonal Forms and Exponential Functions

This module formalizes Section 4 of Ghioca, Ostafe, Saleh, and Shparlinski, arXiv:2102.01949v1:
complete diagonal character sums over finite fields, the Chinese Remainder Theorem product
formula for mixed Jacobi-exponential sums, complete mixed Legendre/Jacobi-exponential sum
bounds, and the completing-method bound for incomplete multidimensional Jacobi sums with
exponential arguments. Appendix A is formalized in `Papers.arxiv_2102_01949.ExpCongruences`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_01949`:

- `eExp`, `eExp_def`, `eExp_zero`, `eExp_add`, `eExp_int`, `norm_eExp`, `eExp_sub_eq_of_int`,
  `eExp_div_eq_of_modEq`, `sum_eExp_range`:
  the additive exponential $\mathbf{e}(t) = \exp(2\pi i t)$, its basic properties, and discrete
  orthogonality.
- `multOrder`, `multOrder_def`, `multOrder_pos_of_coprime`, `pow_multOrder_modEq`,
  `pow_modEq_of_modEq_multOrder`, `multOrder_dvd_totient`, `multOrder_mul_eq_lcm`,
  `multOrder_mul_of_coprime`, `multOrder_pow_eq_div_gcd`:
  the multiplicative order $\tau_q(g)$ of an integer $g$ modulo $q$ and its basic API.
- `norm_sum_quadChar_diagonal_pure_le`:
  Weil-type bound for pure diagonal quadratic character sums over finite fields.
- `norm_sum_quadChar_diagonal_twist_le`:
  Weil-type bound for twisted diagonal multiplicative character sums over finite fields.
- `exists_crt_split`, `sum_jacobi_exp_mul_eq_mul`:
  Chinese Remainder Theorem factorization of complete mixed Jacobi-exponential sums modulo the
  product of two distinct primes.
- `norm_sum_legendre_exp_sharp_le`, `norm_sum_legendre_exp_le`, `norm_sum_legendre_exp_zero_le`:
  bounds for complete mixed Legendre-exponential sums modulo an odd prime.
- `norm_sum_jacobi_exp_sharp_le`, `norm_sum_jacobi_exp_le`, `norm_sum_jacobi_exp_zero_le`:
  bounds for complete mixed Jacobi-exponential sums modulo the product of two distinct odd primes.
- `norm_sum_jacobi_incomplete_le`:
  completing-method bound for incomplete multidimensional Jacobi-symbol sums with exponential
  arguments modulo the product of two distinct odd primes.

## Source correspondence

`main.tex` (arXiv:2102.01949v1):
- Lemma 4.1: `norm_sum_quadChar_diagonal_pure_le`.
- Lemma 4.2: `norm_sum_quadChar_diagonal_twist_le`.
- Lemma 4.3: `exists_crt_split`, `sum_jacobi_exp_mul_eq_mul`.
- Lemma 4.4: `norm_sum_legendre_exp_sharp_le`, `norm_sum_legendre_exp_le`,
  `norm_sum_legendre_exp_zero_le`.
- Corollary 4.5: `norm_sum_jacobi_exp_sharp_le`, `norm_sum_jacobi_exp_le`,
  `norm_sum_jacobi_exp_zero_le`.
- Lemma 4.6: `norm_sum_jacobi_incomplete_le`.

## Formalization Notes

- In Lemma 4.4, Corollary 4.5, and Lemma 4.6, the parity assumption
  $\gcd(\tau_\ell(\vartheta), 2) = 1$ (resp. $\gcd(\tau_\ell(\vartheta) \tau_r(\vartheta), 2) = 1$)
  is unnecessary when bounding via multivariate Jacobi sums: the sharper bound
  $t_\ell \ell^{(m-1)/2}$ (resp. $t (\ell r)^{(m-1)/2}$) holds unconditionally for all
  $b_1, \dots, b_m \in \mathbb{Z}$ with explicit constant $1$, and Lemma 4.6 holds with explicit
  absolute constant $1$.
-/

public section

namespace Papers.arxiv_2102_01949

open Finset

/-! ### Additive exponential `eExp` and multiplicative order `multOrder` -/

section BasicDefs

/-- The standard additive exponential $\mathbf{e}(t) = \exp(2\pi i t)$ for $t \in \mathbb{R}$. -/
noncomputable def eExp (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Unfolding lemma for `eExp`. -/
theorem eExp_def (t : ℝ) : eExp t = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by rfl

@[simp, grind =] theorem eExp_zero : eExp 0 = 1 := by simp [eExp_def]
@[simp, grind =] theorem eExp_add (s t : ℝ) : eExp (s + t) = eExp s * eExp t := by
  simp only [eExp_def, Complex.ofReal_add, mul_add, Complex.exp_add]
@[simp, grind =] theorem eExp_neg (t : ℝ) : eExp (-t) = (eExp t)⁻¹ := by
  simp only [eExp_def, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
@[simp, grind =] theorem eExp_sub (s t : ℝ) : eExp (s - t) = eExp s / eExp t := by
  rw [sub_eq_add_neg, eExp_add, eExp_neg, div_eq_mul_inv]
@[simp, grind =] theorem eExp_int (n : ℤ) : eExp (n : ℝ) = 1 := by
  rw [eExp_def, Complex.ofReal_intCast,
    show (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
@[simp, grind =] theorem eExp_nat (n : ℕ) : eExp (n : ℝ) = 1 := by simpa using eExp_int (n : ℤ)
@[simp, grind =] theorem eExp_one : eExp 1 = 1 := by simpa using eExp_int 1
@[simp, grind =] theorem norm_eExp (t : ℝ) : ‖eExp t‖ = 1 := by
  rw [eExp_def, show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
    ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
@[simp, grind =] theorem star_eExp (t : ℝ) : star (eExp t) = eExp (-t) := by
  rw [eExp_def, eExp_def, RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

/-- Two real arguments differing by an integer have the same `eExp` value. -/
theorem eExp_sub_eq_of_int {s t : ℝ} (h : ∃ n : ℤ, s - t = (n : ℝ)) : eExp s = eExp t := by
  obtain ⟨n, hn⟩ := h; rw [show s = t + (n : ℝ) by linarith, eExp_add, eExp_int, mul_one]

/-- Integer congruence modulo `N` implies equality of `eExp (· / N)`. -/
theorem eExp_div_eq_of_modEq {a b : ℤ} {N : ℕ} (hN : 0 < N) (h : a ≡ b [ZMOD (N : ℤ)]) :
    eExp ((a : ℝ) / (N : ℝ)) = eExp ((b : ℝ) / (N : ℝ)) := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  refine eExp_sub_eq_of_int ⟨k, ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← sub_div, show (a : ℝ) - (b : ℝ) = (N : ℝ) * (k : ℝ) by exact_mod_cast hk,
    mul_div_cancel_left₀ _ hN0]

@[simp, grind =] theorem eExp_nat_mul (n : ℕ) (t : ℝ) : eExp ((n : ℝ) * t) = (eExp t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, eExp_add, ih, pow_succ]
@[simp, grind =] theorem eExp_int_mul (n : ℤ) (t : ℝ) : eExp ((n : ℝ) * t) = (eExp t) ^ n := by
  cases n with
  | ofNat _ => simp
  | negSucc _ => rw [Int.cast_negSucc, neg_mul, eExp_neg, eExp_nat_mul, zpow_negSucc]

/-- Product of additive exponentials with a common denominator equals the exponential of the sum. -/
theorem prod_eExp_div {ι : Type*} (s : Finset ι) (f : ι → ℝ) (D : ℝ) :
    ∏ i ∈ s, eExp (f i / D) = eExp ((∑ i ∈ s, f i) / D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, add_div, eExp_add, ih]

/-- Discrete orthogonality of `eExp` on `Finset.range N`: for `N > 0` and `u : ℤ`,
`∑ b ∈ range N, eExp (b * u / N) = if (N : ℤ) ∣ u then N else 0`. -/
theorem sum_eExp_range {N : ℕ} (hN : 0 < N) (u : ℤ) :
    ∑ b ∈ Finset.range N, eExp (((b : ℤ) * u : ℤ) / (N : ℝ)) =
      if (N : ℤ) ∣ u then (N : ℂ) else 0 := by
  have hterm : ∀ b : ℕ, eExp (((b : ℤ) * u : ℤ) / (N : ℝ)) =
      (eExp ((u : ℝ) / (N : ℝ))) ^ b := fun b ↦ by rw [← eExp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  by_cases hdvd : (N : ℤ) ∣ u
  · rw [ite_eq_left hdvd]; obtain ⟨k, rfl⟩ := hdvd
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h1 : eExp ((((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ)) = 1 := by
      rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hN0, eExp_int]
    rw [h1]; simp
  · rw [ite_eq_right hdvd]
    have hne : eExp ((u : ℝ) / (N : ℝ)) ≠ 1 := fun h1 ↦ by
      rw [eExp_def, Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdivR : (u : ℝ) / (N : ℝ) = (k : ℝ) := by
        exact_mod_cast (mul_left_cancel₀ hpi (by linear_combination hk) :
          (((u : ℝ) / (N : ℝ) : ℝ) : ℂ) = (k : ℂ))
      rw [div_eq_iff (Nat.cast_ne_zero.mpr hN.ne'), mul_comm] at hdivR
      exact hdvd ⟨k, by exact_mod_cast hdivR⟩
    have hpow : (eExp ((u : ℝ) / (N : ℝ))) ^ N = 1 := by
      rw [← eExp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'), eExp_int]
    have hgeom := geom_sum_mul (eExp ((u : ℝ) / (N : ℝ))) N
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- Multiplicative order $\tau_q(g)$ of an integer $g$ modulo a natural number $q$, defined as
the group-theoretic order of $(g : \mathrm{ZMod}\ q)$. -/
noncomputable def multOrder (q : ℕ) (g : ℤ) : ℕ := orderOf (g : ZMod q)

/-- Unfolding lemma for `multOrder`. -/
theorem multOrder_def (q : ℕ) (g : ℤ) : multOrder q g = orderOf (g : ZMod q) := by rfl

/-- An integer coprime to `q` casts to a unit in `ZMod q`. -/
theorem isUnit_zmod_intCast_of_coprime {q : ℕ} {g : ℤ} (h : Nat.Coprime q g.natAbs) :
    IsUnit (g : ZMod q) := by
  have hu : IsUnit ((g.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime g.natAbs q).mpr h.symm
  rcases Int.natAbs_eq g with hg | hg
  · rwa [show (g : ZMod q) = ((g.natAbs : ℕ) : ZMod q) by
      conv_lhs => rw [hg]; rw [Int.cast_natCast]]
  · rw [show (g : ZMod q) = -((g.natAbs : ℕ) : ZMod q) by
      conv_lhs => rw [hg]; rw [Int.cast_neg, Int.cast_natCast]]
    exact hu.neg

/-- If `q ≥ 1` and `Nat.Coprime q g.natAbs`, then `multOrder q g` is strictly positive. -/
theorem multOrder_pos_of_coprime {q : ℕ} (hq : 0 < q) {g : ℤ} (h : Nat.Coprime q g.natAbs) :
    0 < multOrder q g := by
  have _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_zmod_intCast_of_coprime h
  rw [multOrder_def, ← hu, orderOf_units]; exact orderOf_pos u

/-- `g ^ multOrder q g ≡ 1 [ZMOD q]`. -/
theorem pow_multOrder_modEq {q : ℕ} {g : ℤ} : g ^ multOrder q g ≡ 1 [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, multOrder_def]
  exact pow_orderOf_eq_one (g : ZMod q)

/-- `g ^ a ≡ g ^ b [ZMOD q]` whenever `a ≡ b [MOD multOrder q g]`. -/
theorem pow_modEq_of_modEq_multOrder {q : ℕ} {g : ℤ} {a b : ℕ}
    (h : a ≡ b [MOD multOrder q g]) : g ^ a ≡ g ^ b [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_pow]
  rw [multOrder_def] at h
  rw [← pow_mod_orderOf (g : ZMod q) a, ← pow_mod_orderOf (g : ZMod q) b, h]

/-- `multOrder q g` divides Euler's totient `Nat.totient q` when `0 < q` and
`Nat.Coprime q g.natAbs`. -/
theorem multOrder_dvd_totient {q : ℕ} (hq : 0 < q) {g : ℤ} (h : Nat.Coprime q g.natAbs) :
    multOrder q g ∣ Nat.totient q := by
  have _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_zmod_intCast_of_coprime h
  rw [multOrder_def, ← hu, orderOf_units, ← ZMod.card_units_eq_totient q]; exact orderOf_dvd_card

/-- For coprime moduli `q₁, q₂`, `multOrder (q₁ * q₂) g = lcm (multOrder q₁ g) (multOrder q₂ g)`. -/
theorem multOrder_mul_eq_lcm {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (g : ℤ) :
    multOrder (q₁ * q₂) g = Nat.lcm (multOrder q₁ g) (multOrder q₂ g) := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [multOrder_def, orderOf_dvd_iff_pow_eq_one, ← Int.cast_pow, ← Int.cast_one,
      ZMod.intCast_eq_intCast_iff, Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul]
    · refine ⟨?_, ?_⟩ <;> rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one,
        ← orderOf_dvd_iff_pow_eq_one]
      · exact Nat.dvd_lcm_left _ _
      · exact Nat.dvd_lcm_right _ _
    · exact_mod_cast hcop
  · refine Nat.lcm_dvd ?_ ?_
    · rw [multOrder_def, orderOf_dvd_iff_pow_eq_one, ← Int.cast_pow, ← Int.cast_one,
        ZMod.intCast_eq_intCast_iff]
      exact pow_multOrder_modEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right q₁ q₂))
    · rw [multOrder_def, orderOf_dvd_iff_pow_eq_one, ← Int.cast_pow, ← Int.cast_one,
        ZMod.intCast_eq_intCast_iff]
      exact pow_multOrder_modEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left q₂ q₁))

/-- For coprime moduli `q₁, q₂` with coprime orders `multOrder q₁ g` and `multOrder q₂ g`,
`multOrder (q₁ * q₂) g = multOrder q₁ g * multOrder q₂ g`. -/
theorem multOrder_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) {g : ℤ}
    (hord : Nat.Coprime (multOrder q₁ g) (multOrder q₂ g)) :
    multOrder (q₁ * q₂) g = multOrder q₁ g * multOrder q₂ g := by
  rw [multOrder_mul_eq_lcm hcop g, hord.lcm_eq_mul]

/-- Order of a power: `multOrder q (g ^ n) = multOrder q g / gcd (multOrder q g) n`. -/
theorem multOrder_pow_eq_div_gcd {q : ℕ} (hq : 0 < q) {g : ℤ} (h : Nat.Coprime q g.natAbs)
    (n : ℕ) : multOrder q (g ^ n) = multOrder q g / Nat.gcd (multOrder q g) n := by
  have _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_zmod_intCast_of_coprime h
  have hpow : ((g ^ n : ℤ) : ZMod q) = ((u ^ n : (ZMod q)ˣ) : ZMod q) := by
    rw [Int.cast_pow, ← hu, Units.val_pow_eq_pow_val]
  rw [multOrder_def, multOrder_def, hpow, ← hu, orderOf_units, orderOf_units, orderOf_pow]

/-- Two elements of `Finset.Icc 1 n` congruent modulo `n` are equal. -/
theorem eq_of_mem_Icc_of_modEq {n a b : ℕ} (ha : a ∈ Finset.Icc 1 n)
    (hb : b ∈ Finset.Icc 1 n) (h : a ≡ b [MOD n]) : a = b := by
  have ha' := mem_Icc.mp ha; have hb' := mem_Icc.mp hb
  have hsub : a - 1 ≡ b - 1 [MOD n] := by
    rw [Nat.modEq_iff_dvd] at h ⊢
    rwa [show ((b - 1 : ℕ) : ℤ) - ((a - 1 : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) by omega]
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub; omega

/-- Finite-sum congruence for `Int.ModEq`. -/
theorem intModEq_sum {ι : Type*} (s : Finset ι) {n : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Coprimality with `(∏ i, a i) * θ` splits into coordinatewise coprimality with each `a i` and
with `θ`. -/
theorem coprime_of_coprime_prod_mul {q m : ℕ} {a : Fin m → ℤ} {θ : ℤ}
    (h : Nat.Coprime q ((∏ i, a i) * θ).natAbs) :
    (∀ i, Nat.Coprime q (a i).natAbs) ∧ Nat.Coprime q θ.natAbs := by
  rw [Int.natAbs_mul, Nat.coprime_mul_iff_right] at h
  exact ⟨fun i ↦ h.1.coprime_dvd_right
    (Int.natAbs_dvd_natAbs.mpr (Finset.dvd_prod_of_mem a (mem_univ i))), h.2⟩

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty] at h; exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2; exact ⟨i, mem_insert_of_mem hi, hid⟩

end BasicDefs

/-! ### Section 4.1: Complete character sums with diagonal forms over finite fields -/

section DiagonalSums

/-- Pure diagonal quadratic character sum bound over a finite field (Lemma 4.1):
for `m ≥ 1`, even `d ≥ 2`, nonzero coefficients `a i`, and nontrivial quadratic character `η`,
`‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d)‖ ≤ d ^ (m - 1) * (|F| - 1) * |F| ^ ((m - 1) / 2)`.
Strictly generalizes the source lemma by omitting the redundant hypotheses `Odd |F|` and
`gcd(d, |F|) = 1`. -/
theorem norm_sum_quadChar_diagonal_pure_le {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) (heven : Even d)
    {a : Fin m → F} (ha : ∀ i, a i ≠ 0)
    {η : MulChar F ℂ} (hη_quad : η.IsQuadratic) (hη_ne : η ≠ 1) :
    ‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d)‖ ≤
      (d : ℝ) ^ (m - 1) * (Fintype.card F - 1 : ℝ) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  refine MulChar.norm_sum_diagonal_of_pow_eq_one_le hη_ne hm hd (fun x hx ↦ ?_) ha
  obtain ⟨k, rfl⟩ := heven
  rw [← two_mul, mul_comm, pow_mul, map_pow, ← MulChar.pow_apply' η two_ne_zero,
    hη_quad.sq_eq_one, MulChar.one_apply (pow_ne_zero k hx).isUnit]

/-- Twisted diagonal character sum bound over a finite field (Lemma 4.2): for `m ≥ 1`,
`d ≥ 2`, nonzero coefficients `a i`, any nontrivial multiplicative character `η ≠ 1`, and
arbitrary multiplicative characters `χ i` (including the case where some or all `χ i` are
principal), `‖∑ x, η (∑ i, a i * (x i) ^ d) * ∏ i, χ i (x i)‖ ≤ d ^ m * |F| ^ ((m + 1) / 2)`.
Strictly generalizes the source lemma to arbitrary nontrivial `η` without assuming `η.IsQuadratic`,
`Odd |F|`, or `gcd(d, |F|) = 1`. -/
theorem norm_sum_quadChar_diagonal_twist_le {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    {a : Fin m → F} (ha : ∀ i, a i ≠ 0)
    {η : MulChar F ℂ} (hη_ne : η ≠ 1) (χ : Fin m → MulChar F ℂ) :
    ‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d) * ∏ i, χ i (x i)‖ ≤
      (d : ℝ) ^ m * (Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) := by
  refine (MulChar.norm_sum_diagonal_mul_prod_le_pow hη_ne hm (by omega) ha χ).trans ?_
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt Fintype.one_lt_card
  have hpow_d : (d : ℝ) ^ (m - 1) ≤ (d : ℝ) ^ m := by
    have hmul : (d : ℝ) ^ (m - 1) * 1 ≤ (d : ℝ) ^ (m - 1) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
    rwa [mul_one, ← pow_succ, Nat.sub_add_cancel hm] at hmul
  have hrpow : (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) =
      (Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) := by
    rw [show (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) =
      (Fintype.card F : ℝ) ^ (1 : ℝ) * (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) by
        rw [Real.rpow_one], ← Real.rpow_add hq_pos]
    congr 1; ring
  calc (d : ℝ) ^ (m - 1) * (Fintype.card F - 1 : ℝ) * (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2)
    _ ≤ (d : ℝ) ^ m * (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
          have : (0 : ℝ) ≤ (Fintype.card F - 1 : ℝ) := by linarith
          gcongr; linarith
    _ = (d : ℝ) ^ m * (Fintype.card F : ℝ) ^ (((m : ℝ) + 1) / 2) := by rw [mul_assoc, hrpow]

end DiagonalSums

/-! ### Section 4.2: Complete character sums modulo a prime and product of two primes -/

section ProductFormulaAndCompleteSums

/-- Existence of the Chinese Remainder Theorem split
`b_l i * t_r + b_r i * t_l ≡ b i [ZMOD t_l * t_r]` with `0 ≤ b_l i < t_l` and `0 ≤ b_r i < t_r`
whenever `t_l, t_r` are positive and coprime. -/
theorem exists_crt_split {m t_l t_r : ℕ} (htl : 0 < t_l) (htr : 0 < t_r)
    (hcop : Nat.Coprime t_l t_r) (b : Fin m → ℤ) :
    ∃ (b_l b_r : Fin m → ℤ),
      (∀ i, 0 ≤ b_l i ∧ b_l i < t_l) ∧ (∀ i, 0 ≤ b_r i ∧ b_r i < t_r) ∧
      ∀ i, b_l i * (t_r : ℤ) + b_r i * (t_l : ℤ) ≡ b i [ZMOD ((t_l * t_r : ℕ) : ℤ)] := by
  have hbez : (1 : ℤ) = (t_l : ℤ) * Nat.gcdA t_l t_r + (t_r : ℤ) * Nat.gcdB t_l t_r := by
    have := Nat.gcd_eq_gcd_ab t_l t_r; rwa [hcop.gcd_eq_one, Nat.cast_one] at this
  refine ⟨fun i ↦ (b i * Nat.gcdB t_l t_r) % (t_l : ℤ),
    fun i ↦ (b i * Nat.gcdA t_l t_r) % (t_r : ℤ),
    fun i ↦ ⟨Int.emod_nonneg _ (Int.natCast_ne_zero.mpr htl.ne'),
      Int.emod_lt_of_pos _ (Int.natCast_pos.mpr htl)⟩,
    fun i ↦ ⟨Int.emod_nonneg _ (Int.natCast_ne_zero.mpr htr.ne'),
      Int.emod_lt_of_pos _ (Int.natCast_pos.mpr htr)⟩, fun i ↦ ?_⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨q₁, hq₁⟩ := (Int.mod_modEq (b i * Nat.gcdB t_l t_r) (t_l : ℤ)).symm.dvd
  obtain ⟨q₂, hq₂⟩ := (Int.mod_modEq (b i * Nat.gcdA t_l t_r) (t_r : ℤ)).symm.dvd
  refine ⟨-(q₁ + q₂), ?_⟩
  have hcomb : b i = b i * ((t_l : ℤ) * Nat.gcdA t_l t_r + (t_r : ℤ) * Nat.gcdB t_l t_r) := by
    rw [← hbez, mul_one]
  push_cast; linear_combination hcomb - (t_r : ℤ) * hq₁ - (t_l : ℤ) * hq₂

/-- Direct CRT projection bijection `Icc 1 t ≃ Icc 1 t_l × Icc 1 t_r` preserving residues modulo
`t_l` and `t_r`. -/
private noncomputable def crtProjEquiv {t_l t_r t : ℕ} (htl : 0 < t_l) (htr : 0 < t_r)
    (hcop : Nat.Coprime t_l t_r) (ht_eq : t = t_l * t_r) :
    Finset.Icc 1 t ≃ (Finset.Icc 1 t_l × Finset.Icc 1 t_r) := by
  let f : Finset.Icc 1 t → Finset.Icc 1 t_l × Finset.Icc 1 t_r := fun k ↦
    (⟨(k.1 - 1) % t_l + 1, mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ htl)⟩⟩,
     ⟨(k.1 - 1) % t_r + 1, mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ htr)⟩⟩)
  have hf_mod_l : ∀ k, (f k).1.1 ≡ k.1 [MOD t_l] := fun k ↦ by
    have h1 := (mem_Icc.mp k.2).1
    have h := (Nat.mod_modEq (k.1 - 1) t_l).add_right 1
    rwa [Nat.sub_add_cancel h1] at h
  have hf_mod_r : ∀ k, (f k).2.1 ≡ k.1 [MOD t_r] := fun k ↦ by
    have h1 := (mem_Icc.mp k.2).1
    have h := (Nat.mod_modEq (k.1 - 1) t_r).add_right 1
    rwa [Nat.sub_add_cancel h1] at h
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have hl : k₁.1 ≡ k₂.1 [MOD t_l] :=
      (hf_mod_l k₁).symm.trans ((congrArg (fun p ↦ p.1.1) h ▸ rfl :
        (f k₁).1.1 ≡ (f k₂).1.1 [MOD t_l]).trans (hf_mod_l k₂))
    have hr : k₁.1 ≡ k₂.1 [MOD t_r] :=
      (hf_mod_r k₁).symm.trans ((congrArg (fun p ↦ p.2.1) h ▸ rfl :
        (f k₁).2.1 ≡ (f k₂).2.1 [MOD t_r]).trans (hf_mod_r k₂))
    have hmul : k₁.1 ≡ k₂.1 [MOD t_l * t_r] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hl, hr⟩
    have hmul' : k₁.1 ≡ k₂.1 [MOD t] := ht_eq.symm ▸ hmul
    exact Subtype.ext (eq_of_mem_Icc_of_modEq k₁.2 k₂.2 hmul')
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simp [ht_eq, Fintype.card_coe, Nat.card_Icc]⟩)

/-- Product formula for complete mixed Jacobi-exponential sums modulo `l * r`
(Lemma 4.3): for distinct primes `l, r`, coprime to `θ` with coprime multiplicative
orders `t_l = multOrder l θ`, `t_r = multOrder r θ`, and `t = multOrder (l * r) θ`, and CRT
parameters `b_l, b_r` satisfying `b_l i * t_r + b_r i * t_l ≡ b i [ZMOD t]`, the complete sum
modulo `l * r` factors as the product of the complete sums modulo `l` and modulo `r`. -/
theorem sum_jacobi_exp_mul_eq_mul {m : ℕ} (a b b_l b_r : Fin m → ℤ) {θ : ℤ}
    {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hlr : l ≠ r)
    (hcop_lr : Nat.Coprime (l * r) θ.natAbs)
    (hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ))
    (hb : ∀ i, b_l i * (multOrder r θ : ℤ) + b_r i * (multOrder l θ : ℤ) ≡
      b i [ZMOD (multOrder (l * r) θ : ℤ)]) :
    ∑ k : Fin m → Finset.Icc 1 (multOrder (l * r) θ),
        (jacobiSym (∑ i, a i * θ ^ (k i : ℕ)) (l * r) : ℂ) *
          eExp ((∑ i, b i * (k i : ℕ) : ℤ) / (multOrder (l * r) θ : ℝ)) =
      (∑ x : Fin m → Finset.Icc 1 (multOrder l θ),
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ) *
          eExp ((∑ i, b_l i * (x i : ℕ) : ℤ) / (multOrder l θ : ℝ))) *
      (∑ y : Fin m → Finset.Icc 1 (multOrder r θ),
        (jacobiSym (∑ i, a i * θ ^ (y i : ℕ)) r : ℂ) *
          eExp ((∑ i, b_r i * (y i : ℕ) : ℤ) / (multOrder r θ : ℝ))) := by
  set t_l := multOrder l θ
  set t_r := multOrder r θ
  set t := multOrder (l * r) θ
  have htl : 0 < t_l := multOrder_pos_of_coprime hl.pos (Nat.coprime_mul_iff_left.mp hcop_lr).1
  have htr : 0 < t_r := multOrder_pos_of_coprime hr.pos (Nat.coprime_mul_iff_left.mp hcop_lr).2
  have ht_eq : t = t_l * t_r :=
    multOrder_mul_of_coprime ((Nat.coprime_primes hl hr).mpr hlr) hcop_t
  have ht_pos : 0 < t := ht_eq ▸ Nat.mul_pos htl htr
  let eCoord := crtProjEquiv htl htr hcop_t ht_eq
  let ePi : (Fin m → Finset.Icc 1 t) ≃
      ((Fin m → Finset.Icc 1 t_l) × (Fin m → Finset.Icc 1 t_r)) :=
    (Equiv.arrowCongr (Equiv.refl _) eCoord).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let g_prod : (Fin m → Finset.Icc 1 t_l) × (Fin m → Finset.Icc 1 t_r) → ℂ := fun p ↦
    ((jacobiSym (∑ i, a i * θ ^ (p.1 i : ℕ)) l : ℂ) *
        eExp ((∑ i, b_l i * (p.1 i : ℕ) : ℤ) / (t_l : ℝ))) *
    ((jacobiSym (∑ i, a i * θ ^ (p.2 i : ℕ)) r : ℂ) *
        eExp ((∑ i, b_r i * (p.2 i : ℕ) : ℤ) / (t_r : ℝ)))
  have hrhs_eq :
      (∑ x : Fin m → Finset.Icc 1 t_l,
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ) *
          eExp ((∑ i, b_l i * (x i : ℕ) : ℤ) / (t_l : ℝ))) *
      (∑ y : Fin m → Finset.Icc 1 t_r,
        (jacobiSym (∑ i, a i * θ ^ (y i : ℕ)) r : ℂ) *
          eExp ((∑ i, b_r i * (y i : ℕ) : ℤ) / (t_r : ℝ))) =
      ∑ k : Fin m → Finset.Icc 1 t, g_prod (ePi k) := by
    rw [sum_mul_sum, ← Fintype.sum_prod_type g_prod, ← ePi.sum_comp]
  rw [hrhs_eq]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmod_l : ∀ i, ((ePi k).1 i : ℕ) ≡ (k i : ℕ) [MOD t_l] := fun i ↦ by
    have h1 := (mem_Icc.mp (k i).2).1
    have h := (Nat.mod_modEq ((k i : ℕ) - 1) t_l).add_right 1
    rwa [Nat.sub_add_cancel h1] at h
  have hmod_r : ∀ i, ((ePi k).2 i : ℕ) ≡ (k i : ℕ) [MOD t_r] := fun i ↦ by
    have h1 := (mem_Icc.mp (k i).2).1
    have h := (Nat.mod_modEq ((k i : ℕ) - 1) t_r).add_right 1
    rwa [Nat.sub_add_cancel h1] at h
  have hsum_l : ∑ i, a i * θ ^ (k i : ℕ) ≡ ∑ i, a i * θ ^ ((ePi k).1 i : ℕ) [ZMOD (l : ℤ)] :=
    intModEq_sum univ fun i _ ↦ Int.ModEq.mul_left (a i)
      (pow_modEq_of_modEq_multOrder (hmod_l i).symm)
  have hsum_r : ∑ i, a i * θ ^ (k i : ℕ) ≡ ∑ i, a i * θ ^ ((ePi k).2 i : ℕ) [ZMOD (r : ℤ)] :=
    intModEq_sum univ fun i _ ↦ Int.ModEq.mul_left (a i)
      (pow_modEq_of_modEq_multOrder (hmod_r i).symm)
  have hexp_split : (∑ i, b i * (k i : ℕ) : ℤ) ≡
      (∑ i, b_l i * (k i : ℕ) : ℤ) * (t_r : ℤ) + (∑ i, b_r i * (k i : ℕ) : ℤ) * (t_l : ℤ)
        [ZMOD (t : ℤ)] := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine intModEq_sum univ fun i _ ↦ ?_
    simpa [add_mul, mul_right_comm] using (hb i).symm.mul_right ((k i : ℕ) : ℤ)
  have hexp_l : (∑ i, b_l i * (k i : ℕ) : ℤ) ≡
      (∑ i, b_l i * ((ePi k).1 i : ℕ) : ℤ) [ZMOD (t_l : ℤ)] :=
    intModEq_sum univ fun i _ ↦ (by exact_mod_cast (hmod_l i).symm :
      ((k i : ℕ) : ℤ) ≡ (((ePi k).1 i : ℕ) : ℤ) [ZMOD (t_l : ℤ)]).mul_left (b_l i)
  have hexp_r : (∑ i, b_r i * (k i : ℕ) : ℤ) ≡
      (∑ i, b_r i * ((ePi k).2 i : ℕ) : ℤ) [ZMOD (t_r : ℤ)] :=
    intModEq_sum univ fun i _ ↦ (by exact_mod_cast (hmod_r i).symm :
      ((k i : ℕ) : ℤ) ≡ (((ePi k).2 i : ℕ) : ℤ) [ZMOD (t_r : ℤ)]).mul_left (b_r i)
  have hexp : eExp ((∑ i, b i * (k i : ℕ) : ℤ) / (t : ℝ)) =
      eExp ((∑ i, b_l i * ((ePi k).1 i : ℕ) : ℤ) / (t_l : ℝ)) *
        eExp ((∑ i, b_r i * ((ePi k).2 i : ℕ) : ℤ) / (t_r : ℝ)) := by
    rw [eExp_div_eq_of_modEq ht_pos hexp_split, ← eExp_div_eq_of_modEq htl hexp_l,
      ← eExp_div_eq_of_modEq htr hexp_r, ← eExp_add]; congr 1
    have htl0 : (t_l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htl.ne'
    have htr0 : (t_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htr.ne'
    rw [show (t : ℝ) = (t_l : ℝ) * (t_r : ℝ) by exact_mod_cast ht_eq]; push_cast; field_simp
  dsimp [g_prod]
  rw [jacobiSym.mul_right' _ hl.ne_zero hr.ne_zero, Int.cast_mul,
    jacobiSym.mod_left' hsum_l, jacobiSym.mod_left' hsum_r, hexp]; ring

private lemma exists_primRoot_pow_eq {l : ℕ} [Fact l.Prime] {θ : ℤ}
    (hcop : Nat.Coprime l θ.natAbs) :
    ∃ ρ : (ZMod l)ˣ, (∀ u : (ZMod l)ˣ, u ∈ Subgroup.zpowers ρ) ∧
      orderOf ρ = l - 1 ∧ (ρ : ZMod l) ^ ((l - 1) / multOrder l θ) = (θ : ZMod l) := by
  have hl : l.Prime := Fact.out
  set t := multOrder l θ; set n := l - 1; set d := n / t
  have ht_pos : 0 < t := multOrder_pos_of_coprime hl.pos hcop
  have ht_dvd : t ∣ n := by simpa [Nat.totient_prime hl] using multOrder_dvd_totient hl.pos hcop
  have hdt : d * t = n := Nat.div_mul_cancel ht_dvd
  have hn_pos : 0 < n := by have := hl.two_le; omega
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn_pos ht_dvd) ht_pos
  obtain ⟨u, hu⟩ := isUnit_zmod_intCast_of_coprime hcop
  have hord_u : orderOf u = t := by rw [← orderOf_units, hu]; rfl
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have hord_g : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hl]
  have hgn : g ^ n = 1 := hord_g ▸ pow_orderOf_eq_one g
  obtain ⟨k, hk⟩ := hg u; change g ^ k = u at hk
  have hkn_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn_pos.ne')
  set r := (k % (n : ℤ)).toNat
  have hr_eq : g ^ r = u := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hkn_nn, ← hk]
    conv_rhs =>
      rw [← Int.mul_ediv_add_emod k n, zpow_add, zpow_mul, zpow_natCast, hgn, one_zpow, one_mul]
  have hr_ord : n / Nat.gcd n r = t := by
    have := hr_eq.symm ▸ hord_u; rwa [orderOf_pow, hord_g] at this
  have hgcd_eq : Nat.gcd n r = d := by
    have h1 : d * t = n / Nat.gcd n r * Nat.gcd n r := by
      rw [hdt, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    rw [hr_ord] at h1; exact Nat.eq_of_mul_eq_mul_right ht_pos (by linarith)
  set s := r / d
  have hds : d * s = r := Nat.mul_div_cancel' (hgcd_eq ▸ Nat.gcd_dvd_right n r)
  have hcop_st : Nat.Coprime s t := by
    have h1 : d * Nat.gcd t s = d * 1 := by
      rw [mul_one, ← Nat.gcd_mul_left, hdt, hds]; exact hgcd_eq
    exact (Nat.gcd_comm s t).trans (Nat.eq_of_mul_eq_mul_left hd_pos h1)
  let k_lift : ℕ := ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ∣ t ∧ ¬ p ∣ s), p
  let s' : ℕ := s + k_lift * t
  have hs'_cop : Nat.Coprime s' n := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_s' : p ∣ s' := hp_dvd.trans (Nat.gcd_dvd_left _ _)
    have hp_mem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_dvd.trans (Nat.gcd_dvd_right _ _), hn_pos.ne'⟩
    by_cases hpt : p ∣ t
    · exact hp.not_dvd_one (hcop_st.gcd_eq_one ▸
        Nat.dvd_gcd ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpt k_lift)).mp hp_s') hpt)
    · by_cases hps : p ∣ s
      · rcases hp.dvd_mul.mp ((Nat.dvd_add_right hps).mp hp_s') with hp_k | hp_t
        · obtain ⟨q, hq_mem, hp_q⟩ := prime_dvd_finset_prod hp _ _ hp_k
          have hq_filt := mem_filter.mp hq_mem
          exact hq_filt.2.2
            (((Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hq_filt.1).1).mp hp_q) ▸ hps)
        · exact hpt hp_t
      · exact hps ((Nat.dvd_add_left (dvd_mul_of_dvd_left
          (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hp_mem, hpt, hps⟩)) t)).mp hp_s')
  let ρ : (ZMod l)ˣ := g ^ s'
  have hord_ρ : orderOf ρ = n := by
    rw [orderOf_pow, hord_g, Nat.gcd_comm, hs'_cop.gcd_eq_one, Nat.div_one]
  have hgen_ρ : ∀ v : (ZMod l)ˣ, v ∈ Subgroup.zpowers ρ := fun v ↦ by
    have htop : Subgroup.zpowers ρ = ⊤ := Subgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zpowers, hord_ρ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
            Nat.totient_prime hl])
    rw [htop]; trivial
  refine ⟨ρ, hgen_ρ, hord_ρ, ?_⟩
  rw [← hu, ← hr_eq, ← Units.val_pow_eq_pow_val]; congr 1
  change (g ^ s') ^ d = g ^ r
  rw [← pow_mul, ← hds, show s' * d = d * s + n * k_lift by
    dsimp [s']; rw [add_mul, mul_comm s d, mul_assoc, mul_comm t d, hdt, mul_comm k_lift n],
    pow_add, pow_mul g n k_lift, hgn, one_pow, mul_one]

/-- Sharp bound for complete mixed Legendre-exponential sums modulo an odd prime `l`
(strict strengthening of Lemma 4.4): for `m ≥ 1`, odd prime `l`,
`gcd(l, a_1 ⋯ a_m θ) = 1`, and arbitrary `b : Fin m → ℤ`, `‖S_l‖ ≤ t_l * l ^ ((m - 1) / 2)`. -/
theorem norm_sum_legendre_exp_sharp_le {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℤ) {θ : ℤ}
    {l : ℕ} (hl : l.Prime) (hl_odd : Odd l)
    (hcop : Nat.Coprime l ((∏ i, a i) * θ).natAbs) :
    ‖∑ x : Fin m → Finset.Icc 1 (multOrder l θ),
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ) *
          eExp ((∑ i, b i * (x i : ℕ) : ℤ) / (multOrder l θ : ℝ))‖ ≤
      (multOrder l θ : ℝ) * (l : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  classical
  have _ : Fact l.Prime := ⟨hl⟩
  set t := multOrder l θ; set d := (l - 1) / t
  obtain ⟨hcop_a, hcop_θ⟩ := coprime_of_coprime_prod_mul hcop
  have ht_pos : 0 < t := multOrder_pos_of_coprime hl.pos hcop_θ
  have ht_dvd : t ∣ l - 1 := by
    simpa [Nat.totient_prime hl] using multOrder_dvd_totient hl.pos hcop_θ
  have hdt : d * t = l - 1 := Nat.div_mul_cancel ht_dvd
  have hl1_pos : 0 < l - 1 := by have := hl.two_le; omega
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hl1_pos ht_dvd) ht_pos
  obtain ⟨ρ, hgen, hord_ρ, hρ_pow⟩ := exists_primRoot_pow_eq (l := l) hcop_θ
  let η : MulChar (ZMod l) ℂ := (quadraticChar (ZMod l)).ringHomComp (Int.castRingHom ℂ)
  have hη_ne : η ≠ 1 := by
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod l)
      (by rw [ZMod.ringChar_zmod_n]; obtain ⟨k, hk⟩ := hl_odd; omega)
    have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ IsSquare.zero)
    intro h1
    have hv := congrArg (fun χ : MulChar (ZMod l) ℂ ↦ χ u) h1
    simp only [η, MulChar.ringHomComp_apply, eq_intCast, MulChar.one_apply hu0.isUnit,
      quadraticChar_neg_one_iff_not_isSquare.mpr hu] at hv
    norm_num at hv
  have hη_jac : ∀ z : ℤ, (jacobiSym z l : ℂ) = η (z : ZMod l) := fun z ↦ by
    rw [← jacobiSym.legendreSym.to_jacobiSym l z, legendreSym]; rfl
  have hcard_u : Fintype.card (ZMod l)ˣ = l - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hl]
  have hχ_exists : ∀ i : Fin m, ∃ χ : MulChar (ZMod l) ℂ,
      ∀ k : ℕ, χ ((ρ : ZMod l) ^ k) = eExp ((b i : ℝ) * (k : ℝ) / (t : ℝ)) := fun i ↦ by
    have hζ_ne : eExp ((b i : ℝ) / (t : ℝ)) ≠ 0 := by rw [eExp_def]; exact Complex.exp_ne_zero _
    let ζu : ℂˣ := Units.mk0 (eExp ((b i : ℝ) / (t : ℝ))) hζ_ne
    have hζ_mem : ζu ∈ rootsOfUnity (Fintype.card (ZMod l)ˣ) ℂ := by
      rw [mem_rootsOfUnity, hcard_u]; ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ζu, ← eExp_nat_mul]
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      have hdtR : (d : ℝ) * (t : ℝ) = ((l - 1 : ℕ) : ℝ) := by exact_mod_cast hdt
      rw [show ((l - 1 : ℕ) : ℝ) * ((b i : ℝ) / (t : ℝ)) = (((d : ℤ) * b i : ℤ) : ℝ) by
        push_cast; rw [← hdtR]; field_simp, eExp_int]
    refine ⟨MulChar.ofRootOfUnity hζ_mem hgen, fun k ↦ ?_⟩
    have h1 : MulChar.ofRootOfUnity hζ_mem hgen (ρ : ZMod l) = eExp ((b i : ℝ) / (t : ℝ)) := by
      simpa [ζu] using MulChar.ofRootOfUnity_spec hζ_mem hgen
    rw [map_pow, h1, ← eExp_nat_mul]; congr 1; ring
  choose χ hχ using hχ_exists
  have hsum_eq :
      ((d : ℂ) ^ m) * ∑ x : Fin m → Finset.Icc 1 t,
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ) *
          eExp ((∑ i, b i * (x i : ℕ) : ℤ) / (t : ℝ)) =
      ∑ w : Fin m → ZMod l, η (∑ i, (a i : ZMod l) * (w i) ^ d) * ∏ i, χ i (w i) := by
    let fExp : Finset.Icc 1 (l - 1) → (ZMod l)ˣ := fun k ↦ ρ ^ (k : ℕ)
    have hfExp_inj : Function.Injective fExp := fun x y hxy ↦ by
      have h1 : ρ ^ (x.1 % (l - 1)) = ρ ^ (y.1 % (l - 1)) := by
        simpa only [← hord_ρ, pow_mod_orderOf] using hxy
      exact Subtype.ext (eq_of_mem_Icc_of_modEq x.2 y.2
        (pow_injOn_Iio_orderOf (hord_ρ.symm ▸ Nat.mod_lt x.1 hl1_pos)
          (hord_ρ.symm ▸ Nat.mod_lt y.1 hl1_pos) h1))
    let eUnit : Finset.Icc 1 (l - 1) ≃ (ZMod l)ˣ := Equiv.ofBijective fExp
      ((Fintype.bijective_iff_injective_and_card fExp).mpr
        ⟨hfExp_inj, by simp [Fintype.card_coe, Nat.card_Icc, hcard_u]⟩)
    have hRHS_units :
        ∑ w : Fin m → ZMod l, η (∑ i, (a i : ZMod l) * (w i) ^ d) * ∏ i, χ i (w i) =
        ∑ u : Fin m → (ZMod l)ˣ,
          η (∑ i, (a i : ZMod l) * ((u i : ZMod l)) ^ d) * ∏ i, χ i (u i : ZMod l) := by
      let emb : (Fin m → (ZMod l)ˣ) → (Fin m → ZMod l) := fun u i ↦ (u i : ZMod l)
      have hemb : Function.Injective emb := fun _ _ h ↦ funext fun i ↦ Units.ext (congrFun h i)
      refine (sum_of_injOn emb hemb.injOn (fun _ _ ↦ mem_univ _) (fun w _ hw ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      have hnot : ∃ i : Fin m, ¬IsUnit (w i) := by
        by_contra hall; push Not at hall
        exact hw ⟨fun i ↦ (hall i).unit, mem_univ _, funext fun i ↦ (hall i).unit_spec⟩
      obtain ⟨i, hi⟩ := hnot
      rw [prod_eq_zero (mem_univ i) (MulChar.map_nonunit (χ i) hi), mul_zero]
    rw [hRHS_units, ← (Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit).sum_comp]
    let gSplit : Fin d × Finset.Icc 1 t → Finset.Icc 1 (l - 1) := fun p ↦
      ⟨p.1.1 * t + p.2.1, mem_Icc.mpr (by
        have := mem_Icc.mp p.2.2; have := p.1.2; exact ⟨by omega, by nlinarith⟩)⟩
    have hgSplit_inj : Function.Injective gSplit := fun p q hpq ↦ by
      have hval : p.1.1 * t + p.2.1 = q.1.1 * t + q.2.1 := congrArg Subtype.val hpq
      have hp2 := mem_Icc.mp p.2.2; have hq2 := mem_Icc.mp q.2.2
      rw [mul_comm p.1.1 t, mul_comm q.1.1 t] at hval
      have h1 : t * p.1.1 + (p.2.1 - 1) = t * q.1.1 + (q.2.1 - 1) := by omega
      have hq_eq : p.1.1 = q.1.1 := by
        have hdiv := congrArg (· / t) h1
        rw [Nat.mul_add_div ht_pos, Nat.mul_add_div ht_pos,
          Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at hdiv
        exact hdiv
      exact Prod.ext (Fin.ext hq_eq) (Subtype.ext (by nlinarith))
    let eSplit : (Fin m → Fin d) × (Fin m → Finset.Icc 1 t) ≃ (Fin m → Finset.Icc 1 (l - 1)) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
        (Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.ofBijective gSplit
          ((Fintype.bijective_iff_injective_and_card gSplit).mpr
            ⟨hgSplit_inj, by simp [Fintype.card_coe, Nat.card_Icc, hdt]⟩)))
    rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    have hconst : ∀ (q : Fin m → Fin d) (x : Fin m → Finset.Icc 1 t),
        η (∑ i, (a i : ZMod l) *
            (((Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit) (eSplit (q, x)) i : ZMod l)) ^ d) *
          ∏ i, χ i ((Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit) (eSplit (q, x)) i : ZMod l) =
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ) *
          eExp ((∑ i, b i * (x i : ℕ) : ℤ) / (t : ℝ)) := fun q x ↦ by
      have heval : ∀ i,
          ((Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit) (eSplit (q, x)) i : ZMod l) =
          (ρ : ZMod l) ^ ((q i).1 * t + (x i : ℕ)) := fun i ↦ by
        simp [eUnit, fExp, eSplit, gSplit, Units.val_pow_eq_pow_val]
      have hpow_d : ∀ i,
          (((Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit) (eSplit (q, x)) i : ZMod l)) ^ d =
          (θ : ZMod l) ^ (x i : ℕ) := fun i ↦ by
        rw [heval i, ← pow_mul, mul_comm ((q i).1 * t + (x i : ℕ)) d, pow_mul, hρ_pow,
          pow_add, mul_comm (q i).1 t, pow_mul,
          show (θ : ZMod l) ^ t = 1 from pow_orderOf_eq_one _, one_pow, one_mul]
      have harg : (∑ i : Fin m, (a i : ZMod l) *
            (((Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit) (eSplit (q, x)) i : ZMod l)) ^ d) =
          ((∑ i : Fin m, a i * θ ^ (x i : ℕ) : ℤ) : ZMod l) := by
        rw [Int.cast_sum]
        exact sum_congr rfl fun i _ ↦ by rw [hpow_d i, Int.cast_mul, Int.cast_pow]
      rw [harg, ← hη_jac]; congr 1
      have hχ_term : ∀ i,
          χ i ((Equiv.arrowCongr (Equiv.refl (Fin m)) eUnit) (eSplit (q, x)) i : ZMod l) =
          eExp (((b i : ℝ) * ((x i : ℕ) : ℝ)) / (t : ℝ)) := fun i ↦ by
        rw [heval i, hχ i]
        refine eExp_sub_eq_of_int ⟨b i * ((q i).1 : ℤ), ?_⟩
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
        push_cast; field_simp; ring
      simp_rw [hχ_term]; rw [prod_eExp_div]; congr 2; push_cast; rfl
    rw [sum_congr rfl fun q _ ↦ sum_congr rfl fun x _ ↦ hconst q x, sum_const, card_univ,
      Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
  have ha_ne : ∀ i : Fin m, (a i : ZMod l) ≠ 0 := fun i ↦
    (isUnit_zmod_intCast_of_coprime (hcop_a i)).ne_zero
  have hnorm_eq := congrArg norm hsum_eq
  rw [norm_mul, norm_pow, Complex.norm_natCast] at hnorm_eq
  have hbound := MulChar.norm_sum_diagonal_mul_prod_le_pow hη_ne hm hd_pos ha_ne χ
  rw [ZMod.card l, ← hnorm_eq] at hbound
  have hd_pos_R : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rw [← le_div_iff₀' (pow_pos hd_pos_R m)] at hbound
  refine hbound.trans_eq ?_
  have hdt_R : (d : ℝ) * (t : ℝ) = (l : ℝ) - 1 := by
    have h1 : ((d * t : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) := by exact_mod_cast hdt
    rwa [Nat.cast_mul, Nat.cast_sub hl.one_le, Nat.cast_one] at h1
  rw [show (d : ℝ) ^ m = (d : ℝ) ^ (m - 1) * (d : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hm],
    ← hdt_R]
  have hd0 : (d : ℝ) ≠ 0 := hd_pos_R.ne'
  field_simp

/-- Arbitrary-`b` bound for complete mixed Legendre-exponential sums modulo an odd prime `l`
(Lemma 4.4, first branch): `‖S_l‖ ≤ l ^ ((m + 1) / 2)`. -/
theorem norm_sum_legendre_exp_le {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℤ) {θ : ℤ}
    {l : ℕ} (hl : l.Prime) (hl_odd : Odd l) (hcop : Nat.Coprime l ((∏ i, a i) * θ).natAbs) :
    ‖∑ x : Fin m → Finset.Icc 1 (multOrder l θ),
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ) *
          eExp ((∑ i, b i * (x i : ℕ) : ℤ) / (multOrder l θ : ℝ))‖ ≤
      (l : ℝ) ^ (((m : ℝ) + 1) / 2) := by
  refine (norm_sum_legendre_exp_sharp_le hm a b hl hl_odd hcop).trans ?_
  have ht_le : multOrder l θ ≤ l := by
    have hdvd := multOrder_dvd_totient hl.pos (coprime_of_coprime_prod_mul hcop).2
    rw [Nat.totient_prime hl] at hdvd
    exact (Nat.le_of_dvd (by have := hl.two_le; omega) hdvd).trans (Nat.sub_le l 1)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl.pos
  calc (multOrder l θ : ℝ) * (l : ℝ) ^ (((m : ℝ) - 1) / 2)
    _ ≤ (l : ℝ) * (l : ℝ) ^ (((m : ℝ) - 1) / 2) := by gcongr
    _ = (l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (((m : ℝ) - 1) / 2) := by rw [Real.rpow_one]
    _ = (l : ℝ) ^ (((m : ℝ) + 1) / 2) := by rw [← Real.rpow_add hl_pos]; congr 1; ring

/-- Zero-twist (`b = 0`) bound for complete Legendre sums over multiplicative orbits modulo an
odd prime `l` (Lemma 4.4, second branch): `‖S_l(0)‖ ≤ t_l * l ^ ((m - 1) / 2)`. -/
theorem norm_sum_legendre_exp_zero_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℤ) {θ : ℤ}
    {l : ℕ} (hl : l.Prime) (hl_odd : Odd l) (hcop : Nat.Coprime l ((∏ i, a i) * θ).natAbs) :
    ‖∑ x : Fin m → Finset.Icc 1 (multOrder l θ),
        (jacobiSym (∑ i, a i * θ ^ (x i : ℕ)) l : ℂ)‖ ≤
      (multOrder l θ : ℝ) * (l : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  simpa using norm_sum_legendre_exp_sharp_le hm a 0 hl hl_odd hcop

/-- Sharp bound for complete mixed Jacobi-exponential sums modulo `l * r`
(strict strengthening of Corollary 4.5): `‖S‖ ≤ t * (l * r) ^ ((m - 1) / 2)` for all
`b : Fin m → ℤ`. -/
theorem norm_sum_jacobi_exp_sharp_le {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℤ) {θ : ℤ}
    {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hlr : l ≠ r) (hl_odd : Odd l) (hr_odd : Odd r)
    (hcop_lr : Nat.Coprime (l * r) ((∏ i, a i) * θ).natAbs)
    (hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ)) :
    ‖∑ k : Fin m → Finset.Icc 1 (multOrder (l * r) θ),
        (jacobiSym (∑ i, a i * θ ^ (k i : ℕ)) (l * r) : ℂ) *
          eExp ((∑ i, b i * (k i : ℕ) : ℤ) / (multOrder (l * r) θ : ℝ))‖ ≤
      (multOrder (l * r) θ : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  have hcop_l_all := (Nat.coprime_mul_iff_left.mp hcop_lr).1
  have hcop_r_all := (Nat.coprime_mul_iff_left.mp hcop_lr).2
  have hcop_θ := (coprime_of_coprime_prod_mul hcop_lr).2
  have htl : 0 < multOrder l θ :=
    multOrder_pos_of_coprime hl.pos (coprime_of_coprime_prod_mul hcop_l_all).2
  have htr : 0 < multOrder r θ :=
    multOrder_pos_of_coprime hr.pos (coprime_of_coprime_prod_mul hcop_r_all).2
  have ht_eq : multOrder (l * r) θ = multOrder l θ * multOrder r θ :=
    multOrder_mul_of_coprime ((Nat.coprime_primes hl hr).mpr hlr) hcop_t
  obtain ⟨b_l, b_r, _, _, hb⟩ := exists_crt_split htl htr hcop_t b
  rw [sum_jacobi_exp_mul_eq_mul a b b_l b_r hl hr hlr hcop_θ hcop_t (by simpa [ht_eq] using hb),
    norm_mul]
  calc _ ≤ ((multOrder l θ : ℝ) * (l : ℝ) ^ (((m : ℝ) - 1) / 2)) *
          ((multOrder r θ : ℝ) * (r : ℝ) ^ (((m : ℝ) - 1) / 2)) :=
        mul_le_mul (norm_sum_legendre_exp_sharp_le hm a b_l hl hl_odd hcop_l_all)
          (norm_sum_legendre_exp_sharp_le hm a b_r hr hr_odd hcop_r_all)
          (norm_nonneg _) (by positivity)
    _ = ((multOrder l θ : ℝ) * (multOrder r θ : ℝ)) *
          ((l : ℝ) ^ (((m : ℝ) - 1) / 2) * (r : ℝ) ^ (((m : ℝ) - 1) / 2)) := by ring
    _ = (multOrder (l * r) θ : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg l) (Nat.cast_nonneg r), ht_eq, Nat.cast_mul,
          Nat.cast_mul]

/-- Arbitrary-`b` bound for complete mixed Jacobi-exponential sums modulo `l * r`
(Corollary 4.5, first branch): `‖S‖ ≤ (l * r) ^ ((m + 1) / 2)`. -/
theorem norm_sum_jacobi_exp_le {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℤ) {θ : ℤ}
    {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hlr : l ≠ r) (hl_odd : Odd l) (hr_odd : Odd r)
    (hcop_lr : Nat.Coprime (l * r) ((∏ i, a i) * θ).natAbs)
    (hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ)) :
    ‖∑ k : Fin m → Finset.Icc 1 (multOrder (l * r) θ),
        (jacobiSym (∑ i, a i * θ ^ (k i : ℕ)) (l * r) : ℂ) *
          eExp ((∑ i, b i * (k i : ℕ) : ℤ) / (multOrder (l * r) θ : ℝ))‖ ≤
      ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) := by
  refine (norm_sum_jacobi_exp_sharp_le hm a b hl hr hlr hl_odd hr_odd hcop_lr hcop_t).trans ?_
  have hlr_pos : 0 < l * r := Nat.mul_pos hl.pos hr.pos
  have ht_le : multOrder (l * r) θ ≤ l * r :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hlr_pos)
      (multOrder_dvd_totient hlr_pos (coprime_of_coprime_prod_mul hcop_lr).2)).trans
      (Nat.totient_le (l * r))
  have hlr_pos_R : (0 : ℝ) < ((l * r : ℕ) : ℝ) := Nat.cast_pos.mpr hlr_pos
  calc (multOrder (l * r) θ : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2)
    _ ≤ ((l * r : ℕ) : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by gcongr
    _ = ((l * r : ℕ) : ℝ) ^ (1 : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by
          rw [Real.rpow_one]
    _ = ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) := by rw [← Real.rpow_add hlr_pos_R]; congr 1; ring

/-- Zero-twist (`b = 0`) bound for complete Jacobi sums over multiplicative orbits modulo `l * r`
(Corollary 4.5, second branch): `‖S(0)‖ ≤ t * (l * r) ^ ((m - 1) / 2)`. -/
theorem norm_sum_jacobi_exp_zero_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℤ) {θ : ℤ}
    {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hlr : l ≠ r) (hl_odd : Odd l) (hr_odd : Odd r)
    (hcop_lr : Nat.Coprime (l * r) ((∏ i, a i) * θ).natAbs)
    (hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ)) :
    ‖∑ k : Fin m → Finset.Icc 1 (multOrder (l * r) θ),
        (jacobiSym (∑ i, a i * θ ^ (k i : ℕ)) (l * r) : ℂ)‖ ≤
      (multOrder (l * r) θ : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  simpa using norm_sum_jacobi_exp_sharp_le hm a 0 hl hr hlr hl_odd hr_odd hcop_lr hcop_t

end ProductFormulaAndCompleteSums

/-! ### Section 4.2 (continued): Incomplete Jacobi-exponential character sums -/

section IncompleteSums

private lemma norm_eExp_sub_one (x : ℝ) :
    ‖eExp x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hfact : eExp x - 1 = eExp (x / 2) * (eExp (x / 2) - eExp (-(x / 2))) := by
    rw [mul_sub, ← eExp_add, ← eExp_add, show x / 2 + x / 2 = x by ring,
      show x / 2 + -(x / 2) = 0 by ring, eExp_zero]
  have hsin : eExp (x / 2) - eExp (-(x / 2)) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, eExp_def, eExp_def,
      show (2 : ℂ) * Real.pi * Complex.I * ((x / 2 : ℝ) : ℂ) =
        ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (2 : ℂ) * Real.pi * Complex.I * ((-(x / 2) : ℝ) : ℂ) =
        -((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    have : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  rw [hfact, hsin, norm_mul, norm_eExp, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_sum_eExp_Icc_le_inv_sin {t b : ℕ} (hb1 : 1 ≤ b) (hbt : b < t) (L : ℕ) :
    ‖∑ u ∈ Finset.Icc 1 L, eExp (-((b : ℝ) * (u : ℝ)) / (t : ℝ))‖ ≤
      1 / |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))| := by
  let z : ℂ := eExp (-(b : ℝ) / (t : ℝ))
  have hz_norm : ‖z‖ = 1 := norm_eExp _
  have hsin_pos : 0 < Real.sin (Real.pi * (b : ℝ) / (t : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
      have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      positivity
    · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      rw [div_lt_iff₀ ht_pos]; nlinarith [Real.pi_pos, show (b : ℝ) < (t : ℝ) by exact_mod_cast hbt]
  have hz_sub_norm : ‖z - 1‖ = 2 * |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))| := by
    dsimp [z]; rw [norm_eExp_sub_one,
      show Real.pi * (-(b : ℝ) / (t : ℝ)) = -(Real.pi * (b : ℝ) / (t : ℝ)) by ring,
      Real.sin_neg, abs_neg]
  have hdenom_pos : 0 < ‖z - 1‖ := by rw [hz_sub_norm]; positivity
  have hsum_geom : ∑ u ∈ Finset.Icc 1 L, eExp (-((b : ℝ) * (u : ℝ)) / (t : ℝ)) =
      z * ∑ j ∈ Finset.range L, z ^ j := by
    rw [mul_sum]
    refine sum_bij (fun u _ ↦ u - 1) (fun u hu ↦ mem_range.mpr (by have := mem_Icc.mp hu; omega))
      (fun u₁ hu₁ u₂ hu₂ h ↦ by have := mem_Icc.mp hu₁; have := mem_Icc.mp hu₂; omega)
      (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
      fun u hu ↦ ?_
    rw [← pow_succ', Nat.sub_add_cancel (mem_Icc.mp hu).1]
    dsimp [z]; rw [← eExp_nat_mul]; congr 1; ring
  rw [hsum_geom, norm_mul, hz_norm, one_mul]
  have hnorm_geom : ‖∑ j ∈ Finset.range L, z ^ j‖ * ‖z - 1‖ = ‖z ^ L - 1‖ := by
    rw [← norm_mul, geom_sum_mul]
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
  calc ‖∑ j ∈ Finset.range L, z ^ j‖ = ‖z ^ L - 1‖ / ‖z - 1‖ := by
        rw [← hnorm_geom, mul_div_cancel_right₀ _ hdenom_pos.ne']
    _ ≤ 2 / (2 * |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))|) := by
        rw [hz_sub_norm]; exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))| := by
        rw [show (2 : ℝ) / (2 * |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))|) =
          (2 * 1) / (2 * |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))|) by ring,
          mul_div_mul_left _ _ two_ne_zero]

private lemma pi_mul_sub_sq_le_sin_pi {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.pi * u * (1 - u) ≤ Real.sin (Real.pi * u) := by
  have hhalf : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 / 2 → Real.pi * v * (1 - v) ≤ Real.sin (Real.pi * v) := by
    intro v hv0 hv1
    have hx0 : 0 ≤ Real.pi * v := mul_nonneg Real.pi_pos.le hv0
    have hcube := Real.sin_ge_sub_cube hx0
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hdiff : (Real.pi * v) ^ 3 / 6 ≤ Real.pi * v ^ 2 := by
      have hcoef : Real.pi ^ 2 * v ≤ 6 := by nlinarith [Real.pi_pos]
      have hv2 : 0 ≤ Real.pi * v ^ 2 := by positivity
      have hpow : (Real.pi * v) ^ 3 / 6 = (Real.pi * v ^ 2) * (Real.pi ^ 2 * v / 6) := by ring
      rw [hpow]; nlinarith
    linarith
  by_cases h : u ≤ 1 / 2
  · exact hhalf hu0 h
  · have hv0 : 0 ≤ 1 - u := by linarith
    have hv1 : 1 - u ≤ 1 / 2 := by linarith
    have hsym := hhalf hv0 hv1
    have hsin : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by
      rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]
    rw [hsin] at hsym
    linarith

private lemma sum_nonzero_fourier_coeff_le {t : ℕ} (ht : 1 ≤ t) (L : ℕ) :
    (1 / (t : ℝ)) * ∑ b ∈ Finset.Icc 1 (t - 1),
        ‖∑ u ∈ Finset.Icc 1 L, eExp (-((b : ℝ) * (u : ℝ)) / (t : ℝ))‖ ≤
      (2 / Real.pi) * (harmonic (t - 1) : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ b ∈ Finset.Icc 1 (t - 1),
      ‖∑ u ∈ Finset.Icc 1 L, eExp (-((b : ℝ) * (u : ℝ)) / (t : ℝ))‖ ≤
        ((t : ℝ) / Real.pi) * ((b : ℝ)⁻¹ + ((t - b : ℕ) : ℝ)⁻¹) := fun b hb ↦ by
    have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
    have hbt : b < t := by have := (mem_Icc.mp hb).2; omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have htb_pos : (0 : ℝ) < ((t - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine (norm_sum_eExp_Icc_le_inv_sin hb1 hbt L).trans ?_
    set u : ℝ := (b : ℝ) / (t : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by
      dsimp [u]; rw [div_le_one ht_pos]; exact_mod_cast hbt.le
    have h1mu : 1 - u = ((t - b : ℕ) : ℝ) / (t : ℝ) := by
      dsimp [u]; rw [Nat.cast_sub hbt.le]; field_simp
    have hlb : Real.pi * u * (1 - u) ≤ |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))| := by
      have harg : Real.pi * (b : ℝ) / (t : ℝ) = Real.pi * u := by dsimp [u]; ring
      rw [harg]
      have hsin_lb := pi_mul_sub_sq_le_sin_pi hu0 hu1
      have hpos : 0 ≤ Real.pi * u * (1 - u) := by
        rw [h1mu]; positivity
      exact hsin_lb.trans (le_abs_self _)
    have hpos : 0 < Real.pi * u * (1 - u) := by
      rw [h1mu]; positivity
    have hinv : 1 / |Real.sin (Real.pi * (b : ℝ) / (t : ℝ))| ≤ 1 / (Real.pi * u * (1 - u)) := by
      rw [one_div, one_div]; exact inv_anti₀ hpos hlb
    refine hinv.trans_eq ?_
    have hsum_bt : (b : ℝ) + ((t - b : ℕ) : ℝ) = (t : ℝ) := by
      rw [Nat.cast_sub hbt.le]; ring
    rw [h1mu]; dsimp [u]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith [hsum_bt]
  have hsum_harm : ∑ b ∈ Finset.Icc 1 (t - 1), (b : ℝ)⁻¹ = (harmonic (t - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by simp
  have hsum_le : ∑ b ∈ Finset.Icc 1 (t - 1),
        ‖∑ u ∈ Finset.Icc 1 L, eExp (-((b : ℝ) * (u : ℝ)) / (t : ℝ))‖ ≤
      (2 * (t : ℝ) / Real.pi) * (harmonic (t - 1) : ℝ) := by
    calc _ ≤ ∑ b ∈ Finset.Icc 1 (t - 1),
            ((t : ℝ) / Real.pi) * ((b : ℝ)⁻¹ + ((t - b : ℕ) : ℝ)⁻¹) := sum_le_sum hterm_le
      _ = ((t : ℝ) / Real.pi) *
            ((∑ b ∈ Finset.Icc 1 (t - 1), (b : ℝ)⁻¹) +
              (∑ b ∈ Finset.Icc 1 (t - 1), ((t - b : ℕ) : ℝ)⁻¹)) := by
            rw [← mul_sum, sum_add_distrib]
      _ = (2 * (t : ℝ) / Real.pi) * (harmonic (t - 1) : ℝ) := by
            have hsym : ∑ b ∈ Finset.Icc 1 (t - 1), ((t - b : ℕ) : ℝ)⁻¹ =
                ∑ b ∈ Finset.Icc 1 (t - 1), (b : ℝ)⁻¹ :=
              sum_bij (fun b _ ↦ t - b)
                (fun b hb ↦ mem_Icc.mpr (by have := mem_Icc.mp hb; omega))
                (fun b₁ hb₁ b₂ hb₂ h ↦ by have := mem_Icc.mp hb₁; have := mem_Icc.mp hb₂; omega)
                (fun b hb ↦ ⟨t - b, mem_Icc.mpr (by have := mem_Icc.mp hb; omega),
                  by have := mem_Icc.mp hb; omega⟩) (fun _ _ ↦ rfl)
            rw [hsym, hsum_harm]; ring
  calc (1 / (t : ℝ)) * _ ≤ (1 / (t : ℝ)) * ((2 * (t : ℝ) / Real.pi) * (harmonic (t - 1) : ℝ)) := by
        gcongr
    _ = (2 / Real.pi) * (harmonic (t - 1) : ℝ) := by field_simp

/-- Direct Fourier completing identity for any `t`-periodic function summed over an arbitrary box
`∏ i, Icc 1 (L i)`. -/
private lemma sum_piFinset_Icc_fourier {m t : ℕ} (ht : 0 < t) {f : (Fin m → ℕ) → ℂ}
    (hper : ∀ k₁ k₂ : Fin m → ℕ, (∀ i, k₁ i ≡ k₂ i [MOD t]) → f k₁ = f k₂)
    (L : Fin m → ℕ) :
    ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L i)), f k =
      ∑ b : Fin m → Fin t,
        (∏ i : Fin m, (1 / (t : ℂ)) *
          ∑ u ∈ Finset.Icc 1 (L i), eExp (-(((b i : ℕ) : ℝ) * (u : ℝ)) / (t : ℝ))) *
        ∑ x : Fin m → Finset.Icc 1 t,
          f (fun i ↦ (x i : ℕ)) * eExp ((∑ i, ((b i : ℕ) : ℤ) * (x i : ℕ) : ℤ) / (t : ℝ)) := by
  classical
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hpoint : ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) →
      f k = ∑ x : Fin m → Finset.Icc 1 t, f (fun i ↦ (x i : ℕ)) *
        ∏ i : Fin m, (1 / (t : ℂ)) *
          ∑ b : Fin t, eExp (((b : ℕ) : ℤ) * (((x i : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) := by
    intro k hk
    let x₀ : Fin m → Finset.Icc 1 t := fun i ↦
      ⟨(k i - 1) % t + 1, mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ ht)⟩⟩
    have hx₀_mod : ∀ i, (x₀ i : ℕ) ≡ k i [MOD t] := fun i ↦ by
      have h := (Nat.mod_modEq (k i - 1) t).add_right 1; rwa [Nat.sub_add_cancel (hk i)] at h
    have hinner : ∀ (i : Fin m) (y : Finset.Icc 1 t),
        (1 / (t : ℂ)) *
            ∑ b : Fin t, eExp (((b : ℕ) : ℤ) * (((y : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) =
          if y = x₀ i then 1 else 0 := fun i y ↦ by
      have hsum : ∑ b : Fin t, eExp (((b : ℕ) : ℤ) * (((y : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) =
          ∑ b ∈ Finset.range t,
            eExp (((b : ℤ) * (((y : ℕ) : ℤ) - (k i : ℤ)) : ℤ) / (t : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun _ _ ↦ by push_cast; rfl
      rw [hsum, sum_eExp_range ht]
      have hiff : ((t : ℤ) ∣ ((y : ℕ) : ℤ) - (k i : ℤ)) ↔ y = x₀ i := by
        rw [← Int.modEq_iff_dvd]
        refine ⟨fun h ↦ Subtype.ext (eq_of_mem_Icc_of_modEq y.2 (x₀ i).2
            ((Int.natCast_modEq_iff.mp h.symm).trans (hx₀_mod i).symm)),
          fun h ↦ by subst h; exact Int.natCast_modEq_iff.mpr (hx₀_mod i).symm⟩
      by_cases hy : y = x₀ i
      · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]; field_simp
      · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy, mul_zero]
    rw [Fintype.sum_eq_single x₀ fun x hx ↦ ?_]
    · rw [prod_congr rfl fun i _ ↦ by rw [hinner i (x₀ i), ite_eq_left rfl], prod_const_one,
        mul_one]
      exact (hper _ _ hx₀_mod).symm
    · have hex : ∃ i, x i ≠ x₀ i := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [prod_eq_zero (mem_univ i) (by rw [hinner i (x i), ite_eq_right hi]), mul_zero]
  rw [sum_congr rfl fun k hk ↦ hpoint k fun i ↦ (mem_Icc.mp (Fintype.mem_piFinset.mp hk i)).1]
  have hexpand : ∀ (k : Fin m → ℕ) (x : Fin m → Finset.Icc 1 t),
      f (fun i ↦ (x i : ℕ)) * ∏ i : Fin m, (1 / (t : ℂ)) *
          ∑ b : Fin t, eExp (((b : ℕ) : ℤ) * (((x i : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) =
      ∑ b : Fin m → Fin t,
        (∏ i : Fin m, (1 / (t : ℂ)) * eExp (-(((b i : ℕ) : ℝ) * (k i : ℝ)) / (t : ℝ))) *
          (f (fun i ↦ (x i : ℕ)) * eExp ((∑ i, ((b i : ℕ) : ℤ) * (x i : ℕ) : ℤ) / (t : ℝ))) := by
    intro k x
    have hprod : ∏ i : Fin m, (1 / (t : ℂ)) *
          ∑ b : Fin t, eExp (((b : ℕ) : ℤ) * (((x i : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) =
        ∑ b : Fin m → Fin t, ∏ i : Fin m,
          (1 / (t : ℂ)) * eExp (((b i : ℕ) : ℤ) * (((x i : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) := by
      simp_rw [mul_sum]; exact Fintype.prod_sum _
    rw [hprod, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have hsplit : ∀ i : Fin m,
        (1 / (t : ℂ)) * eExp (((b i : ℕ) : ℤ) * (((x i : ℕ) : ℤ) - (k i : ℤ)) / (t : ℝ)) =
        ((1 / (t : ℂ)) * eExp (-(((b i : ℕ) : ℝ) * (k i : ℝ)) / (t : ℝ))) *
          eExp ((((b i : ℕ) : ℝ) * ((x i : ℕ) : ℝ)) / (t : ℝ)) := fun i ↦ by
      rw [mul_assoc, ← eExp_add]; congr 2; push_cast; ring
    rw [prod_congr rfl fun i _ ↦ hsplit i, prod_mul_distrib, prod_eExp_div]
    have hsum_cast : (∑ i : Fin m, ((b i : ℕ) : ℝ) * ((x i : ℕ) : ℝ)) =
        ((∑ i : Fin m, ((b i : ℕ) : ℤ) * ((x i : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hsum_cast]; ring
  simp_rw [hexpand]
  rw [sum_comm, show ∑ x : Fin m → Finset.Icc 1 t,
        ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L i)),
          ∑ b : Fin m → Fin t,
            (∏ i : Fin m, (1 / (t : ℂ)) * eExp (-(((b i : ℕ) : ℝ) * (k i : ℝ)) / (t : ℝ))) *
              (f (fun i ↦ (x i : ℕ)) * eExp ((∑ i, ((b i : ℕ) : ℤ) * (x i : ℕ) : ℤ) / (t : ℝ))) =
      ∑ b : Fin m → Fin t,
        (∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L i)),
          ∏ i : Fin m, (1 / (t : ℂ)) * eExp (-(((b i : ℕ) : ℝ) * (k i : ℝ)) / (t : ℝ))) *
        ∑ x : Fin m → Finset.Icc 1 t,
          f (fun i ↦ (x i : ℕ)) * eExp ((∑ i, ((b i : ℕ) : ℤ) * (x i : ℕ) : ℤ) / (t : ℝ)) by
    trans ∑ x : Fin m → Finset.Icc 1 t, ∑ b : Fin m → Fin t,
      (∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L i)),
        ∏ i : Fin m, (1 / (t : ℂ)) * eExp (-(((b i : ℕ) : ℝ) * (k i : ℝ)) / (t : ℝ))) *
      (f (fun i ↦ (x i : ℕ)) * eExp ((∑ i, ((b i : ℕ) : ℤ) * (x i : ℕ) : ℤ) / (t : ℝ)))
    · refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm]; exact sum_congr rfl fun b _ ↦ (sum_mul _ _ _).symm
    · rw [sum_comm]; exact sum_congr rfl fun b _ ↦ (mul_sum _ _ _).symm]
  refine sum_congr rfl fun b _ ↦ ?_; congr 1
  have hps := Finset.prod_univ_sum (fun i : Fin m ↦ Finset.Icc 1 (L i))
    (fun i u ↦ (1 / (t : ℂ)) * eExp (-(((b i : ℕ) : ℝ) * (u : ℝ)) / (t : ℝ)))
  rw [← hps]; exact prod_congr rfl fun i _ ↦ (mul_sum _ _ _).symm

private lemma one_add_two_div_pi_mul_harmonic_le_log {l r t : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hlr : l ≠ r) (hl_odd : Odd l) (hr_odd : Odd r) (ht_pos : 0 < t)
    (ht_le : 2 * t ≤ (l - 1) * (r - 1)) :
    1 + (2 / Real.pi) * (harmonic (t - 1) : ℝ) ≤ Real.log ((l * r : ℕ) : ℝ) := by
  have hl3 : 3 ≤ l := by obtain ⟨k, hk⟩ := hl_odd; have := hl.two_le; omega
  have hr3 : 3 ≤ r := by obtain ⟨k, hk⟩ := hr_odd; have := hr.two_le; omega
  have hlr_ge15 : 15 ≤ l * r := by
    by_cases hlt : l < r
    · have hr5 : 5 ≤ r := by obtain ⟨k, hk⟩ := hr_odd; omega
      nlinarith
    · have hl5 : 5 ≤ l := by obtain ⟨k, hk⟩ := hl_odd; omega
      nlinarith
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  by_cases ht6 : t ≤ 6
  · have hharm_le : (harmonic (t - 1) : ℝ) ≤ 137 / 60 := by
      have hsub : (harmonic (t - 1) : ℚ) ≤ harmonic 5 := by
        rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun _ _ _ ↦ by positivity
      have h5 : (harmonic 5 : ℚ) = 137 / 60 := by
        simp only [harmonic_succ, harmonic_zero]; norm_num
      have hq : ((harmonic (t - 1) : ℚ) : ℝ) ≤ ((137 / 60 : ℚ) : ℝ) :=
        Rat.cast_le.mpr (hsub.trans_eq h5)
      simpa using hq
    have hlog15 : (8 / 3 : ℝ) < Real.log ((l * r : ℕ) : ℝ) := by
      have hpow : (Real.exp 1) ^ 8 < ((l * r : ℕ) : ℝ) ^ 3 := by
        have h1 : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)
        have h2 : (2.72 : ℝ) ^ 8 < (15 : ℝ) ^ 3 := by norm_num
        have h3 : (15 : ℝ) ^ 3 ≤ ((l * r : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlr_ge15) 3
        linarith
      have hlog := Real.log_lt_log (pow_pos (Real.exp_pos 1) 8) hpow
      rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
      norm_num at hlog; rw [← Nat.cast_mul] at hlog; linarith
    have h2pi : 2 / Real.pi < 2 / 3 := by
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
    have hharm_nn : (0 : ℝ) ≤ (harmonic (t - 1) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  · have ht7 : 7 ≤ t := by omega
    have hlr_ge33 : 33 ≤ l * r := by
      by_cases hl5 : 5 ≤ l
      · by_cases hr5 : 5 ≤ r
        · by_cases hlt : l < r
          · have hr7 : 7 ≤ r := by obtain ⟨k, hk⟩ := hr_odd; omega
            nlinarith
          · have hl7 : 7 ≤ l := by obtain ⟨k, hk⟩ := hl_odd; omega
            nlinarith
        · have hr_eq : r = 3 := by obtain ⟨k, hk⟩ := hr_odd; omega
          subst hr_eq
          have hl8 : 8 ≤ l := by
            simp only [show 3 - 1 = 2 by rfl] at ht_le; omega
          have hl11 : 11 ≤ l := by
            have h9 : ¬ Nat.Prime 9 := by decide
            obtain ⟨k, hk⟩ := hl_odd
            by_contra hlt; have : l = 9 := by omega
            exact h9 (this ▸ hl)
          omega
      · have hl_eq : l = 3 := by obtain ⟨k, hk⟩ := hl_odd; omega
        subst hl_eq
        have hr8 : 8 ≤ r := by
          simp only [show 3 - 1 = 2 by rfl] at ht_le; omega
        have hr11 : 11 ≤ r := by
          have h9 : ¬ Nat.Prime 9 := by decide
          obtain ⟨k, hk⟩ := hr_odd
          by_contra hlt; have : r = 9 := by omega
          exact h9 (this ▸ hr)
        omega
    have hlog33 : (10 / 3 : ℝ) < Real.log ((l * r : ℕ) : ℝ) := by
      have hpow : (Real.exp 1) ^ 10 < ((l * r : ℕ) : ℝ) ^ 3 := by
        have h1 : (Real.exp 1) ^ 10 < (2.72 : ℝ) ^ 10 :=
          pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)
        have h2 : (2.72 : ℝ) ^ 10 < (33 : ℝ) ^ 3 := by norm_num
        have h3 : (33 : ℝ) ^ 3 ≤ ((l * r : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlr_ge33) 3
        linarith
      have hlog := Real.log_lt_log (pow_pos (Real.exp_pos 1) 10) hpow
      rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
      norm_num at hlog; rw [← Nat.cast_mul] at hlog; linarith
    have ht_half : (t : ℝ) ≤ ((l * r : ℕ) : ℝ) / 2 := by
      have hmul : (l - 1) * (r - 1) ≤ l * r := Nat.mul_le_mul (Nat.sub_le l 1) (Nat.sub_le r 1)
      have h2t : (2 * t : ℝ) ≤ ((l * r : ℕ) : ℝ) := by exact_mod_cast ht_le.trans hmul
      linarith
    have hharm_log : (harmonic (t - 1) : ℝ) ≤ 1 + Real.log ((l * r : ℕ) : ℝ) - Real.log 2 := by
      have h1 := harmonic_le_one_add_log (t - 1)
      have h2 : Real.log ((t - 1 : ℕ) : ℝ) ≤ Real.log (t : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le t 1)
      have h3 : Real.log (t : ℝ) ≤ Real.log (((l * r : ℕ) : ℝ) / 2) :=
        Real.log_le_log (Nat.cast_pos.mpr ht_pos) ht_half
      rw [Real.log_div (by positivity) (by norm_num)] at h3
      linarith
    have hlog2 : (0.69 : ℝ) < Real.log 2 := (by norm_num : (0.69 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
    have hmain : Real.pi + 2 * (1 + Real.log ((l * r : ℕ) : ℝ) - Real.log 2) ≤
        Real.pi * Real.log ((l * r : ℕ) : ℝ) := by nlinarith
    have hdiv : 1 + (2 / Real.pi) * (1 + Real.log ((l * r : ℕ) : ℝ) - Real.log 2) ≤
        Real.log ((l * r : ℕ) : ℝ) := by
      rw [show 1 + (2 / Real.pi) * (1 + Real.log ((l * r : ℕ) : ℝ) - Real.log 2) =
        (Real.pi + 2 * (1 + Real.log ((l * r : ℕ) : ℝ) - Real.log 2)) / Real.pi by
        field_simp]
      exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
    have hstep : (2 / Real.pi) * (harmonic (t - 1) : ℝ) ≤
        (2 / Real.pi) * (1 + Real.log ((l * r : ℕ) : ℝ) - Real.log 2) :=
      mul_le_mul_of_nonneg_left hharm_log (by positivity)
    linarith

/-- Main incomplete character sum bound (Lemma 4.6): for `m ≥ 1`, distinct odd primes `l, r`
coprime to `a_1 ⋯ a_m θ` with coprime multiplicative orders `multOrder l θ` and `multOrder r θ`,
and box lengths `L : Fin m → ℕ` with `Lmax = Finset.univ.sup L` and `t = multOrder (l * r) θ`,
`‖∑ k ∈ ∏ i, Icc 1 (L i), (jacobiSym (∑ i, a i * θ ^ k i) (l * r) : ℂ)‖ ≤`
`  (∏ i, L i) * t ^ (-(m : ℝ) + 1) * (l * r) ^ ((m - 1) / 2) +`
`    ((Lmax ^ (m - 1) * t ^ (-(m : ℝ) + 1) + 1) * (l * r) ^ ((m + 1) / 2) * (log (l * r)) ^ m)`. -/
theorem norm_sum_jacobi_incomplete_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℤ) {θ : ℤ}
    {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hlr : l ≠ r) (hl_odd : Odd l) (hr_odd : Odd r)
    (hcop_lr : Nat.Coprime (l * r) ((∏ i, a i) * θ).natAbs)
    (hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ)) (L : Fin m → ℕ) :
    let t := multOrder (l * r) θ
    let Lmax := (Finset.univ : Finset (Fin m)).sup L
    ‖∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L i)),
        (jacobiSym (∑ i, a i * θ ^ (k i)) (l * r) : ℂ)‖ ≤
      (∏ i : Fin m, (L i : ℝ)) * (t : ℝ) ^ (-(m : ℝ) + 1) *
          ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) +
        ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) *
          ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) *
          (Real.log ((l * r : ℕ) : ℝ)) ^ m := by
  classical
  dsimp only
  set t := multOrder (l * r) θ
  set Lmax := (Finset.univ : Finset (Fin m)).sup L
  have hlr_pos : 0 < l * r := Nat.mul_pos hl.pos hr.pos
  have hcop_θ : Nat.Coprime (l * r) θ.natAbs := (coprime_of_coprime_prod_mul hcop_lr).2
  have hcop_θl : Nat.Coprime l θ.natAbs := (Nat.coprime_mul_iff_left.mp hcop_θ).1
  have hcop_θr : Nat.Coprime r θ.natAbs := (Nat.coprime_mul_iff_left.mp hcop_θ).2
  have ht_pos : 0 < t := multOrder_pos_of_coprime hlr_pos hcop_θ
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht_le_half : 2 * t ≤ (l - 1) * (r - 1) := by
    have ht_eq : t = multOrder l θ * multOrder r θ :=
      multOrder_mul_of_coprime ((Nat.coprime_primes hl hr).mpr hlr) hcop_t
    have hdl : multOrder l θ ∣ l - 1 := by
      simpa [Nat.totient_prime hl] using multOrder_dvd_totient hl.pos hcop_θl
    have hdr : multOrder r θ ∣ r - 1 := by
      simpa [Nat.totient_prime hr] using multOrder_dvd_totient hr.pos hcop_θr
    have hl_sub_pos : 0 < l - 1 := by have := hl.two_le; omega
    have hr_sub_pos : 0 < r - 1 := by have := hr.two_le; omega
    have h2l : 2 ∣ l - 1 := by obtain ⟨k, hk⟩ := hl_odd; exact ⟨k, by omega⟩
    have h2r : 2 ∣ r - 1 := by obtain ⟨k, hk⟩ := hr_odd; exact ⟨k, by omega⟩
    rw [ht_eq]
    by_cases h2tl : 2 ∣ multOrder l θ
    · have hndvd : ¬ 2 ∣ multOrder r θ := fun h2tr ↦ by
        have h2g : 2 ∣ Nat.gcd (multOrder l θ) (multOrder r θ) := Nat.dvd_gcd h2tl h2tr
        rw [hcop_t.gcd_eq_one] at h2g; omega
      have hcop2 : Nat.Coprime (multOrder r θ) 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd |>.symm
      have hdr_half : multOrder r θ ∣ (r - 1) / 2 := by
        have hmul : multOrder r θ ∣ 2 * ((r - 1) / 2) := by
          rwa [Nat.mul_div_cancel' h2r]
        exact hcop2.dvd_of_dvd_mul_left hmul
      have hle_l : multOrder l θ ≤ l - 1 := Nat.le_of_dvd hl_sub_pos hdl
      have hle_r : multOrder r θ ≤ (r - 1) / 2 :=
        Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hr_sub_pos h2r) (by norm_num)) hdr_half
      have hmul_le : multOrder l θ * multOrder r θ ≤ (l - 1) * ((r - 1) / 2) :=
        Nat.mul_le_mul hle_l hle_r
      have h2eq : 2 * ((l - 1) * ((r - 1) / 2)) = (l - 1) * (r - 1) := by
        rw [← mul_assoc, mul_comm 2 (l - 1), mul_assoc, Nat.mul_div_cancel' h2r]
      omega
    · have hcop2 : Nat.Coprime (multOrder l θ) 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2tl |>.symm
      have hdl_half : multOrder l θ ∣ (l - 1) / 2 := by
        have hmul : multOrder l θ ∣ 2 * ((l - 1) / 2) := by
          rwa [Nat.mul_div_cancel' h2l]
        exact hcop2.dvd_of_dvd_mul_left hmul
      have hle_l : multOrder l θ ≤ (l - 1) / 2 :=
        Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hl_sub_pos h2l) (by norm_num)) hdl_half
      have hle_r : multOrder r θ ≤ r - 1 := Nat.le_of_dvd hr_sub_pos hdr
      have hmul_le : multOrder l θ * multOrder r θ ≤ ((l - 1) / 2) * (r - 1) :=
        Nat.mul_le_mul hle_l hle_r
      have h2eq : 2 * (((l - 1) / 2) * (r - 1)) = (l - 1) * (r - 1) := by
        rw [← mul_assoc, Nat.mul_div_cancel' h2l]
      omega
  set B_bound : ℝ := (2 / Real.pi) * (harmonic (t - 1) : ℝ)
  have hB_bound_nn : 0 ≤ B_bound := by
    refine mul_nonneg (by positivity) ?_
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1B_le_log : 1 + B_bound ≤ Real.log ((l * r : ℕ) : ℝ) :=
    one_add_two_div_pi_mul_harmonic_le_log hl hr hlr hl_odd hr_odd ht_pos ht_le_half
  let f : (Fin m → ℕ) → ℂ := fun k ↦ (jacobiSym (∑ i, a i * θ ^ (k i)) (l * r) : ℂ)
  have hf_per : ∀ k₁ k₂ : Fin m → ℕ, (∀ i, k₁ i ≡ k₂ i [MOD t]) → f k₁ = f k₂ := fun k₁ k₂ hk ↦
    congrArg Int.cast (jacobiSym.mod_left'
      (intModEq_sum univ fun i _ ↦ Int.ModEq.mul_left (a i) (pow_modEq_of_modEq_multOrder (hk i))))
  let c : Fin m → Fin t → ℂ := fun i b ↦
    (1 / (t : ℂ)) * ∑ u ∈ Finset.Icc 1 (L i), eExp (-(((b : ℕ) : ℝ) * (u : ℝ)) / (t : ℝ))
  let S : (Fin m → Fin t) → ℂ := fun b ↦
    ∑ x : Fin m → Finset.Icc 1 t,
      f (fun i ↦ (x i : ℕ)) * eExp ((∑ i, ((b i : ℕ) : ℤ) * (x i : ℕ) : ℤ) / (t : ℝ))
  let b0 : Fin m → Fin t := fun _ ↦ ⟨0, ht_pos⟩
  rw [sum_piFinset_Icc_fourier ht_pos hf_per L, ← add_sum_erase _ _ (mem_univ b0)]
  have hc0 : ∀ i : Fin m, ‖c i ⟨0, ht_pos⟩‖ = (L i : ℝ) / (t : ℝ) := fun i ↦ by
    simp [c, Nat.card_Icc, div_eq_inv_mul]
  have hterm0 : ‖(∏ i, c i (b0 i)) * S b0‖ ≤
      (∏ i : Fin m, (L i : ℝ)) * (t : ℝ) ^ (-(m : ℝ) + 1) *
        ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by
    rw [norm_mul, norm_prod, prod_congr rfl fun i _ ↦ hc0 i, prod_div_distrib, prod_const,
      card_univ, Fintype.card_fin]
    have hS0 : ‖S b0‖ ≤ (t : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) := by
      simpa [S, b0, f] using norm_sum_jacobi_exp_zero_le hm a hl hr hlr hl_odd hr_odd hcop_lr hcop_t
    refine (mul_le_mul_of_nonneg_left hS0 (by
      have : 0 ≤ ∏ i : Fin m, (L i : ℝ) := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      positivity)).trans_eq ?_
    have hrpow_t : (t : ℝ) / (t : ℝ) ^ m = (t : ℝ) ^ (-(m : ℝ) + 1) := by
      rw [show (t : ℝ) / (t : ℝ) ^ m = (t : ℝ) ^ (1 : ℝ) / (t : ℝ) ^ (m : ℝ) by
        rw [Real.rpow_one, Real.rpow_natCast], ← Real.rpow_sub ht_pos_R]; congr 1; ring
    rw [show (∏ i : Fin m, (L i : ℝ)) / (t : ℝ) ^ m *
        ((t : ℝ) * ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2)) =
      (∏ i : Fin m, (L i : ℝ)) * ((t : ℝ) / (t : ℝ) ^ m) *
        ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) by ring, hrpow_t]
  let A : Fin m → ℝ := fun i ↦ (L i : ℝ) / (t : ℝ)
  let B : Fin m → ℝ := fun i ↦ ∑ b ∈ (univ : Finset (Fin t)).erase ⟨0, ht_pos⟩, ‖c i b‖
  have hB_le : ∀ i : Fin m, B i ≤ B_bound := fun i ↦ by
    have hbij : B i = (1 / (t : ℝ)) * ∑ b ∈ Finset.Icc 1 (t - 1),
        ‖∑ u ∈ Finset.Icc 1 (L i), eExp (-((b : ℝ) * (u : ℝ)) / (t : ℝ))‖ := by
      dsimp [B, c]; rw [mul_sum]
      refine sum_bij (fun b _ ↦ b.1) (fun b hb ↦ mem_Icc.mpr (by
          have hne : b.1 ≠ 0 := fun h0 ↦ (mem_erase.mp hb).1 (Fin.ext h0)
          exact ⟨by omega, by omega⟩))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun b hb ↦ ⟨⟨b, by have := mem_Icc.mp hb; omega⟩,
          mem_erase.mpr ⟨fun h0 ↦ by
            have h0v : b = 0 := congrArg Fin.val h0
            have := (mem_Icc.mp hb).1; omega, mem_univ _⟩, rfl⟩)
        fun _ _ ↦ by simp [one_div]
    rw [hbij]; exact sum_nonzero_fourier_coeff_le ht_pos (L i)
  have hsum_coeff : ∑ b ∈ (univ : Finset (Fin m → Fin t)).erase b0, ∏ i, ‖c i (b i)‖ =
      ∑ I ∈ (univ : Finset (Fin m)).powerset.erase ∅,
        (∏ i ∈ I, B i) * (∏ i ∈ univ \ I, A i) := by
    have htotal : ∑ b : Fin m → Fin t, ∏ i, ‖c i (b i)‖ = ∏ i : Fin m, (B i + A i) := by
      rw [← Fintype.prod_sum (fun i b ↦ ‖c i b‖)]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← add_sum_erase _ _ (mem_univ (⟨0, ht_pos⟩ : Fin t)), add_comm, hc0 i]
    have hprod_add : ∏ i : Fin m, (B i + A i) =
        ∑ I ∈ (univ : Finset (Fin m)).powerset, (∏ i ∈ I, B i) * (∏ i ∈ univ \ I, A i) :=
      Finset.prod_add B A univ
    have hb0_prod : ∏ i : Fin m, ‖c i (b0 i)‖ =
        (∏ i ∈ (∅ : Finset (Fin m)), B i) * (∏ i ∈ univ \ ∅, A i) := by
      simp [b0, hc0, A]
    have h1 := add_sum_erase (univ : Finset (Fin m → Fin t))
      (fun b ↦ ∏ i, ‖c i (b i)‖) (mem_univ b0)
    have h2 := add_sum_erase (univ : Finset (Fin m)).powerset
      (fun I ↦ (∏ i ∈ I, B i) * (∏ i ∈ univ \ I, A i)) (mem_powerset.mpr (empty_subset univ))
    linarith
  have hcoeff_bound : ∑ b ∈ (univ : Finset (Fin m → Fin t)).erase b0, ∏ i, ‖c i (b i)‖ ≤
      ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) *
        (Real.log ((l * r : ℕ) : ℝ)) ^ m := by
    rw [hsum_coeff]
    have hterm_I : ∀ I ∈ (univ : Finset (Fin m)).powerset.erase ∅,
        (∏ i ∈ I, B i) * (∏ i ∈ univ \ I, A i) ≤
          B_bound ^ I.card * ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) := fun I hI ↦ by
      have hI_pos : 1 ≤ I.card := Nat.one_le_iff_ne_zero.mpr
        (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hI).1))
      have hcard_compl : (univ \ I).card ≤ m - 1 := by
        rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]; omega
      have hB_prod : ∏ i ∈ I, B i ≤ B_bound ^ I.card :=
        (prod_le_prod₀ (fun i _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) fun i _ ↦ hB_le i).trans_eq
          (prod_const B_bound)
      have hA_prod : ∏ i ∈ univ \ I, A i ≤
          (Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1 := by
        set x : ℝ := (Lmax : ℝ) / (t : ℝ)
        have h1 : ∏ i ∈ univ \ I, A i ≤ x ^ (univ \ I).card := by
          calc ∏ i ∈ univ \ I, A i
            _ ≤ ∏ _i ∈ univ \ I, x := prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
                  div_le_div_of_nonneg_right
                    (by exact_mod_cast Finset.le_sup (f := L) (mem_univ i)) ht_pos_R.le
            _ = x ^ (univ \ I).card := by rw [prod_const]
        have hx_nn : 0 ≤ x := by positivity
        have h2 : x ^ (univ \ I).card ≤ x ^ (m - 1) + 1 := by
          by_cases hx1 : x ≤ 1
          · linarith [pow_le_one₀ hx_nn hx1 (n := (univ \ I).card), pow_nonneg hx_nn (m - 1)]
          · push Not at hx1; linarith [pow_le_pow_right₀ hx1.le hcard_compl]
        refine (h1.trans h2).trans_eq ?_
        have hrpow_t : ((t : ℝ) ^ (m - 1))⁻¹ = (t : ℝ) ^ (-(m : ℝ) + 1) := by
          rw [← Real.rpow_natCast (t : ℝ) (m - 1), ← Real.rpow_neg ht_pos_R.le,
            Nat.cast_sub hm, Nat.cast_one]; congr 1; ring
        dsimp [x]; rw [div_pow, div_eq_mul_inv, hrpow_t]
      exact mul_le_mul hB_prod hA_prod (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hpow_sum : ∑ I ∈ (univ : Finset (Fin m)).powerset.erase ∅, B_bound ^ I.card ≤
        (1 + B_bound) ^ m := by
      calc ∑ I ∈ (univ : Finset (Fin m)).powerset.erase ∅, B_bound ^ I.card
        _ ≤ ∑ I ∈ (univ : Finset (Fin m)).powerset, B_bound ^ I.card :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
        _ = ∑ I ∈ (univ : Finset (Fin m)).powerset,
              (∏ _i ∈ I, B_bound) * (∏ _i ∈ univ \ I, (1 : ℝ)) := by
              refine sum_congr rfl fun I _ ↦ by simp
        _ = ∏ _i : Fin m, (B_bound + 1) :=
              (Finset.prod_add (fun _ ↦ B_bound) (fun _ ↦ (1 : ℝ)) univ).symm
        _ = (1 + B_bound) ^ m := by rw [prod_const, card_univ, Fintype.card_fin, add_comm]
    calc _ ≤ ∑ I ∈ (univ : Finset (Fin m)).powerset.erase ∅,
            B_bound ^ I.card * ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) :=
          sum_le_sum hterm_I
      _ = (∑ I ∈ (univ : Finset (Fin m)).powerset.erase ∅, B_bound ^ I.card) *
            ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) := (sum_mul _ _ _).symm
      _ ≤ (1 + B_bound) ^ m * ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) :=
          mul_le_mul_of_nonneg_right hpow_sum (by positivity)
      _ ≤ (Real.log ((l * r : ℕ) : ℝ)) ^ m *
            ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1B_le_log m) (by positivity)
      _ = ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) *
            (Real.log ((l * r : ℕ) : ℝ)) ^ m := mul_comm _ _
  have htail : ‖∑ b ∈ (univ : Finset (Fin m → Fin t)).erase b0, (∏ i, c i (b i)) * S b‖ ≤
      ((Lmax : ℝ) ^ (m - 1) * (t : ℝ) ^ (-(m : ℝ) + 1) + 1) *
        ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) * (Real.log ((l * r : ℕ) : ℝ)) ^ m := by
    calc _ ≤ ∑ b ∈ (univ : Finset (Fin m → Fin t)).erase b0, ‖(∏ i, c i (b i)) * S b‖ :=
          norm_sum_le _ _
      _ ≤ (∑ b ∈ (univ : Finset (Fin m → Fin t)).erase b0, ∏ i, ‖c i (b i)‖) *
            ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) := by
          rw [sum_mul]
          refine sum_le_sum fun b _ ↦ ?_
          rw [norm_mul, norm_prod]
          exact mul_le_mul_of_nonneg_left
            (norm_sum_jacobi_exp_le hm a (fun i ↦ (b i : ℕ)) hl hr hlr hl_odd hr_odd hcop_lr hcop_t)
            (prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcoeff_bound (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (add_le_add hterm0 htail)

end IncompleteSums

end Papers.arxiv_2102_01949
