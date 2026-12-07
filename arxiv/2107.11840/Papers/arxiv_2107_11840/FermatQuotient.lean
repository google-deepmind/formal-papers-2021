module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiong Chen, Ana I. Gómez, Domingo
   Gómez-Pérez, Andrew Tirkel, "Correlation, Linear Complexity, Maximum order Complexity on
   Families of binary Sequences", arXiv:2107.11840 (v1), https://arxiv.org/abs/2107.11840.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fermat Quotient Threshold Sequences and Discrete Fourier Spectrum

This module formalizes the Fermat quotient modulo $p$, the associated binary threshold sequence
$\mathcal{E} = (e_u)_{u=0}^\infty$, its discrete Fourier expansion, Parseval identity, and
$\ell^1$ spectral norm bounds for `arXiv:2107.11840v1`.

## Main declarations

- `Papers.arxiv_2107_11840.fermatQuotient`: Fermat quotient $q_p(u) \in \{0, \dots, p - 1\}$
  modulo $p$, with `fermatQuotient_lt`, `fermatQuotient_mul_prime`,
  `fermatQuotient_add_mul_prime`, and `fermatQuotient_periodic`.
- `Papers.arxiv_2107_11840.fermatThresholdSeq`: binary threshold sequence
  $e_u = \mathbf{1}_{q_p(u) / p \ge 1/2}$, with `fermatThresholdSeq_periodic` and
  `fermatThresholdSeq_zero_one`.
- `Papers.arxiv_2107_11840.thresholdFourierCoeff`: discrete Fourier coefficients of
  $(-1)^{e_u}$ in $q_p(u) \bmod p$, with Fourier inversion
  `neg_one_pow_fermatThresholdSeq_eq_fourier`, Parseval identity
  `sum_norm_sq_thresholdFourierCoeff`, and $\ell^1$ bounds `sum_norm_thresholdFourierCoeff_le`
  and `sum_norm_thresholdFourierCoeff_le_of_thirteen_le`.

## Source correspondence

`main.tex` (`arXiv:2107.11840v1`, Section 3, "Fermat quotient threshold sequence"):
- Fermat quotient $q_p(u)$: `fermatQuotient`, `fermatQuotient_lt`, `fermatQuotient_mul_prime`,
  `fermatQuotient_add_mul_prime`, `fermatQuotient_periodic`.
- Binary threshold sequence $\mathcal{E} = (e_n)_{n=0}^\infty$: `fermatThresholdSeq`,
  `fermatThresholdSeq_periodic`, `fermatThresholdSeq_zero_one`.
-/

public section

namespace Papers.arxiv_2107_11840

/-! ### Elementary Logarithm Lower Bounds -/

section LogBounds

private lemma one_div_add_one_lt_log_add_one_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hx1)
    ((div_lt_one hx1).mpr (lt_add_one x)).ne
  have hsub : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  rw [Real.log_div hx.ne' hx1.ne', hsub] at hlt; linarith

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h56 := one_div_add_one_lt_log_add_one_sub_log (x := 5) (by norm_num)
  have hpow : Real.log (((6 : ℝ) / 5) ^ 6) < Real.log 3 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h56 hpow; linarith

private lemma thirtyTwo_div_twentyOne_lt_log_five : (32 : ℝ) / 21 < Real.log 5 := by
  have h20 := one_div_add_one_lt_log_add_one_sub_log (x := 20) (by norm_num)
  have hpow : Real.log (((21 : ℝ) / 20) ^ 32) < Real.log 5 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h20 hpow; linarith

private lemma thirtyTwo_div_thirteen_lt_log_thirteen : (32 : ℝ) / 13 < Real.log 13 := by
  have h25 := one_div_add_one_lt_log_add_one_sub_log (x := 25) (by norm_num)
  have hpow : Real.log (((26 : ℝ) / 25) ^ 64) < Real.log 13 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at h25 hpow; linarith

end LogBounds

/-! ### Fermat Quotient Modulo `p` -/

section FermatQuotient

/-- The Fermat quotient $q_p(u) \in \{0, \dots, p - 1\}$ of an integer $u$ modulo $p$, defined as
$((u^{p - 1} - 1) / p) \bmod p$ when $p \nmid u$, and $0$ when $p \mid u$. -/
def fermatQuotient (p : ℕ) (u : ℤ) : ℕ :=
  if (p : ℤ) ∣ u then 0 else (((u ^ (p - 1) - 1) / (p : ℤ)) % (p : ℤ)).toNat

/-- Definitional unfolding for `fermatQuotient`. -/
theorem fermatQuotient_def (p : ℕ) (u : ℤ) :
    fermatQuotient p u =
      if (p : ℤ) ∣ u then 0 else (((u ^ (p - 1) - 1) / (p : ℤ)) % (p : ℤ)).toNat := by
  unfold fermatQuotient; rfl

/-- When $p \mid u$ in $\mathbb{Z}$, `fermatQuotient p u` vanishes. -/
theorem fermatQuotient_of_dvd {p : ℕ} {u : ℤ} (hu : (p : ℤ) ∣ u) : fermatQuotient p u = 0 := by
  rw [fermatQuotient_def, ite_eq_left hu]

/-- At $u = 0$, `fermatQuotient p 0 = 0`. -/
@[simp]
theorem fermatQuotient_zero (p : ℕ) : fermatQuotient p 0 = 0 :=
  fermatQuotient_of_dvd (dvd_zero (p : ℤ))

/-- At $u = 1$, `fermatQuotient p 1 = 0`. -/
@[simp]
theorem fermatQuotient_one (p : ℕ) : fermatQuotient p 1 = 0 := by
  rw [fermatQuotient_def]; split_ifs <;> simp

/-- For every positive integer $p$ and $u \in \mathbb{Z}$, `fermatQuotient p u < p`. -/
theorem fermatQuotient_lt {p : ℕ} (hp : 0 < p) (u : ℤ) : fermatQuotient p u < p := by
  rw [fermatQuotient_def]
  split_ifs
  · exact hp
  · have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
    exact (Int.toNat_lt (Int.emod_nonneg _ hp_pos.ne')).mpr (Int.emod_lt_of_pos _ hp_pos)

/-- For every integer $k$, `fermatQuotient p (k * p) = 0`. -/
@[simp]
theorem fermatQuotient_mul_prime (p : ℕ) (k : ℤ) : fermatQuotient p (k * p) = 0 :=
  fermatQuotient_of_dvd (dvd_mul_left (p : ℤ) k)

private lemma intCast_fermatQuotient_eq {p : ℕ} [Fact p.Prime] {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    (fermatQuotient p u : ZMod p) = ((((u ^ (p - 1) - 1) / (p : ℤ) : ℤ) : ZMod p)) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  rw [fermatQuotient_def, ite_eq_right hu]
  set m : ℤ := (u ^ (p - 1) - 1) / (p : ℤ)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m hp_pos.ne'), ZMod.intCast_mod]

private lemma add_mul_pow_sub_one {p : ℕ} (hp : 2 ≤ p) (x y : ℤ) :
    ∃ R : ℤ, (x + (p : ℤ) * y) ^ (p - 1) - 1 =
      (x ^ (p - 1) - 1) + (p : ℤ) * (((p - 1 : ℕ) : ℤ) * x ^ (p - 2) * y + (p : ℤ) * R) := by
  set m : ℕ := p - 1
  have hm_pos : 1 ≤ m := by omega
  let f : ℕ → ℤ := fun j ↦ ((p : ℤ) * y) ^ j * x ^ (m - j) * (m.choose j : ℤ)
  have hexp : (x + (p : ℤ) * y) ^ m = ∑ j ∈ Finset.range (m + 1), f j := by rw [add_comm, add_pow]
  rw [Finset.sum_range_succ'] at hexp
  have hf0 : f 0 = x ^ m := by dsimp [f]; simp
  have hsum1 : (∑ j ∈ Finset.range m, f (j + 1)) =
      (∑ j ∈ Finset.range (m - 1), f (j + 2)) + f 1 := by
    rw [← Nat.sub_add_cancel hm_pos, Finset.sum_range_succ']; simp only [Nat.add_sub_cancel]
  have hf1 : f 1 = (p : ℤ) * ((m : ℤ) * x ^ (p - 2) * y) := by
    dsimp [f]; rw [show p - 2 = m - 1 by omega]; simp only [pow_one, Nat.choose_one_right]; ring
  let R : ℤ := ∑ j ∈ Finset.range (m - 1),
    (p : ℤ) ^ j * y ^ (j + 2) * x ^ (m - (j + 2)) * (m.choose (j + 2) : ℤ)
  have hrem : (∑ j ∈ Finset.range (m - 1), f (j + 2)) = (p : ℤ) ^ 2 * R := by
    dsimp [R]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
  refine ⟨R, ?_⟩
  rw [hf0, hsum1, hf1, hrem] at hexp; linarith

/-- Linearity of the Fermat quotient modulo $p$ along cosets $x + p y$: for every prime $p$ and all
$x, y \in \mathbb{Z}$, $q_p(x + p y) \equiv q_p(x) - x^{-1} y \pmod p$ in $\mathbb{Z}/p\mathbb{Z}$
(with $0^{-1} = 0$ when $p \mid x$). -/
theorem fermatQuotient_add_mul_prime {p : ℕ} [Fact p.Prime] (x y : ℤ) :
    (fermatQuotient p (x + (p : ℤ) * y) : ZMod p) =
      (fermatQuotient p x : ZMod p) - (x : ZMod p)⁻¹ * (y : ZMod p) := by
  have hp : p.Prime := Fact.out
  by_cases hx : (p : ℤ) ∣ x
  · have hxy : (p : ℤ) ∣ x + (p : ℤ) * y := dvd_add hx (dvd_mul_right (p : ℤ) y)
    have hxZ : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx
    rw [fermatQuotient_of_dvd hxy, fermatQuotient_of_dvd hx, hxZ, inv_zero, zero_mul, sub_zero]
  · have hxy : ¬ (p : ℤ) ∣ x + (p : ℤ) * y := fun hdvd ↦
      hx (by simpa using dvd_sub hdvd (dvd_mul_right (p : ℤ) y))
    rw [intCast_fermatQuotient_eq hxy, intCast_fermatQuotient_eq hx]
    have hxZ : (x : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
    have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxZ
    have hdvd_x : (p : ℤ) ∣ x ^ (p - 1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hflt, sub_self]
    set q : ℤ := (x ^ (p - 1) - 1) / (p : ℤ)
    obtain ⟨R, hR⟩ := add_mul_pow_sub_one hp.two_le x y
    have hdiv_xy : ((x + (p : ℤ) * y) ^ (p - 1) - 1) / (p : ℤ) =
        q + ((p - 1 : ℕ) : ℤ) * x ^ (p - 2) * y + (p : ℤ) * R := by
      have hnum : (x + (p : ℤ) * y) ^ (p - 1) - 1 =
          (p : ℤ) * (q + ((p - 1 : ℕ) : ℤ) * x ^ (p - 2) * y + (p : ℤ) * R) := by
        rw [hR, (Int.mul_ediv_cancel' hdvd_x).symm]; ring
      rw [hnum, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    rw [hdiv_xy]; push_cast
    have hmZ : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hx_inv : (x : ZMod p) ^ (p - 2) = (x : ZMod p)⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega, hflt]
    rw [ZMod.natCast_self, zero_mul, add_zero, hmZ, hx_inv]; ring

/-- Integer $p^2$-periodicity of `fermatQuotient p`. -/
theorem fermatQuotient_add_prime_sq (p : ℕ) [Fact p.Prime] (u : ℤ) :
    fermatQuotient p (u + (p : ℤ) ^ 2) = fermatQuotient p u := by
  have hp : p.Prime := Fact.out
  have hcast : (fermatQuotient p (u + (p : ℤ) ^ 2) : ZMod p) = (fermatQuotient p u : ZMod p) := by
    rw [sq, fermatQuotient_add_mul_prime u (p : ℤ), Int.cast_natCast, ZMod.natCast_self, mul_zero,
      sub_zero]
  have hval := congr_arg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (fermatQuotient_lt hp.pos _),
    ZMod.val_natCast_of_lt (fermatQuotient_lt hp.pos _)] at hval

/-- For every prime $p$, the natural-number sequence $n \mapsto q_p(n)$ is $p^2$-periodic. -/
theorem fermatQuotient_periodic (p : ℕ) [Fact p.Prime] :
    Function.Periodic (fun n : ℕ ↦ fermatQuotient p n) (p ^ 2) := fun n ↦ by
  have h := fermatQuotient_add_prime_sq p (n : ℤ); push_cast at h ⊢; exact h

end FermatQuotient

/-! ### Binary Threshold Sequence -/

section ThresholdSequence

/-- The binary Fermat quotient threshold sequence $\mathcal{E} = (e_u)_{u=0}^\infty$, defined by
$e_u = 1$ if $q_p(u) / p \ge 1/2$ (equivalently $p \le 2 q_p(u)$) and $e_u = 0$ otherwise. -/
def fermatThresholdSeq (p : ℕ) (u : ℕ) : Fin 2 :=
  if p ≤ 2 * fermatQuotient p u then 1 else 0

/-- Definitional unfolding for `fermatThresholdSeq`. -/
theorem fermatThresholdSeq_def (p : ℕ) (u : ℕ) :
    fermatThresholdSeq p u = if p ≤ 2 * fermatQuotient p u then 1 else 0 := by
  unfold fermatThresholdSeq; rfl

/-- For every prime $p$, the binary threshold sequence `fermatThresholdSeq p` is $p^2$-periodic. -/
theorem fermatThresholdSeq_periodic (p : ℕ) [Fact p.Prime] :
    Function.Periodic (fermatThresholdSeq p) (p ^ 2) := fun u ↦ by
  simp only [fermatThresholdSeq_def, fermatQuotient_periodic p u]

/-- For every $p \ge 1$, the initial values of `fermatThresholdSeq p` at $0$ and $1$ are
both $0$. -/
theorem fermatThresholdSeq_zero_one {p : ℕ} (hp : 1 ≤ p) :
    fermatThresholdSeq p 0 = 0 ∧ fermatThresholdSeq p 1 = 0 := by
  simp only [fermatThresholdSeq_def, Nat.cast_zero, fermatQuotient_zero, Nat.cast_one,
    fermatQuotient_one, mul_zero]
  have hnot : ¬ p ≤ 0 := by omega
  simp [hnot]

end ThresholdSequence

/-! ### Discrete Fourier Expansion, Parseval Identity, and $\ell^1$ Norm Bound -/

section DiscreteFourier

/-- Sign map on $\mathbb{Z}/p\mathbb{Z}$ sending $z$ to $-1$ if $p \le 2 z.\mathrm{val}$ and $+1$
otherwise. -/
def fermatThresholdSign (p : ℕ) (z : ZMod p) : ℂ :=
  if p ≤ 2 * z.val then -1 else 1

/-- Definitional unfolding for `fermatThresholdSign`. -/
theorem fermatThresholdSign_def (p : ℕ) (z : ZMod p) :
    fermatThresholdSign p z = if p ≤ 2 * z.val then -1 else 1 := by
  unfold fermatThresholdSign; rfl

private lemma fermatThresholdSign_sq (p : ℕ) (z : ZMod p) : fermatThresholdSign p z ^ 2 = 1 := by
  rw [fermatThresholdSign_def]; split_ifs <;> norm_num

private lemma star_fermatThresholdSign (p : ℕ) (z : ZMod p) :
    star (fermatThresholdSign p z) = fermatThresholdSign p z := by
  rw [fermatThresholdSign_def]; split_ifs <;> norm_num

private lemma neg_one_pow_fermatThresholdSeq {p : ℕ} (hp : 0 < p) (u : ℕ) :
    (-1 : ℂ) ^ (fermatThresholdSeq p u : ℕ) =
      fermatThresholdSign p (fermatQuotient p (u : ℤ) : ZMod p) := by
  have hlt := fermatQuotient_lt hp (u : ℤ)
  rw [fermatThresholdSeq_def, fermatThresholdSign_def, ZMod.val_natCast_of_lt hlt]
  split_ifs <;> norm_num

/-- Discrete Fourier coefficient of `fermatThresholdSign p` at frequency
$h \in \mathbb{Z}/p\mathbb{Z}$, given by
$\widehat{g}(h) = \frac{1}{p} \sum_{z \in \mathbb{Z}/p\mathbb{Z}} g(z) \psi_p(-h z)$. -/
noncomputable def thresholdFourierCoeff (p : ℕ) [NeZero p] (h : ZMod p) : ℂ :=
  (1 / (p : ℂ)) * ∑ z : ZMod p, fermatThresholdSign p z * ZMod.stdAddChar (-h * z)

/-- Definitional unfolding for `thresholdFourierCoeff`. -/
theorem thresholdFourierCoeff_def (p : ℕ) [NeZero p] (h : ZMod p) :
    thresholdFourierCoeff p h =
      (1 / (p : ℂ)) * ∑ z : ZMod p, fermatThresholdSign p z * ZMod.stdAddChar (-h * z) := by
  unfold thresholdFourierCoeff; rfl

private lemma star_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe (ZMod.toCircle x)
  have hne : ZMod.stdAddChar x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hmul_star : ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have hmul_neg : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_neg.symm)

private lemma sum_stdAddChar_mul_eq_ite {p : ℕ} [NeZero p] (x : ZMod p) :
    (∑ j : ZMod p, ZMod.stdAddChar (j * x)) = if x = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) x (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h; exact h.trans (by split_ifs <;> simp)

private lemma one_div_mul_sum_stdAddChar_mul_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    (1 / (p : ℂ)) * (∑ j : ZMod p, ZMod.stdAddChar (j * (a - b))) =
      if a = b then 1 else 0 := by
  rw [sum_stdAddChar_mul_eq_ite (a - b)]
  simp only [sub_eq_zero]
  split_ifs
  · exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p))
  · exact mul_zero _

/-- Discrete Fourier inversion on $\mathbb{Z}/p\mathbb{Z}$ for `fermatThresholdSign p`. -/
theorem sum_thresholdFourierCoeff_mul_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) :
    ∑ h : ZMod p, thresholdFourierCoeff p h * ZMod.stdAddChar (h * x) =
      fermatThresholdSign p x := by
  simp_rw [thresholdFourierCoeff_def, mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  have hterm : ∀ z : ZMod p,
      (∑ h : ZMod p, (1 / (p : ℂ)) * (fermatThresholdSign p z *
        (ZMod.stdAddChar (-h * z) * ZMod.stdAddChar (h * x)))) =
        if z = x then fermatThresholdSign p z else 0 := fun z ↦ by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsum : (∑ h : ZMod p, ZMod.stdAddChar (-h * z) * ZMod.stdAddChar (h * x)) =
        ∑ h : ZMod p, ZMod.stdAddChar (h * (x - z)) :=
      Finset.sum_congr rfl fun h _ ↦ by rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hsum, mul_left_comm, one_div_mul_sum_stdAddChar_mul_sub x z]
    by_cases hzx : z = x
    · rw [ite_eq_left hzx.symm, ite_eq_left hzx, mul_one]
    · rw [ite_eq_right (Ne.symm hzx), ite_eq_right hzx, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]

/-- Discrete Fourier expansion of $(-1)^{e_u}$ in $q_p(u) \bmod p$. -/
theorem neg_one_pow_fermatThresholdSeq_eq_fourier {p : ℕ} [NeZero p] (u : ℕ) :
    (-1 : ℂ) ^ (fermatThresholdSeq p u : ℕ) =
      ∑ h : ZMod p, thresholdFourierCoeff p h *
        ZMod.stdAddChar (h * (fermatQuotient p (u : ℤ) : ZMod p)) := by
  rw [neg_one_pow_fermatThresholdSeq (Nat.pos_of_ne_zero (NeZero.ne p)) u,
    ← sum_thresholdFourierCoeff_mul_stdAddChar]

/-- Parseval identity for the discrete Fourier coefficients of `fermatThresholdSign p`:
$\sum_{h \in \mathbb{Z}/p\mathbb{Z}} \|\widehat{g}(h)\|^2 = 1$. -/
theorem sum_norm_sq_thresholdFourierCoeff {p : ℕ} [NeZero p] :
    ∑ h : ZMod p, ‖thresholdFourierCoeff p h‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective; push_cast
  have hinv_star : star (1 / (p : ℂ)) = 1 / (p : ℂ) := by
    rw [one_div, star_inv₀, star_natCast, ← one_div]
  have hterm : ∀ h : ZMod p,
      ((‖thresholdFourierCoeff p h‖ : ℂ) ^ 2) =
        ((1 / (p : ℂ)) * ∑ z₁ : ZMod p, fermatThresholdSign p z₁ * ZMod.stdAddChar (-h * z₁)) *
        ((1 / (p : ℂ)) * ∑ z₂ : ZMod p, fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂)) :=
    fun h ↦ by
      have hstar :
          star (thresholdFourierCoeff p h) =
            (1 / (p : ℂ)) * ∑ z₂ : ZMod p, fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂) := by
        rw [thresholdFourierCoeff_def, star_mul', hinv_star, star_sum]
        congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [star_mul', star_fermatThresholdSign, star_stdAddChar, neg_mul_eq_neg_mul, neg_neg]
      calc ((‖thresholdFourierCoeff p h‖ : ℂ) ^ 2)
          = (Complex.normSq (thresholdFourierCoeff p h) : ℂ) := by
            rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        _ = thresholdFourierCoeff p h * star (thresholdFourierCoeff p h) := by
            rw [RCLike.star_def, Complex.mul_conj]
        _ = _ := by rw [hstar, ← thresholdFourierCoeff_def]
  simp_rw [hterm]
  have hexpand : ∀ h : ZMod p,
      ((1 / (p : ℂ)) * ∑ z₁ : ZMod p, fermatThresholdSign p z₁ * ZMod.stdAddChar (-h * z₁)) *
      ((1 / (p : ℂ)) * ∑ z₂ : ZMod p, fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂)) =
      ∑ z₁ : ZMod p, ∑ z₂ : ZMod p,
        (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * (ZMod.stdAddChar (-h * z₁) *
          ((1 / (p : ℂ)) * (fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂))))) := fun h ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z₂ _ ↦ by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hreorg : ∀ z₁ : ZMod p,
      (∑ h : ZMod p, ∑ z₂ : ZMod p,
        (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * (ZMod.stdAddChar (-h * z₁) *
          ((1 / (p : ℂ)) * (fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂)))))) =
      (1 / (p : ℂ)) := fun z₁ ↦ by
    rw [Finset.sum_comm]
    have hinner : ∀ z₂ : ZMod p,
        (∑ h : ZMod p,
          (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * (ZMod.stdAddChar (-h * z₁) *
            ((1 / (p : ℂ)) * (fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂)))))) =
          if z₂ = z₁ then (1 / (p : ℂ)) * fermatThresholdSign p z₁ ^ 2 else 0 := fun z₂ ↦ by
      have hfac : ∀ h : ZMod p,
          (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * (ZMod.stdAddChar (-h * z₁) *
            ((1 / (p : ℂ)) * (fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂))))) =
          (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * fermatThresholdSign p z₂) *
            ((1 / (p : ℂ)) * ZMod.stdAddChar (h * (z₂ - z₁))) := fun h ↦ by
        have hadd : (ZMod.stdAddChar (-h * z₁) : ℂ) * ZMod.stdAddChar (h * z₂) =
            ZMod.stdAddChar (h * (z₂ - z₁)) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        calc (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * (ZMod.stdAddChar (-h * z₁) *
              ((1 / (p : ℂ)) * (fermatThresholdSign p z₂ * ZMod.stdAddChar (h * z₂)))))
            = (1 / (p : ℂ)) * (fermatThresholdSign p z₁ * fermatThresholdSign p z₂) *
              ((1 / (p : ℂ)) * (ZMod.stdAddChar (-h * z₁) * ZMod.stdAddChar (h * z₂))) := by ring
          _ = _ := by rw [hadd]
      simp_rw [hfac, ← Finset.mul_sum, one_div_mul_sum_stdAddChar_mul_sub z₂ z₁]
      split_ifs with h12
      · rw [h12, sq]; ring
      · simp
    simp_rw [hinner, Finset.sum_ite_eq' Finset.univ z₁, ite_eq_left (Finset.mem_univ z₁),
      fermatThresholdSign_sq, mul_one]
  simp_rw [hreorg, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p))

private lemma sum_zmod_eq_sum_range {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (F : ZMod p → M) :
    (∑ z : ZMod p, F z) = ∑ r ∈ Finset.range p, F (r : ZMod p) :=
  Finset.sum_bij (fun (z : ZMod p) _ ↦ z.val) (fun z _ ↦ Finset.mem_range.mpr (ZMod.val_lt z))
    (fun _ _ _ _ h ↦ ZMod.val_injective p h)
    (fun r hr ↦ ⟨(r : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
    (fun z _ ↦ by rw [ZMod.natCast_zmod_val])

/-- Symmetry of the Fourier coefficient norm under negation. -/
theorem norm_thresholdFourierCoeff_neg {p : ℕ} [NeZero p] (h : ZMod p) :
    ‖thresholdFourierCoeff p (-h)‖ = ‖thresholdFourierCoeff p h‖ := by
  have hconj : thresholdFourierCoeff p (-h) = star (thresholdFourierCoeff p h) := by
    rw [thresholdFourierCoeff_def, thresholdFourierCoeff_def, star_mul', star_sum,
      one_div, star_inv₀, star_natCast, ← one_div]
    congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [star_mul', star_fermatThresholdSign, star_stdAddChar, neg_mul_eq_neg_mul, neg_neg]
  rw [hconj, norm_star]

/-- Zero-frequency Fourier coefficient of `fermatThresholdSign p` for odd `p`. -/
theorem thresholdFourierCoeff_zero_of_odd {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) :
    thresholdFourierCoeff p 0 = 1 / (p : ℂ) := by
  set k : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  rw [thresholdFourierCoeff_def, sum_zmod_eq_sum_range]
  have hzero : ∀ r : ℕ, ZMod.stdAddChar (-(0 : ZMod p) * (r : ZMod p)) = 1 := fun r ↦ by
    rw [neg_zero, zero_mul, AddChar.map_zero_eq_one]
  simp_rw [hzero, mul_one]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ p)]
  have hterm1 : ∀ r ∈ Finset.range (k + 1), fermatThresholdSign p (r : ZMod p) = 1 := fun r hr ↦ by
    rw [Finset.mem_range] at hr
    rw [fermatThresholdSign_def, ZMod.val_natCast_of_lt (by omega), ite_eq_right (by omega)]
  have hterm2 : ∀ r ∈ Finset.Ico (k + 1) p, fermatThresholdSign p (r : ZMod p) = -1 := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    rw [fermatThresholdSign_def, ZMod.val_natCast_of_lt hr.2, ite_eq_left (by omega)]
  have hlow : (∑ r ∈ Finset.range (k + 1), fermatThresholdSign p (r : ZMod p)) =
      ((k + 1 : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hhigh : (∑ r ∈ Finset.Ico (k + 1) p, fermatThresholdSign p (r : ZMod p)) =
      -((k : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hterm2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show p - (k + 1) = k by omega, mul_neg_one]
  have hpC : (p : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast hp_eq
  rw [hlow, hhigh, hpC]; push_cast; ring

private lemma norm_exp_neg_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hfactor : Complex.exp (-Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) =
        -Complex.I * (θ : ℂ) by push_cast; ring,
      show -Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]
  have hsin : Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = -2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      mul_comm Complex.I ((θ / 2 : ℝ) : ℂ), Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_norm : ‖Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have htwo_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hfactor, hsin, norm_mul, hexp_norm, one_mul, norm_mul, norm_mul, norm_neg, htwo_norm,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have h := norm_exp_neg_I_mul_sub_one (-θ)
  rwa [show -Complex.I * ((-θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) by push_cast; ring,
    neg_div, Real.sin_neg, abs_neg] at h

private lemma thresholdFourierCoeff_natCast_eq_geom {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    thresholdFourierCoeff p (j : ZMod p) =
      (2 / (p : ℂ)) * ((ZMod.stdAddChar (-(j : ZMod p)) ^ ((p - 1) / 2 + 1) - 1) /
        (ZMod.stdAddChar (-(j : ZMod p)) - 1)) := by
  set k : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  have hjZ_ne : (j : ZMod p) ≠ 0 := fun h0 ↦ by
    have hval := congr_arg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hjp, ZMod.val_zero] at hval; omega
  have hfull : (∑ r ∈ Finset.range p, ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p))) = 0 := by
    have h1 := sum_stdAddChar_mul_eq_ite (-(j : ZMod p))
    rw [ite_eq_right (neg_ne_zero.mpr hjZ_ne), sum_zmod_eq_sum_range] at h1
    simpa [mul_comm] using h1
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ p)] at hfull
  have hhigh_sum := eq_neg_of_add_eq_zero_right hfull
  have hcoeff :
      thresholdFourierCoeff p (j : ZMod p) =
        (2 / (p : ℂ)) * ∑ r ∈ Finset.range (k + 1),
          ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p)) := by
    rw [thresholdFourierCoeff_def, sum_zmod_eq_sum_range,
      ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ p)]
    have hlow :
        (∑ r ∈ Finset.range (k + 1),
          fermatThresholdSign p (r : ZMod p) * ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p))) =
          ∑ r ∈ Finset.range (k + 1), ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [fermatThresholdSign_def, ZMod.val_natCast_of_lt (by omega), ite_eq_right (by omega),
          one_mul]
    have hhigh :
        (∑ r ∈ Finset.Ico (k + 1) p,
          fermatThresholdSign p (r : ZMod p) * ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p))) =
          ∑ r ∈ Finset.range (k + 1), ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p)) := by
      have hneg :
          (∑ r ∈ Finset.Ico (k + 1) p,
            fermatThresholdSign p (r : ZMod p) * ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p))) =
            -∑ r ∈ Finset.Ico (k + 1) p, ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          rw [fermatThresholdSign_def, ZMod.val_natCast_of_lt hr.2, ite_eq_left (by omega),
            neg_one_mul]
      rw [hneg, hhigh_sum, neg_neg]
    rw [hlow, hhigh]; ring
  set ζ : ℂ := ZMod.stdAddChar (-(j : ZMod p))
  have hζ_ne : ζ ≠ 1 := fun h1 ↦
    neg_ne_zero.mpr hjZ_ne (ZMod.injective_stdAddChar
      (h1.trans (ZMod.stdAddChar (N := p)).map_zero_eq_one.symm))
  have hpow : ∀ r : ℕ, ZMod.stdAddChar (-(j : ZMod p) * (r : ZMod p)) = ζ ^ r := fun r ↦ by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  rw [hcoeff]; simp_rw [hpow, geom_sum_eq hζ_ne (k + 1)]

private lemma norm_thresholdFourierCoeff_natCast_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    ‖thresholdFourierCoeff p (j : ZMod p)‖ ≤
      if j % 2 = 1 then 1 / (j : ℝ) else 1 / ((p - j : ℕ) : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  set k : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  set ζ : ℂ := ZMod.stdAddChar (-(j : ZMod p))
  have hζ_exp : ζ = Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
    dsimp [ζ]; rw [show -(j : ZMod p) = ((-(j : ℤ) : ℤ) : ZMod p) by push_cast; rfl,
      ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  have hζ_pow_exp :
      ζ ^ (k + 1) =
        Complex.exp (-Complex.I * ((2 * Real.pi * ((j * (k + 1) : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
    dsimp [ζ]; rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show ((k + 1 : ℕ) : ZMod p) * -(j : ZMod p) =
        ((-((j * (k + 1) : ℕ) : ℤ) : ℤ) : ZMod p) by push_cast; ring, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  have hdenom_norm :
      ‖ζ - 1‖ = 4 * |Real.sin (Real.pi * (j : ℝ) / (2 * (p : ℝ)))| *
        |Real.cos (Real.pi * (j : ℝ) / (2 * (p : ℝ)))| := by
    rw [hζ_exp, norm_exp_neg_I_mul_sub_one,
      show 2 * Real.pi * (j : ℝ) / (p : ℝ) / 2 = 2 * (Real.pi * (j : ℝ) / (2 * (p : ℝ))) by ring,
      Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
  have hp_pos : (0 : ℝ) < p := by positivity
  have harg_nonneg : 0 ≤ Real.pi * (j : ℝ) / (2 * (p : ℝ)) := by positivity
  have harg_le : Real.pi * (j : ℝ) / (2 * (p : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hj_le : (j : ℝ) ≤ p := by exact_mod_cast hjp.le
    nlinarith [Real.pi_pos]
  have hsin_lb : (j : ℝ) / (p : ℝ) ≤ Real.sin (Real.pi * (j : ℝ) / (2 * (p : ℝ))) := by
    have h := Real.mul_le_sin harg_nonneg harg_le
    rwa [show 2 / Real.pi * (Real.pi * (j : ℝ) / (2 * (p : ℝ))) = (j : ℝ) / (p : ℝ) by
      field_simp [Real.pi_pos.ne']] at h
  have hcos_lb : ((p - j : ℕ) : ℝ) / (p : ℝ) ≤ Real.cos (Real.pi * (j : ℝ) / (2 * (p : ℝ))) := by
    have h := Real.one_sub_mul_le_cos harg_nonneg harg_le
    rw [Nat.cast_sub hjp.le]
    rwa [show 1 - 2 / Real.pi * (Real.pi * (j : ℝ) / (2 * (p : ℝ))) =
      ((p : ℝ) - (j : ℝ)) / (p : ℝ) by field_simp [Real.pi_pos.ne', hp_pos.ne']] at h
  have hsin_pos : 0 < Real.sin (Real.pi * (j : ℝ) / (2 * (p : ℝ))) :=
    lt_of_lt_of_le (by positivity) hsin_lb
  have hcos_pos : 0 < Real.cos (Real.pi * (j : ℝ) / (2 * (p : ℝ))) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (by omega)) hp_pos) hcos_lb
  have hnum_arg :
      2 * Real.pi * ((j * (k + 1) : ℕ) : ℝ) / (p : ℝ) / 2 =
        Real.pi * (j : ℝ) / (2 * (p : ℝ)) + (j : ℝ) * (Real.pi / 2) := by
    have hp_real : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hp_eq
    push_cast; field_simp [hp_pos.ne']; rw [hp_real]; ring
  rw [thresholdFourierCoeff_natCast_eq_geom hp_odd hj1 hjp, norm_mul, norm_div, norm_div,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast, hdenom_norm,
    abs_of_pos hsin_pos, abs_of_pos hcos_pos]
  rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
  · rw [ite_eq_right (by omega : ¬ j % 2 = 1)]
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    set θ : ℝ := Real.pi * ((2 * m : ℕ) : ℝ) / (2 * (p : ℝ))
    have hnum_norm : ‖ζ ^ (k + 1) - 1‖ = 2 * Real.sin θ := by
      rw [hζ_pow_exp, norm_exp_neg_I_mul_sub_one, hnum_arg,
        show θ + ((2 * m : ℕ) : ℝ) * (Real.pi / 2) = θ + (m : ℤ) * Real.pi by push_cast; ring,
        Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_pos hsin_pos]
    rw [hnum_norm, show (2 / (p : ℝ)) * (2 * Real.sin θ / (4 * Real.sin θ * Real.cos θ)) =
        1 / ((p : ℝ) * Real.cos θ) by field_simp [hp_pos.ne', hsin_pos.ne', hcos_pos.ne']; ring]
    refine one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) ?_
    calc ((p - 2 * m : ℕ) : ℝ) = (p : ℝ) * (((p - 2 * m : ℕ) : ℝ) / (p : ℝ)) := by
          field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) * Real.cos θ := mul_le_mul_of_nonneg_left hcos_lb hp_pos.le
  · rw [ite_eq_left hj_odd]
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    set θ : ℝ := Real.pi * ((2 * m + 1 : ℕ) : ℝ) / (2 * (p : ℝ))
    have hnum_norm : ‖ζ ^ (k + 1) - 1‖ = 2 * Real.cos θ := by
      rw [hζ_pow_exp, norm_exp_neg_I_mul_sub_one, hnum_arg,
        show θ + ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (θ + Real.pi / 2) + (m : ℤ) * Real.pi by push_cast; ring,
        Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two, abs_mul, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul, abs_of_pos hcos_pos]
    rw [hnum_norm, show (2 / (p : ℝ)) * (2 * Real.cos θ / (4 * Real.sin θ * Real.cos θ)) =
        1 / ((p : ℝ) * Real.sin θ) by field_simp [hp_pos.ne', hsin_pos.ne', hcos_pos.ne']; ring]
    refine one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) ?_
    calc ((2 * m + 1 : ℕ) : ℝ) = (p : ℝ) * (((2 * m + 1 : ℕ) : ℝ) / (p : ℝ)) := by
          field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) * Real.sin θ := mul_le_mul_of_nonneg_left hsin_lb hp_pos.le

private lemma sum_norm_thresholdFourierCoeff_le_log {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ∑ h : ZMod p, ‖thresholdFourierCoeff p h‖ ≤
      1 / (p : ℝ) + 2 + Real.log ((p - 2 : ℕ) : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  set k : ℕ := (p - 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hp_eq : p = 2 * k + 1 := by omega
  rw [sum_zmod_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ p),
    Finset.sum_range_one, Nat.cast_zero, thresholdFourierCoeff_zero_of_odd hp_odd,
    norm_div, norm_one, Complex.norm_natCast,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 p) (fun j ↦ j % 2 = 1)]
  have hodd_bij :
      (∑ j ∈ (Finset.Ico 1 p).filter (fun j ↦ j % 2 = 1),
        ‖thresholdFourierCoeff p (j : ZMod p)‖) =
        ∑ m ∈ Finset.range k, ‖thresholdFourierCoeff p ((2 * m + 1 : ℕ) : ZMod p)‖ := by
    symm
    refine Finset.sum_bij (fun m _ ↦ 2 * m + 1)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at hj
        exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hodd_sum :
      (∑ j ∈ (Finset.Ico 1 p).filter (fun j ↦ j % 2 = 1),
        ‖thresholdFourierCoeff p (j : ZMod p)‖) ≤
        ∑ m ∈ Finset.range k, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    rw [hodd_bij]; refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    have hle := norm_thresholdFourierCoeff_natCast_le hp (by omega : 1 ≤ 2 * m + 1) (by omega)
    rwa [ite_eq_left (by omega)] at hle
  have heven_bij :
      (∑ j ∈ (Finset.Ico 1 p).filter (fun j ↦ ¬ j % 2 = 1),
        ‖thresholdFourierCoeff p (j : ZMod p)‖) =
        ∑ m ∈ Finset.range k, ‖thresholdFourierCoeff p ((p - (2 * m + 1) : ℕ) : ZMod p)‖ := by
    symm
    refine Finset.sum_bij (fun m _ ↦ p - (2 * m + 1))
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_Ico]; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_range] at hm₁ hm₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at hj
        exact ⟨(p - j - 1) / 2, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have heven_sum :
      (∑ j ∈ (Finset.Ico 1 p).filter (fun j ↦ ¬ j % 2 = 1),
        ‖thresholdFourierCoeff p (j : ZMod p)‖) ≤
        ∑ m ∈ Finset.range k, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    rw [heven_bij]; refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    have hle := norm_thresholdFourierCoeff_natCast_le hp
      (by omega : 1 ≤ p - (2 * m + 1)) (by omega : p - (2 * m + 1) < p)
    rwa [ite_eq_right (by omega : ¬ (p - (2 * m + 1)) % 2 = 1),
      show p - (p - (2 * m + 1)) = 2 * m + 1 by omega] at hle
  have hharmonic_odd :
      2 * (∑ m ∈ Finset.range k, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤
        2 + Real.log ((p - 2 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hk_pos, Finset.sum_range_one,
      show (1 : ℝ) / ((2 * 0 + 1 : ℕ) : ℝ) = 1 by norm_num, mul_add, mul_one, Finset.mul_sum]
    have hstep : ∀ m ∈ Finset.Ico 1 k,
        2 * ((1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤
          Real.log ((2 * (m + 1) - 1 : ℕ) : ℝ) - Real.log ((2 * m - 1 : ℕ) : ℝ) := by
      intro m hm; rw [Finset.mem_Ico] at hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
      have h1 := one_div_add_one_lt_log_add_one_sub_log (x := 2 * (m : ℝ) - 1) (by linarith)
      have h1' : 1 / (2 * (m : ℝ)) < Real.log (2 * (m : ℝ)) - Real.log (2 * (m : ℝ) - 1) := by
        convert h1 using 3 <;> ring
      have h2 := one_div_add_one_lt_log_add_one_sub_log (x := 2 * (m : ℝ)) (by linarith)
      have heq1 : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ) + 1) =
          (4 * (m : ℝ) + 1) / (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by field_simp; ring
      have hcmp : 2 * ((1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤
          1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ) + 1) := by
        push_cast; rw [heq1, mul_one_div, div_le_div_iff₀ (by linarith) (by nlinarith)]; nlinarith
      rw [show ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one],
        show ((2 * (m + 1) - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          ring]
      linarith
    have hsum_le := (Finset.sum_le_sum hstep).trans_eq
      (Finset.sum_Ico_sub (fun m ↦ Real.log ((2 * m - 1 : ℕ) : ℝ)) hk_pos)
    rw [show 2 * k - 1 = p - 2 by omega,
      show Real.log ((2 * 1 - 1 : ℕ) : ℝ) = 0 by norm_num, sub_zero] at hsum_le
    linarith
  linarith

/-- $\ell^1$ spectral norm bound for the discrete Fourier coefficients of `fermatThresholdSign p`:
for every prime $p \ge 3$,
$\sum_{h \in \mathbb{Z}/p\mathbb{Z}} \|\widehat{g}(h)\| \le 2.89 \log p$. -/
theorem sum_norm_thresholdFourierCoeff_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ∑ h : ZMod p, ‖thresholdFourierCoeff p h‖ ≤ 2.89 * Real.log p := by
  have hmain := sum_norm_thresholdFourierCoeff_le_log hp
  rcases eq_or_lt_of_le hp with rfl | hp3
  · norm_num at hmain; have hlog3 := one_lt_log_three; linarith
  · have hp5 : 5 ≤ p := by
      have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega); omega
    have hlog5 := thirtyTwo_div_twentyOne_lt_log_five.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp5 : (5 : ℝ) ≤ p))
    have hlog_le : Real.log ((p - 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : p - 2 ≤ p))
    have hp_inv : 1 / (p : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp5)
    linarith

/-- Sharpened $\ell^1$ spectral norm bound for primes $p \ge 13$. -/
theorem sum_norm_thresholdFourierCoeff_le_of_thirteen_le {p : ℕ} [Fact p.Prime]
    (hp : 13 ≤ p) :
    ∑ h : ZMod p, ‖thresholdFourierCoeff p h‖ ≤ (59 / 32 : ℝ) * Real.log p := by
  have hmain := sum_norm_thresholdFourierCoeff_le_log (by omega : 3 ≤ p)
  have hlog13 := thirtyTwo_div_thirteen_lt_log_thirteen.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp : (13 : ℝ) ≤ p))
  have hlog_le : Real.log ((p - 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : p - 2 ≤ p))
  have hp_inv : 1 / (p : ℝ) ≤ 1 / 13 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  linarith

end DiscreteFourier

end Papers.arxiv_2107_11840
