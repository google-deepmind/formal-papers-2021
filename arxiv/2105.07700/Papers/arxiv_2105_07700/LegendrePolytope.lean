module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Papers.arxiv_2105_07700.VolumeConstants

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.Polynomial

/-!
# Standardized Legendre Polynomial $\chi_n$ and Inverse $\chi_n^{-1}$

Supporting identities for Section 3 (Eq. (11)) of Mikhail Nevskii,
*On Properties of a Regular Simplex Inscribed into a Ball* (`arXiv:2105.07700`):

* `stdLegendrePoly` and `stdLegendre` ($\chi_n(t) = \frac{1}{2^n n!}[(t^2-1)^n]^{(n)}$), shown to
  coincide with `Polynomial.legendre n` and with the binomial sum
  $\sum_{p=0}^n \binom{n}{p}^2 (\frac{t+1}{2})^p (\frac{t-1}{2})^{n-p}$.
* Strict monotonicity of $\chi_n$ on $[1, \infty)$ for $n \ge 1$ and its inverse `legendreInv`
  ($\chi_n^{-1}$).

## Source correspondence

* Section 3 (definition of $\chi_n(t)$ and lower bound Eq. (11)).

-/

public section

noncomputable section

open Finset MeasureTheory Module Metric Polynomial
open scoped ENNReal InnerProductSpace Matrix Nat

namespace Papers.arxiv_2105_07700

-- ## Standardized Legendre polynomial $\chi_n(t)$

/-- The standardized Legendre polynomial of degree $n$ in $\mathbb{R}[X]$:
$\chi_n(X) = \frac{1}{2^n n!} \frac{d^n}{dX^n}\left[(X^2 - 1)^n\right]$. -/
def stdLegendrePoly (n : ℕ) : ℝ[X] :=
  Polynomial.C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
    (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1) ^ n))

/-- Evaluation $\chi_n(t) = \frac{1}{2^n n!} [(t^2 - 1)^n]^{(n)}$ of the standardized Legendre
polynomial of degree $n$. -/
def stdLegendre (n : ℕ) (t : ℝ) : ℝ :=
  (stdLegendrePoly n).eval t

private lemma iterate_derivative_comp_half_one_sub_X (p : ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (p.comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))) =
      Polynomial.C ((-1 / 2 : ℝ) ^ k) *
        (Polynomial.derivative^[k] p).comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) := by
  let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hq : Polynomial.derivative q = Polynomial.C (-1 / 2 : ℝ) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg_one, ← Polynomial.C_neg, neg_div]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Polynomial.derivative_C_mul, Polynomial.derivative_comp, hq, ← mul_assoc,
      ← Polynomial.C_mul, pow_succ']
    congr 2
    ring

/-- The standardized Legendre polynomial $\chi_n$ coincides with `Polynomial.legendre n`. -/
theorem stdLegendrePoly_eq_legendre (n : ℕ) :
    stdLegendrePoly n = Polynomial.legendre n := by
  let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  let pℤ : ℤ[X] := Polynomial.X ^ n * (1 - Polynomial.X) ^ n
  let p : ℝ[X] := pℤ.map (algebraMap ℤ ℝ)
  have hp_comp : p.comp q =
      Polynomial.C ((-1 : ℝ) ^ n / (4 : ℝ) ^ n) * (Polynomial.X ^ 2 - 1) ^ n := by
    apply Polynomial.funext; intro t
    simp only [p, pℤ, q, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_pow]
    have h4 : ((4 : ℝ) ^ n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have heq : (1 / 2 * (1 - t) * (1 - 1 / 2 * (1 - t))) ^ n =
        ((-1 : ℝ) / 4 * (t ^ 2 - 1)) ^ n := by
      congr 1; ring
    rw [← mul_pow, heq, mul_pow, div_pow, h4]
  have hderiv_p : Polynomial.derivative^[n] p =
      Polynomial.C (n.factorial : ℝ) * (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) := by
    rw [Polynomial.iterate_derivative_map, ← Polynomial.factorial_mul_shiftedLegendre_eq]
    simp only [Polynomial.map_mul, Polynomial.map_natCast, Polynomial.C_eq_natCast]
  have hstep := iterate_derivative_comp_half_one_sub_X p n
  change Polynomial.derivative^[n] (p.comp q) =
    Polynomial.C ((-1 / 2 : ℝ) ^ n) * (Polynomial.derivative^[n] p).comp q at hstep
  rw [hp_comp, Polynomial.iterate_derivative_C_mul, hderiv_p, Polynomial.C_mul_comp] at hstep
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hneg1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
  have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hscale := congr_arg
    (fun r : ℝ[X] ↦
      Polynomial.C ((-1 : ℝ) ^ n * (4 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * r)
    hstep
  rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul,
    ← Polynomial.C_mul] at hscale
  have hcoeff_l : (-1 : ℝ) ^ n * (4 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
      ((-1 : ℝ) ^ n / (4 : ℝ) ^ n) = 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
    field_simp [hfac_ne, h2_ne, h4_ne]
    rw [hneg1]
  have hcoeff_r : (-1 : ℝ) ^ n * (4 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
      ((-1 / 2 : ℝ) ^ n) * (n.factorial : ℝ) = 1 := by
    rw [div_pow, h4_eq]
    field_simp [hfac_ne, h2_ne]
    rw [hneg1]
  rw [hcoeff_l, hcoeff_r, Polynomial.C_1, one_mul] at hscale
  exact hscale.trans (Polynomial.legendre_def n).symm

/-- At $t = 1$, $\chi_n(1) = 1$ for all $n$. -/
@[simp] theorem stdLegendre_one (n : ℕ) : stdLegendre n 1 = 1 := by
  rw [stdLegendre, stdLegendrePoly_eq_legendre, Polynomial.legendre_eval_one]

private lemma iterate_derivative_X_add_C_pow (c : ℝ) (n k : ℕ) :
    Polynomial.derivative^[k] ((Polynomial.X + Polynomial.C c) ^ n) =
      Polynomial.C (n.descFactorial k : ℝ) * (Polynomial.X + Polynomial.C c) ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
    rcases le_or_gt n k with hnk | hkn
    · have h0 : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      simp [h0]
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, mul_one, ← mul_assoc,
        ← Polynomial.C_mul, Nat.descFactorial_succ, Nat.cast_mul]
      congr 2
      rw [← hsub, mul_comm]

/-- Binomial expansion of the standardized Legendre polynomial:
$\chi_n(t) = \sum_{p=0}^n \binom{n}{p}^2 \left(\frac{t + 1}{2}\right)^p
\left(\frac{t - 1}{2}\right)^{n - p}$. -/
theorem stdLegendre_eq_sum_choose_sq (n : ℕ) (t : ℝ) :
    stdLegendre n t = ∑ p ∈ Finset.range (n + 1),
      (n.choose p : ℝ) ^ 2 * ((t + 1) / 2) ^ p * ((t - 1) / 2) ^ (n - p) := by
  unfold stdLegendre stdLegendrePoly
  have hfac : (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
      (Polynomial.X + Polynomial.C 1) ^ n * (Polynomial.X + Polynomial.C (-1)) ^ n := by
    rw [← mul_pow]
    congr 1
    simp only [Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [Polynomial.eval_mul, Polynomial.eval_C, hfac, Polynomial.iterate_derivative_mul]
  change 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
      (Polynomial.evalRingHom t) (∑ k ∈ Finset.range n.succ, _) = _
  rw [map_sum]
  simp_rw [Polynomial.coe_evalRingHom, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    iterate_derivative_X_add_C_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hsub_sub : n - (n - p) = p := Nat.sub_sub_self hpn
  rw [hsub_sub]
  have hdesc_eq : (n.choose p : ℝ) * (n.descFactorial p : ℝ) * (n.descFactorial (n - p) : ℝ) =
      (n.factorial : ℝ) * (n.choose p : ℝ) ^ 2 := by
    have h1 : n.choose p * p.factorial = n.descFactorial p := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h2 : n.choose (n - p) * (n - p).factorial = n.descFactorial (n - p) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hsymm : n.choose (n - p) = n.choose p := Nat.choose_symm hpn
    have h3 : n.choose p * p.factorial * (n - p).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hpn
    have hnat : n.choose p * n.descFactorial p * n.descFactorial (n - p) =
        n.factorial * (n.choose p) ^ 2 := by
      rw [← h1, ← h2, hsymm]
      calc n.choose p * (n.choose p * p.factorial) * (n.choose p * (n - p).factorial)
          = (n.choose p * p.factorial * (n - p).factorial) * (n.choose p) ^ 2 := by ring
        _ = n.factorial * (n.choose p) ^ 2 := by rw [h3]
    exact_mod_cast hnat
  have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ p * (2 : ℝ) ^ (n - p) := by
    rw [← pow_add, Nat.add_sub_of_le hpn]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [Polynomial.eval_C, div_pow, div_pow, sub_eq_add_neg]
  calc 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
        ((n.choose p : ℝ) * ((n.descFactorial (n - p) : ℝ) * (t + 1) ^ p *
          ((n.descFactorial p : ℝ) * (t + -1) ^ (n - p))))
      = ((n.choose p : ℝ) * (n.descFactorial p : ℝ) * (n.descFactorial (n - p) : ℝ)) *
          (t + 1) ^ p * (t + -1) ^ (n - p) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by ring
    _ = ((n.factorial : ℝ) * (n.choose p : ℝ) ^ 2) *
          (t + 1) ^ p * (t + -1) ^ (n - p) /
          (((2 : ℝ) ^ p * (2 : ℝ) ^ (n - p)) * (n.factorial : ℝ)) := by
        rw [hdesc_eq, hpow2]
    _ = (n.choose p : ℝ) ^ 2 * ((t + 1) ^ p / (2 : ℝ) ^ p) *
          ((t + -1) ^ (n - p) / (2 : ℝ) ^ (n - p)) := by
        have hp2_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
        have hnp2_ne : (2 : ℝ) ^ (n - p) ≠ 0 := by positivity
        field_simp [hfac_ne, hp2_ne, hnp2_ne]

-- ## Strict monotonicity of $\chi_n$ on $[1, \infty)$ and inverse $\chi_n^{-1}$

/-- For $n \ge 1$, $\chi_n(t)$ is strictly increasing on $[1, \infty)$. -/
theorem stdLegendre_strictMonoOn {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (stdLegendre n) (Set.Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [stdLegendre_eq_sum_choose_sq, stdLegendre_eq_sum_choose_sq]
  refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · intro p hp
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have h1_nonneg : 0 ≤ (t₁ + 1) / 2 := by linarith [show (1 : ℝ) ≤ t₁ from ht₁]
    have h1_le : (t₁ + 1) / 2 ≤ (t₂ + 1) / 2 := by linarith
    have h1_nonneg₂ : 0 ≤ (t₂ + 1) / 2 := h1_nonneg.trans h1_le
    have h2_nonneg : 0 ≤ (t₁ - 1) / 2 := by linarith [show (1 : ℝ) ≤ t₁ from ht₁]
    have h2_le : (t₁ - 1) / 2 ≤ (t₂ - 1) / 2 := by linarith
    gcongr
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, pow_zero, mul_one, one_mul,
      Nat.sub_zero]
    have h2_nonneg : 0 ≤ (t₁ - 1) / 2 := by linarith [show (1 : ℝ) ≤ t₁ from ht₁]
    have h2_lt : (t₁ - 1) / 2 < (t₂ - 1) / 2 := by linarith
    exact pow_lt_pow_left₀ h2_lt h2_nonneg (by omega)

/-- For $n \ge 1$ and $t \ge 1$, $\chi_n(t) \ge \left(\frac{t + 1}{2}\right)^n \ge 1$. -/
theorem pow_le_stdLegendre {n : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    ((t + 1) / 2) ^ n ≤ stdLegendre n t := by
  rw [stdLegendre_eq_sum_choose_sq]
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hsingle := Finset.single_le_sum (f := fun p ↦
      (n.choose p : ℝ) ^ 2 * ((t + 1) / 2) ^ p * ((t - 1) / 2) ^ (n - p))
    (fun p _ ↦ by
      have : 0 ≤ (t + 1) / 2 := by linarith
      have : 0 ≤ (t - 1) / 2 := by linarith
      positivity) hmem
  simpa using hsingle

/-- The inverse $\chi_n^{-1}(y)$ of the standardized Legendre polynomial on $[1, \infty)$. -/
def legendreInv (n : ℕ) (y : ℝ) : ℝ :=
  sSup {t : ℝ | 1 ≤ t ∧ stdLegendre n t ≤ y}

/-- Definitional unfolding of `legendreInv`. -/
theorem legendreInv_def (n : ℕ) (y : ℝ) :
    legendreInv n y = sSup {t : ℝ | 1 ≤ t ∧ stdLegendre n t ≤ y} := by
  unfold legendreInv; rfl

/-- For $n \ge 1$ and $y \ge 1$, $\chi_n^{-1}(y) \ge 1$ and $\chi_n(\chi_n^{-1}(y)) = y$. -/
theorem stdLegendre_legendreInv {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ legendreInv n y ∧ stdLegendre n (legendreInv n y) = y := by
  let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ stdLegendre n t ≤ y}
  have h1_mem : (1 : ℝ) ∈ S := ⟨le_rfl, by simpa using hy⟩
  have hbdd : BddAbove S := by
    refine ⟨2 * y + 1, ?_⟩
    rintro t ⟨ht1, hty⟩
    have hpow : ((t + 1) / 2) ^ n ≤ y := (pow_le_stdLegendre ht1).trans hty
    have hbase : 1 ≤ (t + 1) / 2 := by linarith
    have hlin : (t + 1) / 2 ≤ ((t + 1) / 2) ^ n :=
      le_self_pow₀ hbase (by omega)
    linarith
  have hcont : Continuous (stdLegendre n) := (stdLegendrePoly n).continuous
  -- Find an upper endpoint `b ≥ 1` with `y ≤ stdLegendre n b`
  let b : ℝ := 2 * y + 1
  have hb1 : 1 ≤ b := by linarith
  have hyb : y ≤ stdLegendre n b := by
    have h1 : y ≤ (b + 1) / 2 := by dsimp only [b]; linarith
    have h2 : (b + 1) / 2 ≤ ((b + 1) / 2) ^ n :=
      le_self_pow₀ (by linarith) (by omega)
    exact (h1.trans h2).trans (pow_le_stdLegendre hb1)
  have hivt := intermediate_value_Icc hb1 hcont.continuousOn
  obtain ⟨t₀, ⟨ht₀1, ht₀b⟩, ht₀_eq⟩ := hivt ⟨by simpa using hy, hyb⟩
  have hsup_eq : sSup S = t₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, h1_mem⟩ ?_
      rintro t ⟨ht1, hty⟩
      by_contra hgt
      push Not at hgt
      have hlt := stdLegendre_strictMonoOn hn ht₀1 ht1 hgt
      linarith
    · exact le_csSup hbdd ⟨ht₀1, ht₀_eq.le⟩
  change 1 ≤ sSup S ∧ stdLegendre n (sSup S) = y
  rw [hsup_eq]
  exact ⟨ht₀1, ht₀_eq⟩

/-- Characterization $t < \chi_n^{-1}(y) \iff \chi_n(t) < y$ for $t \ge 1, y \ge 1$ ($n \ge 1$). -/
theorem lt_legendreInv_iff {n : ℕ} (hn : 1 ≤ n) {t y : ℝ} (ht : 1 ≤ t) (hy : 1 ≤ y) :
    t < legendreInv n y ↔ stdLegendre n t < y := by
  obtain ⟨hinv1, hinv_eq⟩ := stdLegendre_legendreInv hn hy
  constructor
  · intro hlt
    rw [← hinv_eq]
    exact stdLegendre_strictMonoOn hn ht hinv1 hlt
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have := stdLegendre_strictMonoOn hn hinv1 ht hgt
      linarith

end Papers.arxiv_2105_07700
