module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Hendrickson, Claude F. Leibovici,
   "Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$", arXiv:2105.00135
   (v1), https://arxiv.org/abs/2105.00135. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FallingFactorial
public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Integer Powers of Formal Power Series: Miller's Recurrence and Faà di Bruno Formulas

This module formalizes the formal power-series power coefficient identities in Section 5 of
Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`):

1. **Power coefficients** (`seriesPowCoeff`, `seriesPowCoeff_def`, `seriesPowCoeff_zero`):
   $c_{k,p} = [X^k] A(X)^p$ with $c_{0,p} = a_0^p$.
2. **J.C.P. Miller's recurrence** (`seriesPowCoeff_succ_miller`, `seriesPowCoeff_succ_miller_div`):
   both the cleared-denominator form $a_0 k c_{k,p} = \sum_{\ell=1}^k ((p+1)\ell - k) a_\ell
   c_{k-\ell,p}$ and the divided recurrence for $a_0 \ne 0$.
3. **Faà di Bruno and Bell polynomial formulas** (`seriesPowCoeff_eq_sum_ordBellPoly`,
   `seriesPowCoeff_eq_sum_ordBellPoly_factorial`, `seriesPowCoeff_eq_sum_incompleteBellPoly`,
   `seriesPowCoeff_eq_sum_incompleteBellPoly_trunc`):
   expansions of $c_{k,p}$ in terms of partial ordinary Bell polynomials $\widehat{B}_{k,\ell}$
   and exponential partial Bell polynomials $B_{k,\ell}$ with falling factorials $(p)^{(\ell)}$.

## Main declarations

* `Papers.arxiv_2105_00135.seriesPowCoeff`, `Papers.arxiv_2105_00135.seriesPowCoeff_def`,
  `Papers.arxiv_2105_00135.seriesPowCoeff_zero`: coefficients of $A(X)^p$.
* `Papers.arxiv_2105_00135.seriesPowCoeff_succ_miller`,
  `Papers.arxiv_2105_00135.seriesPowCoeff_succ_miller_div`: J.C.P. Miller's recurrence.
* `Papers.arxiv_2105_00135.seriesPowCoeff_eq_sum_ordBellPoly`,
  `Papers.arxiv_2105_00135.seriesPowCoeff_eq_sum_ordBellPoly_factorial`,
  `Papers.arxiv_2105_00135.seriesPowCoeff_eq_sum_incompleteBellPoly`,
  `Papers.arxiv_2105_00135.seriesPowCoeff_eq_sum_incompleteBellPoly_trunc`: Faà di Bruno / Bell
  polynomial formulas for $c_{k,p}$.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped PowerSeries

/-- The coefficient $c_{k,p} = [X^k] A(X)^p$ of the $p$-th power of a formal power series $A$. -/
@[expose]
noncomputable def seriesPowCoeff (A : PowerSeries ℝ) (p k : ℕ) : ℝ :=
  PowerSeries.coeff k (A ^ p)

/-- Definitional unfolding of `seriesPowCoeff`. -/
theorem seriesPowCoeff_def (A : PowerSeries ℝ) (p k : ℕ) :
    seriesPowCoeff A p k = PowerSeries.coeff k (A ^ p) :=
  rfl

/-- Zeroth power-series power coefficient $c_{0,p} = a_0^p$. -/
@[simp]
theorem seriesPowCoeff_zero (A : PowerSeries ℝ) (p : ℕ) :
    seriesPowCoeff A p 0 = (PowerSeries.constantCoeff A) ^ p := by
  rw [seriesPowCoeff, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]

/-- **J.C.P. Miller's recurrence** (Section 5, cleared-denominator form): for $k \ge 1$,
$$a_0 k c_{k,p} = \sum_{\ell=1}^k ((p + 1)\ell - k) a_\ell c_{k - \ell, p}.$$ -/
theorem seriesPowCoeff_succ_miller (A : PowerSeries ℝ) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff A * (k : ℝ) * seriesPowCoeff A p k =
      ∑ l ∈ Finset.Icc 1 k,
        (((p + 1 : ℝ) * (l : ℝ) - (k : ℝ)) * PowerSeries.coeff l A *
          seriesPowCoeff A p (k - l)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hderiv : A * PowerSeries.derivative (A ^ p) =
      (p : ℝ) • (A ^ p * PowerSeries.derivative A) := by
    rw [PowerSeries.derivative_pow]
    cases p with
    | zero => simp
    | succ p =>
      rw [Nat.add_sub_cancel, ← nsmul_eq_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
        ← pow_succ', Nat.cast_smul_eq_nsmul]
  have hcoeff := congr_arg (fun P : ℝ⟦X⟧ ↦ PowerSeries.coeff n P) hderiv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at hcoeff
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative,
    Nat.sub_zero, ← seriesPowCoeff_def] at hcoeff
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    smul_eq_mul, Finset.mul_sum, Nat.succ_eq_add_one] at hcoeff
  simp only [PowerSeries.coeff_derivative, ← seriesPowCoeff_def] at hcoeff
  have hshift_lhs : ∑ x ∈ Finset.range n,
      PowerSeries.coeff (x + 1) A *
        (seriesPowCoeff A p (n - (x + 1) + 1) * (((n - (x + 1) : ℕ) : ℝ) + 1)) =
      ∑ l ∈ Finset.Icc 1 (n + 1),
        PowerSeries.coeff l A * (((n + 1 - l : ℕ) : ℝ) * seriesPowCoeff A p (n + 1 - l)) := by
    have himg : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ ↦ by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.mp hx
    have hsub1 : n - (x + 1) + 1 = n + 1 - (x + 1) := by omega
    have hcast : ((n - (x + 1) : ℕ) : ℝ) + 1 = ((n + 1 - (x + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsub1
    rw [hsub1, hcast]; ring
  have hshift_rhs : ∑ x ∈ Finset.range (n + 1),
      (p : ℝ) * (seriesPowCoeff A p x *
        (PowerSeries.coeff (n - x + 1) A * (((n - x : ℕ) : ℝ) + 1))) =
      ∑ l ∈ Finset.Icc 1 (n + 1),
        (p : ℝ) * (l : ℝ) * PowerSeries.coeff l A * seriesPowCoeff A p (n + 1 - l) := by
    refine Finset.sum_bij (fun x _ ↦ n - x + 1)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hx; omega,
        by have := Finset.mem_range.mp hx; omega⟩)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega) ?_ ?_
    · intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl1
      refine ⟨n - l', Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n l')), ?_⟩
      rw [Nat.sub_sub_self (Nat.le_of_succ_le_succ hln)]
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [show n + 1 - (n - x + 1) = x by omega]; push_cast; ring
  rw [hshift_lhs, hshift_rhs] at hcoeff
  have hgoal : PowerSeries.constantCoeff A * ((n + 1 : ℕ) : ℝ) * seriesPowCoeff A p (n + 1) =
      (∑ l ∈ Finset.Icc 1 (n + 1),
        (p : ℝ) * (l : ℝ) * PowerSeries.coeff l A * seriesPowCoeff A p (n + 1 - l)) -
      (∑ l ∈ Finset.Icc 1 (n + 1),
        PowerSeries.coeff l A * (((n + 1 - l : ℕ) : ℝ) * seriesPowCoeff A p (n + 1 - l))) := by
    push_cast at hcoeff ⊢; linarith
  rw [hgoal, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [Nat.cast_sub (Finset.mem_Icc.mp hl).2]; ring

/-- **J.C.P. Miller's recurrence** (Section 5, explicit division form): for $k \ge 1$ and
$a_0 \ne 0$,
$$c_{k,p} = \frac{1}{a_0 k} \sum_{\ell=1}^k ((p + 1)\ell - k) a_\ell c_{k - \ell, p}.$$ -/
theorem seriesPowCoeff_succ_miller_div (A : PowerSeries ℝ) (p : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ha0 : PowerSeries.constantCoeff A ≠ 0) :
    seriesPowCoeff A p k =
      (1 / (PowerSeries.constantCoeff A * (k : ℝ))) *
        ∑ l ∈ Finset.Icc 1 k,
          (((p + 1 : ℝ) * (l : ℝ) - (k : ℝ)) * PowerSeries.coeff l A *
            seriesPowCoeff A p (k - l)) := by
  have hne : PowerSeries.constantCoeff A * (k : ℝ) ≠ 0 :=
    mul_ne_zero ha0 (Nat.cast_ne_zero.mpr (by omega))
  rw [← seriesPowCoeff_succ_miller A p hk, ← mul_assoc, one_div_mul_cancel hne, one_mul]

/-- **Faà di Bruno / partial ordinary Bell polynomial expansion** (Section 5): for $k \ge 1$,
$$c_{k,p} = \sum_{\ell=1}^k \binom{p}{\ell} a_0^{p-\ell} \widehat{B}_{k,\ell}(a_1, a_2, \dots).$$ -/
theorem seriesPowCoeff_eq_sum_ordBellPoly (A : PowerSeries ℝ) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    seriesPowCoeff A p k =
      ∑ l ∈ Finset.Icc 1 k,
        (p.choose l : ℝ) * (PowerSeries.constantCoeff A) ^ (p - l) *
          ordBellPoly k l (fun j ↦ PowerSeries.coeff j A) := by
  let a₀ : ℝ := PowerSeries.constantCoeff A
  let A₀ : PowerSeries ℝ := A - PowerSeries.C a₀
  have hA : A = A₀ + PowerSeries.C a₀ := by dsimp [A₀]; ring
  have hA₀_const : PowerSeries.constantCoeff A₀ = 0 := by simp [A₀, a₀]
  have hA₀_coeff : ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j A₀ = PowerSeries.coeff j A := fun j hj ↦ by
    simp [A₀, a₀, PowerSeries.coeff_C, show j ≠ 0 by omega]
  rw [seriesPowCoeff_def, hA, add_pow, map_sum]
  have hterm : ∀ l ∈ Finset.range (p + 1),
      PowerSeries.coeff k (A₀ ^ l * PowerSeries.C a₀ ^ (p - l) * (p.choose l : ℝ⟦X⟧)) =
        (p.choose l : ℝ) * a₀ ^ (p - l) * ordBellPoly k l (fun j ↦ PowerSeries.coeff j A) := by
    intro l _
    rw [← map_pow, ← map_natCast PowerSeries.C (p.choose l),
      show A₀ ^ l * PowerSeries.C (a₀ ^ (p - l)) * PowerSeries.C (p.choose l : ℝ) =
        PowerSeries.C ((p.choose l : ℝ) * a₀ ^ (p - l)) * A₀ ^ l by rw [map_mul]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hA₀_const,
      ordBellPoly_congr fun j hj1 _ ↦ hA₀_coeff j hj1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  have hk0 : ordBellPoly k 0 (fun j ↦ PowerSeries.coeff j A) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact ordBellPoly_succ_zero m _
  simp only [hk0, mul_zero, add_zero]
  have himg : Finset.Icc 1 p = (Finset.range p).image (· + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ ↦ by omega⟩
  rw [show (∑ x ∈ Finset.range p, (p.choose (x + 1) : ℝ) * a₀ ^ (p - (x + 1)) *
      ordBellPoly k (x + 1) (fun j ↦ PowerSeries.coeff j A)) = ∑ l ∈ Finset.Icc 1 p,
      (p.choose l : ℝ) * a₀ ^ (p - l) * ordBellPoly k l (fun j ↦ PowerSeries.coeff j A) by
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)], ← hA]
  refine Eq.trans
    (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left p k)) fun l hl hnot ↦ ?_).symm
    (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_right p k)) fun l hl hnot ↦ ?_)
  · rcases Finset.mem_Icc.mp hl with ⟨hl1, hlp⟩
    have hlt : k < l := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hl1, Nat.le_min.mpr ⟨hlp, Nat.not_lt.mp hle⟩⟩)
    rw [ordBellPoly_eq_zero_of_lt hlt, mul_zero]
  · rcases Finset.mem_Icc.mp hl with ⟨hl1, hlk⟩
    have hlt : p < l := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hl1, Nat.le_min.mpr ⟨Nat.not_lt.mp hle, hlk⟩⟩)
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]

private lemma descPochhammer_eval_natCast_eq (p l : ℕ) :
    (descPochhammer ℝ l).eval (p : ℝ) = (l.factorial : ℝ) * (p.choose l : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [descPochhammer_succ_eval, ih]
    by_cases hlp : l + 1 ≤ p
    · have hnat1 : ((l + 1).factorial : ℝ) * (p.choose (l + 1) : ℝ) =
          ((p.descFactorial (l + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose p (l + 1)).symm
      have hnat2 : (l.factorial : ℝ) * (p.choose l : ℝ) = ((p.descFactorial l : ℕ) : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose p l).symm
      rw [hnat1, hnat2, show p.descFactorial (l + 1) = p.descFactorial l * (p - l) by
        rw [Nat.descFactorial_succ, mul_comm], Nat.cast_mul, Nat.cast_sub (by omega)]
    · rw [Nat.choose_eq_zero_of_lt (by omega : p < l + 1), Nat.cast_zero, mul_zero]
      rcases lt_or_eq_of_le (show p ≤ l by omega) with hlt | rfl
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
      · simp

/-- Factorial-scaled **Faà di Bruno / falling-factorial Bell expansion** (Section 5):
$$k!\,c_{k,p} = \sum_{\ell=1}^k \frac{(p)^{(\ell)}}{\ell!}\,a_0^{p-\ell}\,
  \bigl(k!\,\widehat{B}_{k,\ell}(a_1, a_2, \dots)\bigr).$$ -/
theorem seriesPowCoeff_eq_sum_ordBellPoly_factorial (A : PowerSeries ℝ) (p : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    (k.factorial : ℝ) * seriesPowCoeff A p k =
      ∑ l ∈ Finset.Icc 1 k,
        ((descPochhammer ℝ l).eval (p : ℝ) / (l.factorial : ℝ)) *
          (PowerSeries.constantCoeff A) ^ (p - l) *
          ((k.factorial : ℝ) * ordBellPoly k l (fun j ↦ PowerSeries.coeff j A)) := by
  rw [seriesPowCoeff_eq_sum_ordBellPoly A p hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [descPochhammer_eval_natCast_eq, mul_div_cancel_left₀ _ hlf]; ring

private lemma incompleteBellPoly_factorial_mul (k l : ℕ) (a : ℕ → ℝ) :
    Combinatorics.incompleteBellPoly k l (fun m ↦ (m.factorial : ℝ) * a m) =
      ((k.factorial : ℝ) / (l.factorial : ℝ)) * ordBellPoly k l a := by
  rw [Combinatorics.incompleteBellPoly_def]
  simp only [map_div₀, map_inv₀, map_natCast]
  congr 1
  refine ordBellPoly_congr fun m _ _ ↦ ?_
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, inv_mul_cancel₀ hmf, one_mul]

/-- **Faà di Bruno's formula** in exponential partial Bell polynomials (Section 5): for $k \ge 1$,
$$c_{k,p} = \frac{1}{k!} \sum_{\ell=1}^k (p)^{(\ell)} a_0^{p-\ell}
  B_{k,\ell}(1!\,a_1, \dots, (k-\ell+1)!\,a_{k-\ell+1}).$$ -/
theorem seriesPowCoeff_eq_sum_incompleteBellPoly (A : PowerSeries ℝ) (p : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    seriesPowCoeff A p k =
      (1 / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 k,
          PaperLib.Real.fallingFactorial (p : ℝ) (l : ℝ) *
            (PowerSeries.constantCoeff A) ^ (p - l) *
            Combinatorics.incompleteBellPoly k l
              (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m A) := by
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [seriesPowCoeff_eq_sum_ordBellPoly A p hk]
  have hsum : (∑ l ∈ Finset.Icc 1 k,
      PaperLib.Real.fallingFactorial (p : ℝ) (l : ℝ) *
        (PowerSeries.constantCoeff A) ^ (p - l) *
        Combinatorics.incompleteBellPoly k l
          (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m A)) =
      (k.factorial : ℝ) * ∑ l ∈ Finset.Icc 1 k,
        (p.choose l : ℝ) * (PowerSeries.constantCoeff A) ^ (p - l) *
          ordBellPoly k l (fun j ↦ PowerSeries.coeff j A) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [PaperLib.Real.fallingFactorial_natCast, incompleteBellPoly_factorial_mul]
    have hdesc : (p.descFactorial l : ℝ) = (l.factorial : ℝ) * (p.choose l : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose p l
    rw [hdesc]
    field_simp
  rw [hsum, ← mul_assoc, one_div_mul_cancel hkf, one_mul]

/-- Truncated-tuple **Faà di Bruno's formula** in exponential partial Bell polynomials
(Section 5): for $k \ge 1$,
$$c_{k,p} = \frac{1}{k!} \sum_{\ell=1}^k (p)^{(\ell)} a_0^{p-\ell}
  B_{k,\ell}(1!\,a_1, \dots, (k-\ell+1)!\,a_{k-\ell+1}, 0, \dots).$$ -/
theorem seriesPowCoeff_eq_sum_incompleteBellPoly_trunc (A : PowerSeries ℝ) (p : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    seriesPowCoeff A p k =
      (1 / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 k,
          PaperLib.Real.fallingFactorial (p : ℝ) (l : ℝ) *
            (PowerSeries.constantCoeff A) ^ (p - l) *
            Combinatorics.incompleteBellPoly k l
              (fun m ↦ if m ≤ k - l + 1 then (m.factorial : ℝ) * PowerSeries.coeff m A else 0) := by
  rw [seriesPowCoeff_eq_sum_incompleteBellPoly A p hk]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hlk⟩
  congr 1
  exact Combinatorics.incompleteBellPoly_congr_sub hl1 hlk fun m _ hm ↦ by simp [hm]

end Papers.arxiv_2105_00135
