module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maor Siboni, Pavel Sasorov, Baruch Meerson,
   "Fluctuations of a swarm of Brownian bees", arXiv:2106.11619 (v2),
   https://arxiv.org/abs/2106.11619, DOI: https://doi.org/10.1103/PhysRevE.104.054131. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2106_11619.Defs
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Mode-Series Identities for Brownian Bees Fluctuations (`COM50`–`COM130`, `L60`–`L100`)

Formalizes the exact partial-fraction, telescoping, and Mittag-Leffler hyperbolic-cotangent
series identities used to reduce the double mode sums for the center-of-mass covariance
$g_X(\tau)$ and the swarm-radius covariance $g_\ell(\tau)$ to single mode sums under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.11619».hasSum_one_div_sq_add_sq`: Mittag-Leffler series
  $\sum_{k=1}^\infty \frac{1}{k^2 + a^2} = \frac{\pi a \coth(\pi a) - 1}{2 a^2}$ for $a > 0$.
- `Papers.«arxiv-2106.11619».hasSum_inv_two_sq_add_two_sq_sub_one`: specialized series
  $\sum_{m=1}^\infty \frac{1}{2 n^2 + 2 m^2 - 1}$ for $n \ge 1$.
- `Papers.«arxiv-2106.11619».hasSum_inv_four_sq_sub_odd_sq`: telescoping odd-square series
  $\sum_{m=1}^\infty \frac{1}{4 m^2 - (2j - 1)^2} = \frac{1}{2(2j - 1)^2}$ for $j \ge 1$.
- `Papers.«arxiv-2106.11619».comTerm`, `Papers.«arxiv-2106.11619».comCoeff`,
  `Papers.«arxiv-2106.11619».hasSum_comTerm`: mode-sum reduction `COM50` to `COM100`–`COM110`.
- `Papers.«arxiv-2106.11619».radiusBranchingTerm`, `Papers.«arxiv-2106.11619».radiusDiffusionTerm`,
  `Papers.«arxiv-2106.11619».radiusCoeff`, `Papers.«arxiv-2106.11619».hasSum_radiusBranching`,
  `Papers.«arxiv-2106.11619».hasSum_radiusDiffusion`:
  mode-sum reductions `L60`–`L80` to `L90`–`L100`.

## Source correspondence

- `SSM_revision_final.tex` Eqs. `COM40`, `COM50`, `COM100`, `COM110`, `COM130`, and
  Eqs. `L60`, `L70`, `L80`, `L90`, `L95`, `L100`.
-/

public section

namespace Papers.arxiv_2106_11619

open Filter MeasureTheory Set Real Complex
open scoped Topology

/-! ### Mittag-Leffler Series for Real Hyperbolic Cotangent -/

private lemma im_mul_I_mem_integerComplement {a : ℝ} (ha : 0 < a) :
    Complex.I * (a : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp at him
  linarith

private lemma cot_pi_mul_I_mul_ofReal (a : ℝ) :
    Complex.cot ((Real.pi : ℂ) * (Complex.I * (a : ℂ))) =
      -Complex.I * (Real.coth (Real.pi * a) : ℂ) := by
  have harg : (Real.pi : ℂ) * (Complex.I * (a : ℂ)) = ((Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Real.coth_def, Complex.ofReal_div, div_mul_eq_div_div, Complex.div_I]
  ring

/-- Mittag-Leffler series for the real hyperbolic cotangent:
$\sum_{k=1}^\infty \frac{1}{k^2 + a^2} = \frac{\pi a \coth(\pi a) - 1}{2 a^2}$ for $a > 0$. -/
theorem hasSum_one_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))
      ((Real.pi * a * Real.coth (Real.pi * a) - 1) / (2 * a ^ 2)) := by
  let x : ℂ := Complex.I * (a : ℂ)
  have hx : x ∈ Complex.integerComplement := im_mul_I_mem_integerComplement ha
  have hsumC : HasSum (fun k : ℕ ↦ 1 / (x - ((k : ℂ) + 1)) + 1 / (x + ((k : ℂ) + 1)))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x) := by
    rw [cot_series_rep' hx]
    exact (summable_cotTerm hx).hasSum
  have hsumIm : HasSum
      (fun k : ℕ ↦ (1 / (x - ((k : ℂ) + 1)) + 1 / (x + ((k : ℂ) + 1))).im)
      (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x).im) :=
    Complex.imCLM.hasSum hsumC
  have hlhs_im : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x).im =
      -(Real.pi * Real.coth (Real.pi * a) - 1 / a) := by
    dsimp only [x]
    rw [cot_pi_mul_I_mul_ofReal a]
    have hinv : (1 : ℂ) / (Complex.I * (a : ℂ)) = -Complex.I * ((1 / a : ℝ) : ℂ) := by
      rw [one_div, mul_inv, Complex.inv_I, Complex.ofReal_div, Complex.ofReal_one]
      ring
    rw [hinv]
    have hcomb : (Real.pi : ℂ) * (-Complex.I * (Real.coth (Real.pi * a) : ℂ)) -
        -Complex.I * ((1 / a : ℝ) : ℂ) =
        Complex.I * ((-(Real.pi * Real.coth (Real.pi * a) - 1 / a) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcomb, Complex.I_mul_im, Complex.ofReal_re]
  have hterm_im : ∀ k : ℕ,
      (1 / (x - ((k : ℂ) + 1)) + 1 / (x + ((k : ℂ) + 1))).im =
        -2 * a / (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
    intro k
    let r : ℝ := ((k + 1 : ℕ) : ℝ)
    have hr_cast : ((k : ℂ) + 1) = (r : ℂ) := by
      dsimp only [r]
      push_cast
      ring
    have hden_pos : 0 < r ^ 2 + a ^ 2 := by positivity
    have hdenC : (((r ^ 2 + a ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hsub_ne : x - (r : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [x] at him
      linarith
    have hadd_ne : x + (r : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [x] at him
      linarith
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hid : 1 / (x - (r : ℂ)) + 1 / (x + (r : ℂ)) =
        Complex.I * (((-2 * a / (r ^ 2 + a ^ 2) : ℝ) : ℂ)) := by
      rw [one_div_add_one_div hsub_ne hadd_ne]
      have hprod : (x - (r : ℂ)) * (x + (r : ℂ)) = -(((r ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
        dsimp only [x]
        push_cast
        linear_combination (a : ℂ) ^ 2 * hI2
      rw [hprod]
      dsimp only [x]
      push_cast
      field_simp [hdenC]
      ring
    rw [hr_cast, hid, Complex.I_mul_im, Complex.ofReal_re]
  rw [hlhs_im] at hsumIm
  have hscaled := hsumIm.mul_left (-1 / (2 * a))
  have hfun : (fun k : ℕ ↦ -1 / (2 * a) * (1 / (x - ((k : ℂ) + 1)) + 1 / (x + ((k : ℂ) + 1))).im) =
      (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) := funext fun k ↦ by
    rw [hterm_im k]
    field_simp [ha.ne']
  have hsum_eq : -1 / (2 * a) * -(Real.pi * Real.coth (Real.pi * a) - 1 / a) =
      (Real.pi * a * Real.coth (Real.pi * a) - 1) / (2 * a ^ 2) := by
    field_simp [ha.ne']
  rwa [hfun, hsum_eq] at hscaled

/-- Specialized cotangent series for the denominator $2 n^2 + 2 m^2 - 1$:
$\sum_{m=1}^\infty \frac{1}{2 n^2 + 2 m^2 - 1} =
\frac{\pi \sqrt{4 n^2 - 2}\,\coth(\pi \sqrt{n^2 - 1/2}) - 2}{4 (2 n^2 - 1)}$ for $n \ge 1$. -/
theorem hasSum_inv_two_sq_add_two_sq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / (2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1))
      ((Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
          Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
        (4 * (2 * (n : ℝ) ^ 2 - 1))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have harg_pos : 0 < (n : ℝ) ^ 2 - 1 / 2 := by nlinarith
  set a : ℝ := Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr harg_pos
  have ha_sq : a ^ 2 = (n : ℝ) ^ 2 - 1 / 2 := Real.sq_sqrt harg_pos.le
  have htwo_a : 2 * a = Real.sqrt (4 * (n : ℝ) ^ 2 - 2) := by
    have h4 : 4 * (n : ℝ) ^ 2 - 2 = (2 * a) ^ 2 := by
      calc 4 * (n : ℝ) ^ 2 - 2 = 4 * ((n : ℝ) ^ 2 - 1 / 2) := by ring
        _ = 4 * a ^ 2 := by rw [← ha_sq]
        _ = (2 * a) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by positivity)]
  have hbase := (hasSum_one_div_sq_add_sq ha_pos).mul_left (1 / 2 : ℝ)
  have hfun : (fun k : ℕ ↦ 1 / 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))) =
      (fun k : ℕ ↦ 1 / (2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) := funext fun k ↦ by
    have hden_ne : ((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hden : 2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 =
        2 * (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
      calc 2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1
          = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 - 1 / 2) := by ring
        _ = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * a ^ 2 := by rw [← ha_sq]
        _ = 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by ring
    rw [hden]
    field_simp [hden_ne]
  have hsum_eq : 1 / 2 * ((Real.pi * a * Real.coth (Real.pi * a) - 1) / (2 * a ^ 2)) =
      (Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
          Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
        (4 * (2 * (n : ℝ) ^ 2 - 1)) := by
    have h2a2 : 2 * a ^ 2 = 2 * (n : ℝ) ^ 2 - 1 := by
      calc 2 * a ^ 2 = 2 * ((n : ℝ) ^ 2 - 1 / 2) := by rw [ha_sq]
        _ = 2 * (n : ℝ) ^ 2 - 1 := by ring
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have h2n_ne : 2 * (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have ha_def : Real.sqrt ((n : ℝ) ^ 2 - 1 / 2) = a := rfl
    rw [← htwo_a, h2a2, ha_def]
    field_simp [ha_ne, h2n_ne]
    ring
  rwa [hfun, hsum_eq] at hbase

/-! ### Telescoping Odd-Reciprocal and Odd-Square Series -/

private noncomputable def oddInv (r : ℤ) : ℝ :=
  1 / (2 * (r : ℝ) - 1)

private lemma oddInv_def (r : ℤ) : oddInv r = 1 / (2 * (r : ℝ) - 1) := rfl

private lemma two_mul_intCast_sub_one_ne_zero (r : ℤ) : 2 * (r : ℝ) - 1 ≠ 0 := by
  intro h
  have hz : (2 * r - 1 : ℤ) = 0 := by exact_mod_cast h
  omega

private lemma oddInv_one_sub (r : ℤ) : oddInv (1 - r) = -oddInv r := by
  rw [oddInv_def, oddInv_def]
  push_cast
  have h1 : 2 * (1 - (r : ℝ)) - 1 = -(2 * (r : ℝ) - 1) := by ring
  rw [h1, div_neg]

private lemma tendsto_oddInv_shift_atTop (c : ℤ) :
    Tendsto (fun M : ℕ ↦ oddInv ((M : ℤ) + c)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun M : ℕ ↦ 2 * ((M : ℝ) + (c : ℝ)) - 1) atTop atTop := by
    have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun M : ℕ ↦ (M : ℝ) + (c : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (c : ℝ) h1
    exact tendsto_atTop_add_const_right atTop (-1 : ℝ) (Tendsto.const_mul_atTop two_pos h2)
  refine (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin |>.congr fun M ↦ ?_
  rw [oddInv_def]
  push_cast
  ring

private lemma tendsto_oddInv_neg_shift_atTop (c : ℤ) :
    Tendsto (fun M : ℕ ↦ oddInv (c - (M : ℤ))) atTop (𝓝 0) := by
  have h := (tendsto_oddInv_shift_atTop (1 - c)).neg
  rw [neg_zero] at h
  refine h.congr fun M ↦ ?_
  have h1 : (M : ℤ) + (1 - c) = 1 - (c - (M : ℤ)) := by ring
  rw [h1, oddInv_one_sub, neg_neg]

private lemma hasSum_oddInv_sub_succ_of_pos (c : ℤ) (hc : 1 ≤ c) :
    HasSum (fun m : ℕ ↦ oddInv ((m : ℤ) + c) - oddInv ((m : ℤ) + c + 1)) (oddInv c) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have htel : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, (oddInv ((m : ℤ) + c) - oddInv ((m : ℤ) + c + 1)) =
          oddInv c - oddInv ((M : ℤ) + c) := by
      intro M
      have h := Finset.sum_range_sub' (fun m : ℕ ↦ oddInv ((m : ℤ) + c)) M
      simpa [add_assoc, add_left_comm, add_comm] using h
    simp_rw [htel]
    simpa using (tendsto_const_nhds (x := oddInv c)).sub (tendsto_oddInv_shift_atTop c)
  · intro m
    rw [oddInv_def, oddInv_def, sub_nonneg]
    push_cast
    have hne1 : 2 * ((m : ℝ) + (c : ℝ)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + c)
    have hne2 : 2 * ((m : ℝ) + (c : ℝ) + 1) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + c + 1)
    have hdiff : 1 / (2 * ((m : ℝ) + (c : ℝ)) - 1) -
        1 / (2 * ((m : ℝ) + (c : ℝ) + 1) - 1) =
        2 / ((2 * ((m : ℝ) + (c : ℝ)) - 1) * (2 * ((m : ℝ) + (c : ℝ) + 1) - 1)) := by
      field_simp [hne1, hne2]
      ring
    rw [← sub_nonneg, hdiff]
    have hprod_pos :
        0 < (2 * ((m : ℝ) + (c : ℝ)) - 1) * (2 * ((m : ℝ) + (c : ℝ) + 1) - 1) := by
      have hz : (0 : ℤ) < (2 * ((m : ℤ) + c) - 1) * (2 * ((m : ℤ) + c + 1) - 1) := by
        exact mul_pos (by omega) (by omega)
      have hreal : (0 : ℝ) < ((2 * ((m : ℤ) + c) - 1) * (2 * ((m : ℤ) + c + 1) - 1) : ℤ) := by
        exact_mod_cast hz
      push_cast at hreal
      exact hreal
    exact div_nonneg zero_le_two hprod_pos.le

private lemma hasSum_oddInv_sub_succ (c : ℤ) :
    HasSum (fun m : ℕ ↦ oddInv ((m : ℤ) + c) - oddInv ((m : ℤ) + c + 1)) (oddInv c) := by
  let N : ℕ := (1 - c).toNat
  have hcN : 1 ≤ (N : ℤ) + c := by
    have hN : 1 - c ≤ (N : ℤ) := Int.self_le_toNat (1 - c)
    omega
  have htel :
      ∑ m ∈ Finset.range N, (oddInv ((m : ℤ) + c) - oddInv ((m : ℤ) + c + 1)) =
        oddInv c - oddInv ((N : ℤ) + c) := by
    have h := Finset.sum_range_sub' (fun m : ℕ ↦ oddInv ((m : ℤ) + c)) N
    simpa [add_assoc, add_left_comm, add_comm] using h
  have hsplit :
      oddInv c =
        oddInv ((N : ℤ) + c) +
          ∑ m ∈ Finset.range N, (oddInv ((m : ℤ) + c) - oddInv ((m : ℤ) + c + 1)) := by
    rw [htel, add_sub_cancel]
  rw [hsplit, ← hasSum_nat_add_iff' N, add_sub_cancel_right]
  convert hasSum_oddInv_sub_succ_of_pos ((N : ℤ) + c) hcN using 1
  ext m
  have h1 : ((m + N : ℕ) : ℤ) + c = (m : ℤ) + ((N : ℤ) + c) := by push_cast; ring
  rw [h1]

private lemma hasSum_oddInv_sub_sub_succ (c : ℤ) :
    HasSum (fun m : ℕ ↦ oddInv (c - (m : ℤ)) - oddInv (c - (m : ℤ) - 1)) (oddInv c) := by
  have h := (hasSum_oddInv_sub_succ (1 - c)).neg
  have hfun : (fun m : ℕ ↦ -(oddInv ((m : ℤ) + (1 - c)) - oddInv ((m : ℤ) + (1 - c) + 1))) =
      (fun m : ℕ ↦ oddInv (c - (m : ℤ)) - oddInv (c - (m : ℤ) - 1)) := funext fun m ↦ by
    have h1 : (m : ℤ) + (1 - c) = 1 - (c - (m : ℤ)) := by ring
    have h2 : (m : ℤ) + (1 - c) + 1 = 1 - (c - (m : ℤ) - 1) := by ring
    have ht1 : oddInv ((m : ℤ) + (1 - c)) = -oddInv (c - (m : ℤ)) := by
      rw [h1, oddInv_one_sub]
    have ht2 : oddInv ((m : ℤ) + (1 - c) + 1) = -oddInv (c - (m : ℤ) - 1) := by
      rw [h2, oddInv_one_sub]
    rw [ht1, ht2]
    ring
  have hsum_eq : -oddInv (1 - c) = oddInv c := by
    rw [oddInv_one_sub, neg_neg]
  rwa [hfun, hsum_eq] at h

private lemma hasSum_oddInv_symm_shift (k : ℕ) :
    HasSum (fun m : ℕ ↦ oddInv ((m : ℤ) + 1 - (k : ℤ)) - oddInv ((m : ℤ) + 1 + (k : ℤ))) 0 := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, add_zero, sub_self]
    exact hasSum_zero
  | succ k ih =>
    have hstep1 := hasSum_oddInv_sub_succ (-(k : ℤ))
    have hstep2 := hasSum_oddInv_sub_succ ((k : ℤ) + 1)
    have hcomb := (ih.add hstep1).add hstep2
    have hfun :
        (fun m : ℕ ↦
          oddInv ((m : ℤ) + 1 - (k : ℤ)) - oddInv ((m : ℤ) + 1 + (k : ℤ)) +
            (oddInv ((m : ℤ) + -(k : ℤ)) - oddInv ((m : ℤ) + -(k : ℤ) + 1)) +
            (oddInv ((m : ℤ) + ((k : ℤ) + 1)) - oddInv ((m : ℤ) + ((k : ℤ) + 1) + 1))) =
        (fun m : ℕ ↦
          oddInv ((m : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) -
            oddInv ((m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ))) := funext fun m ↦ by
      have ha : (m : ℤ) + -(k : ℤ) = (m : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hb : (m : ℤ) + -(k : ℤ) + 1 = (m : ℤ) + 1 - (k : ℤ) := by ring
      have hc : (m : ℤ) + ((k : ℤ) + 1) = (m : ℤ) + 1 + (k : ℤ) := by ring
      have hd : (m : ℤ) + ((k : ℤ) + 1) + 1 = (m : ℤ) + 1 + ((k + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hb, hd, ha, hc]
      ring
    have hsum_eq : (0 : ℝ) + oddInv (-(k : ℤ)) + oddInv ((k : ℤ) + 1) = 0 := by
      have h1 : -(k : ℤ) = 1 - ((k : ℤ) + 1) := by ring
      rw [h1, oddInv_one_sub]
      ring
    rwa [hfun, hsum_eq] at hcomb

private lemma hasSum_oddInv_odd_pair (j : ℕ) (hj : 1 ≤ j) :
    HasSum
      (fun m : ℕ ↦ oddInv ((m : ℤ) + 1 - ((j : ℤ) - 1)) - oddInv ((m : ℤ) + 1 + (j : ℤ)))
      (1 / (2 * (j : ℝ) - 1)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h := hasSum_oddInv_sub_succ 1
    have hfun : (fun m : ℕ ↦ oddInv ((m : ℤ) + 1) - oddInv ((m : ℤ) + 1 + 1)) =
        (fun m : ℕ ↦ oddInv ((m : ℤ) + 1 - ((1 : ℤ) - 1)) - oddInv ((m : ℤ) + 1 + (1 : ℤ))) :=
      funext fun m ↦ by
        congr 1
    have hsum_eq : oddInv 1 = 1 / (2 * ((1 : ℕ) : ℝ) - 1) := by
      rw [oddInv_def]
      norm_num
    rwa [hfun, hsum_eq] at h
  | succ j hj ih =>
    have hstep1 := hasSum_oddInv_sub_succ (1 - (j : ℤ))
    have hstep2 := hasSum_oddInv_sub_succ ((j : ℤ) + 1)
    have hcomb := (ih.add hstep1).add hstep2
    have hfun :
        (fun m : ℕ ↦
          oddInv ((m : ℤ) + 1 - ((j : ℤ) - 1)) - oddInv ((m : ℤ) + 1 + (j : ℤ)) +
            (oddInv ((m : ℤ) + (1 - (j : ℤ))) - oddInv ((m : ℤ) + (1 - (j : ℤ)) + 1)) +
            (oddInv ((m : ℤ) + ((j : ℤ) + 1)) - oddInv ((m : ℤ) + ((j : ℤ) + 1) + 1))) =
        (fun m : ℕ ↦
          oddInv ((m : ℤ) + 1 - (((j + 1 : ℕ) : ℤ) - 1)) -
            oddInv ((m : ℤ) + 1 + ((j + 1 : ℕ) : ℤ))) := funext fun m ↦ by
      have ha : (m : ℤ) + (1 - (j : ℤ)) = (m : ℤ) + 1 - (((j + 1 : ℕ) : ℤ) - 1) := by
        push_cast; ring
      have hb : (m : ℤ) + (1 - (j : ℤ)) + 1 = (m : ℤ) + 1 - ((j : ℤ) - 1) := by ring
      have hc : (m : ℤ) + ((j : ℤ) + 1) = (m : ℤ) + 1 + (j : ℤ) := by ring
      have hd : (m : ℤ) + ((j : ℤ) + 1) + 1 = (m : ℤ) + 1 + ((j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hb, hd, ha, hc]
      ring
    have hsum_eq :
        1 / (2 * (j : ℝ) - 1) + oddInv (1 - (j : ℤ)) + oddInv ((j : ℤ) + 1) =
          1 / (2 * ((j + 1 : ℕ) : ℝ) - 1) := by
      rw [oddInv_one_sub, oddInv_def, oddInv_def]
      push_cast
      have hne1 : 2 * (j : ℝ) - 1 ≠ 0 := by
        simpa using two_mul_intCast_sub_one_ne_zero (j : ℤ)
      have hne2 : 2 * ((j : ℝ) + 1) - 1 ≠ 0 := by
        simpa using two_mul_intCast_sub_one_ne_zero ((j : ℤ) + 1)
      field_simp [hne1, hne2]
      ring
    rwa [hfun, hsum_eq] at hcomb

/-- Telescoping series for odd squares:
$\sum_{m=1}^\infty \frac{1}{4 m^2 - (2j - 1)^2} = \frac{1}{2 (2j - 1)^2}$ for $j \ge 1$. -/
theorem hasSum_inv_four_sq_sub_odd_sq (j : ℕ) (hj : 1 ≤ j) :
    HasSum (fun m : ℕ ↦ 1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - (2 * (j : ℝ) - 1) ^ 2))
      (1 / (2 * (2 * (j : ℝ) - 1) ^ 2)) := by
  have hj_ne : 2 * (j : ℝ) - 1 ≠ 0 := by
    simpa using two_mul_intCast_sub_one_ne_zero (j : ℤ)
  have hbase := (hasSum_oddInv_odd_pair j hj).mul_left (1 / (2 * (2 * (j : ℝ) - 1)))
  have hfun :
      (fun m : ℕ ↦
        1 / (2 * (2 * (j : ℝ) - 1)) *
          (oddInv ((m : ℤ) + 1 - ((j : ℤ) - 1)) - oddInv ((m : ℤ) + 1 + (j : ℤ)))) =
      (fun m : ℕ ↦ 1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - (2 * (j : ℝ) - 1) ^ 2)) := funext fun m ↦ by
    rw [oddInv_def, oddInv_def]
    push_cast
    have hne1 : 2 * ((m : ℝ) + 1 - ((j : ℝ) - 1)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + 1 - ((j : ℤ) - 1))
    have hne2 : 2 * ((m : ℝ) + 1 + (j : ℝ)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + 1 + (j : ℤ))
    have hfac : 4 * ((m : ℝ) + 1) ^ 2 - (2 * (j : ℝ) - 1) ^ 2 =
        (2 * ((m : ℝ) + 1 - ((j : ℝ) - 1)) - 1) * (2 * ((m : ℝ) + 1 + (j : ℝ)) - 1) := by ring
    rw [hfac]
    field_simp [hj_ne, hne1, hne2]
    ring
  have hsum_eq :
      1 / (2 * (2 * (j : ℝ) - 1)) * (1 / (2 * (j : ℝ) - 1)) =
        1 / (2 * (2 * (j : ℝ) - 1) ^ 2) := by
    field_simp [hj_ne]
  rwa [hfun, hsum_eq] at hbase

/-- Special case $j = 1$ of `hasSum_inv_four_sq_sub_odd_sq`:
$\sum_{m=1}^\infty \frac{1}{4 m^2 - 1} = \frac{1}{2}$. -/
theorem hasSum_inv_four_sq_sub_one :
    HasSum (fun m : ℕ ↦ 1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)) (1 / 2) := by
  convert hasSum_inv_four_sq_sub_odd_sq 1 le_rfl using 2 <;> norm_num

/-- Combined mode-difference series
$\sum_{m=1}^\infty \left(\frac{1}{4(n+m)^2 - 1} + \frac{1}{4(n-m)^2 - 1}\right) =
-\frac{1}{4n^2 - 1}$ for $n \ge 1$. -/
theorem hasSum_inv_four_add_sq_add_sub_sq {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun m : ℕ ↦
        1 / (4 * ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1) +
          1 / (4 * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 - 1))
      (-1 / (4 * (n : ℝ) ^ 2 - 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := (hasSum_oddInv_sub_succ ((n : ℤ) + 1)).mul_left (1 / 2 : ℝ)
  have h2 := (hasSum_oddInv_sub_sub_succ (n : ℤ)).mul_left (-(1 / 2 : ℝ))
  have hcomb := h1.add h2
  have hfun :
      (fun m : ℕ ↦
        1 / 2 * (oddInv ((m : ℤ) + ((n : ℤ) + 1)) - oddInv ((m : ℤ) + ((n : ℤ) + 1) + 1)) +
          -(1 / 2) * (oddInv ((n : ℤ) - (m : ℤ)) - oddInv ((n : ℤ) - (m : ℤ) - 1))) =
      (fun m : ℕ ↦
        1 / (4 * ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1) +
          1 / (4 * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 - 1)) := funext fun m ↦ by
    rw [oddInv_def, oddInv_def, oddInv_def, oddInv_def]
    push_cast
    have ha : 2 * ((m : ℝ) + ((n : ℝ) + 1)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + ((n : ℤ) + 1))
    have hb : 2 * ((m : ℝ) + ((n : ℝ) + 1) + 1) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + ((n : ℤ) + 1) + 1)
    have hc : 2 * ((n : ℝ) - (m : ℝ)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((n : ℤ) - (m : ℤ))
    have hd : 2 * ((n : ℝ) - (m : ℝ) - 1) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((n : ℤ) - (m : ℤ) - 1)
    have hf1 : 4 * ((n : ℝ) + ((m : ℝ) + 1)) ^ 2 - 1 =
        (2 * ((m : ℝ) + ((n : ℝ) + 1)) - 1) * (2 * ((m : ℝ) + ((n : ℝ) + 1) + 1) - 1) := by ring
    have hf2 : 4 * ((n : ℝ) - ((m : ℝ) + 1)) ^ 2 - 1 =
        (2 * ((n : ℝ) - (m : ℝ)) - 1) * (2 * ((n : ℝ) - (m : ℝ) - 1) - 1) := by ring
    rw [hf1, hf2]
    field_simp [ha, hb, hc, hd]
    ring
  have hsum_eq :
      1 / 2 * oddInv ((n : ℤ) + 1) + -(1 / 2) * oddInv (n : ℤ) =
        -1 / (4 * (n : ℝ) ^ 2 - 1) := by
    rw [oddInv_def, oddInv_def]
    push_cast
    have he1 : 2 * ((n : ℝ) + 1) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((n : ℤ) + 1)
    have he2 : 2 * (n : ℝ) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero (n : ℤ)
    have he3 : 4 * (n : ℝ) ^ 2 - 1 = (2 * ((n : ℝ) + 1) - 1) * (2 * (n : ℝ) - 1) := by ring
    rw [he3]
    field_simp [he1, he2]
    ring
  rwa [hfun, hsum_eq] at hcomb

/-- Weighted antisymmetric mode-difference series
$\sum_{m=1}^\infty m \left(\frac{1}{4(n+m)^2 - 1} - \frac{1}{4(n-m)^2 - 1}\right) = 0$
for $n \ge 1$. -/
theorem hasSum_mul_inv_four_add_sq_sub_sub_sq {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) *
          (1 / (4 * ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1) -
            1 / (4 * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 - 1)))
      0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 := (hasSum_oddInv_symm_shift n).mul_left (-(1 / 4 : ℝ))
  have hs2 := (hasSum_oddInv_odd_pair n hn).mul_left (-(1 / 4 : ℝ))
  have hs2b := (hasSum_oddInv_sub_succ ((n : ℤ) + 1)).mul_left (-(1 / 4 : ℝ))
  have hs3 := (hasSum_inv_four_add_sq_add_sub_sq hn).mul_left (-(n : ℝ))
  have hcomb := ((hs1.add hs2).add hs2b).add hs3
  have hfun :
      (fun m : ℕ ↦
        -(1 / 4) * (oddInv ((m : ℤ) + 1 - (n : ℤ)) - oddInv ((m : ℤ) + 1 + (n : ℤ))) +
          -(1 / 4) * (oddInv ((m : ℤ) + 1 - ((n : ℤ) - 1)) - oddInv ((m : ℤ) + 1 + (n : ℤ))) +
          -(1 / 4) * (oddInv ((m : ℤ) + ((n : ℤ) + 1)) - oddInv ((m : ℤ) + ((n : ℤ) + 1) + 1)) +
          -(n : ℝ) *
            (1 / (4 * ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1) +
              1 / (4 * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 - 1))) =
      (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) *
          (1 / (4 * ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1) -
            1 / (4 * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 - 1))) := funext fun m ↦ by
    simp only [oddInv_def]
    push_cast
    have ha : 2 * ((m : ℝ) + 1 - (n : ℝ)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + 1 - (n : ℤ))
    have hb : 2 * ((m : ℝ) + 1 + (n : ℝ)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + 1 + (n : ℤ))
    have hc : 2 * ((m : ℝ) + 1 - ((n : ℝ) - 1)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + 1 - ((n : ℤ) - 1))
    have hf1 : 4 * ((n : ℝ) + ((m : ℝ) + 1)) ^ 2 - 1 =
        (2 * ((m : ℝ) + 1 + (n : ℝ)) - 1) * (2 * ((m : ℝ) + 1 + (n : ℝ)) + 1) := by ring
    have hf2 : 4 * ((n : ℝ) - ((m : ℝ) + 1)) ^ 2 - 1 =
        (2 * ((m : ℝ) + 1 - (n : ℝ)) - 1) * (2 * ((m : ℝ) + 1 - ((n : ℝ) - 1)) - 1) := by ring
    have he1 : 2 * ((m : ℝ) + 1 + (n : ℝ)) + 1 ≠ 0 := by
      have h : 2 * ((m : ℝ) + 1 + (n : ℝ)) + 1 = 2 * (((m : ℤ) + 1 + (n : ℤ) + 1 : ℤ) : ℝ) - 1 := by
        push_cast; ring
      rw [h]
      exact two_mul_intCast_sub_one_ne_zero _
    have hb2 : 2 * ((m : ℝ) + ((n : ℝ) + 1)) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + ((n : ℤ) + 1))
    have he2 : 2 * ((m : ℝ) + ((n : ℝ) + 1) + 1) - 1 ≠ 0 := by
      simpa using two_mul_intCast_sub_one_ne_zero ((m : ℤ) + ((n : ℤ) + 1) + 1)
    rw [hf1, hf2]
    field_simp [ha, hb, hb2, hc, he1, he2]
    ring
  have hsum_eq :
      -(1 / 4 : ℝ) * 0 + -(1 / 4 : ℝ) * (1 / (2 * (n : ℝ) - 1)) +
        -(1 / 4 : ℝ) * oddInv ((n : ℤ) + 1) +
        -(n : ℝ) * (-1 / (4 * (n : ℝ) ^ 2 - 1)) = 0 := by
    rw [oddInv_def]
    push_cast
    have h4n : 4 * (n : ℝ) ^ 2 - 1 = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) := by ring
    have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by nlinarith
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by nlinarith
    have he2b : 2 * ((n : ℝ) + 1) - 1 ≠ 0 := by nlinarith
    rw [h4n]
    field_simp [h2n, h2n1, he2b]
    ring
  rwa [hfun, hsum_eq] at hcomb

/-! ### Exact Mode-Sum Definitions & Reductions (`COM50`–`COM130`, `L60`–`L100`) -/

/-- Double-mode summand $s^{(X)}_{nm}$ for the center-of-mass covariance (Eq. `COM50`). -/
@[expose] noncomputable def comTerm (n m : ℕ) (τ : ℝ) : ℝ :=
  -16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.exp (-eigenvalue n * |τ|) /
    ((4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1) *
      (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))

/-- Definitional formula for `comTerm`. -/
lemma comTerm_def (n m : ℕ) (τ : ℝ) :
    comTerm n m τ =
      -16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.exp (-eigenvalue n * |τ|) /
        ((4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1) *
          (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1)) := rfl

/-- Reduced single-mode coefficient $r_n^{(X)}$ for the center-of-mass covariance
(Eq. `COM110`). -/
@[expose] noncomputable def comCoeff (n : ℕ) : ℝ :=
  (8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
      2 * Real.pi * (4 * (n : ℝ) ^ 2 - 1) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
        Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
    ((4 * (n : ℝ) ^ 2 - 1) ^ 2 * (128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1))

/-- Definitional formula for `comCoeff`. -/
lemma comCoeff_def (n : ℕ) :
    comCoeff n =
      (8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
          2 * Real.pi * (4 * (n : ℝ) ^ 2 - 1) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
            Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
        ((4 * (n : ℝ) ^ 2 - 1) ^ 2 *
          (128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1)) := rfl

/-- Branching-noise mode factor $s^{(b)}_{nm}$ for the swarm-radius covariance (Eq. `L80`). -/
@[expose] noncomputable def radiusBranchingTerm (n m : ℕ) : ℝ :=
  -(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
    2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2

/-- Definitional formula for `radiusBranchingTerm`. -/
lemma radiusBranchingTerm_def (n m : ℕ) :
    radiusBranchingTerm n m =
      -(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
        2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2 := rfl

/-- Diffusion-noise mode factor $s^{(d)}_{nm}$ for the swarm-radius covariance (Eq. `L70`). -/
@[expose] noncomputable def radiusDiffusionTerm (n m : ℕ) : ℝ :=
  8 * (n : ℝ) * (m : ℝ) * (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1))

/-- Definitional formula for `radiusDiffusionTerm`. -/
lemma radiusDiffusionTerm_def (n m : ℕ) :
    radiusDiffusionTerm n m =
      8 * (n : ℝ) * (m : ℝ) *
        (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) := rfl

/-- Reduced single-mode coefficient $r_n^{(\ell)}$ for the swarm-radius covariance
(Eq. `L100`). -/
@[expose] noncomputable def radiusCoeff (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
    Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) /
    (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)

/-- Definitional formula for `radiusCoeff`. -/
lemma radiusCoeff_def (n : ℕ) :
    radiusCoeff n =
      (n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
        Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) /
        (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := rfl

/-! #### Denominator Non-Vanishing & Positivity Bounds -/

private lemma four_add_sq_sub_one_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < 4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private lemma four_sub_sq_sub_one_ne_zero (n m : ℕ) :
    4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1 ≠ 0 := by
  intro h
  have hz : (4 * ((n : ℤ) - (m : ℤ)) ^ 2 - 1 : ℤ) = 0 := by exact_mod_cast h
  have hsq : (2 * ((n : ℤ) - (m : ℤ))) ^ 2 = 1 := by linarith
  have hcases := sq_eq_one_iff.mp hsq
  omega

private lemma four_sq_sub_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 4 * (n : ℝ) ^ 2 - 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma two_sq_add_two_sq_sub_one_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private lemma two_sq_sub_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 2 * (n : ℝ) ^ 2 - 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma quartic_poly_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (8 * (n : ℝ) ^ 2 - 2)]

private lemma sextic_poly_factor (x : ℝ) :
    128 * x ^ 6 - 128 * x ^ 4 + 34 * x ^ 2 - 1 =
      (2 * x ^ 2 - 1) * (64 * x ^ 4 - 32 * x ^ 2 + 1) := by
  ring

private lemma sextic_poly_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1 := by
  rw [sextic_poly_factor]
  exact mul_pos (two_sq_sub_one_pos hn) (quartic_poly_pos hn)

/-- Positivity of the reduced swarm-radius mode coefficient $r_n^{(\ell)} > 0$ for $n \ge 1$. -/
theorem radiusCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < radiusCoeff n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have harg1 : 0 < 4 * (n : ℝ) ^ 2 - 2 := by nlinarith
  have harg2 : 0 < (n : ℝ) ^ 2 - 1 / 2 := by nlinarith
  rw [radiusCoeff_def]
  exact div_pos
    (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr harg1))
      (Real.coth_pos_of_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr harg2))))
    (quartic_poly_pos hn)

/-- Ground-state COM coefficient $r_1^{(X)}$ (Eq. `COM130`). -/
theorem comCoeff_one :
    comCoeff 1 =
      (264 - 18 * Real.sqrt 2 * Real.pi * Real.coth (Real.pi / Real.sqrt 2)) / 297 := by
  rw [comCoeff_def]
  have h1 : 4 * ((1 : ℕ) : ℝ) ^ 2 - 2 = 2 := by norm_num
  have h2 : ((1 : ℕ) : ℝ) ^ 2 - 1 / 2 = 1 / 2 := by norm_num
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  rw [h1, h2, hsqrt, ← div_eq_mul_inv]
  ring

/-! #### Partial-Fraction Reductions for `comTerm`, `radiusBranchingTerm`, `radiusDiffusionTerm` -/

private lemma comTerm_partial_fraction {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (τ : ℝ) :
    comTerm n m τ =
      Real.exp (-eigenvalue n * |τ|) *
        ((-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) /
              ((4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))) *
            (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) +
          (-2 * (64 * (n : ℝ) ^ 4 - 1) /
              ((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))) *
            ((m : ℝ) * (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1))) +
          (-8 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            (1 / (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) := by
  have hd1 := (four_add_sq_sub_one_pos hn hm).ne'
  have hd2 := four_sub_sq_sub_one_ne_zero n m
  have hd3 := (two_sq_add_two_sq_sub_one_pos hn hm).ne'
  have hd4 := (quartic_poly_pos hn).ne'
  have hd5 := (four_sq_sub_one_pos hn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [comTerm_def,
    show -16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.exp (-eigenvalue n * |τ|) /
        ((4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1) *
          (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1)) =
      Real.exp (-eigenvalue n * |τ|) *
        (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) /
          ((4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1) *
            (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) by ring]
  congr 1
  set d1 := 4 * ((n : ℝ) + m) ^ 2 - 1
  set d2 := 4 * ((n : ℝ) - m) ^ 2 - 1
  set d3 := 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1
  set d4 := 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1
  set d5 := 4 * (n : ℝ) ^ 2 - 1
  have hD : (n : ℝ) * d1 * d2 * d3 * d4 * d5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn_ne hd1) hd2) hd3) hd4) hd5
  apply mul_right_cancel₀ hD
  have hL : (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / (d1 * d2 * d3)) *
      ((n : ℝ) * d1 * d2 * d3 * d4 * d5) =
      -16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * (n : ℝ) * d4 * d5 := by
    calc (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / (d1 * d2 * d3)) *
          ((n : ℝ) * d1 * d2 * d3 * d4 * d5)
        = ((-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / (d1 * d2 * d3)) * (d1 * d2 * d3)) *
            (n : ℝ) * d4 * d5 := by ring
      _ = -16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * (n : ℝ) * d4 * d5 := by
          rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)]
  have hR1 : (-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) / (d5 * d4)) * (1 / d1 + 1 / d2) *
      ((n : ℝ) * d1 * d2 * d3 * d4 * d5) =
      -4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) * (n : ℝ) * (d2 + d1) * d3 := by
    calc (-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) / (d5 * d4)) * (1 / d1 + 1 / d2) *
          ((n : ℝ) * d1 * d2 * d3 * d4 * d5)
        = ((-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) / (d5 * d4)) * (d5 * d4)) *
            (n : ℝ) * (((1 / d1) * d1) * d2 + ((1 / d2) * d2) * d1) * d3 := by ring
      _ = -4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) * (n : ℝ) * (d2 + d1) * d3 := by
          rw [div_mul_cancel₀ _ (mul_ne_zero hd5 hd4), div_mul_cancel₀ _ hd1,
            div_mul_cancel₀ _ hd2]; ring
  have hR2 : (-2 * (64 * (n : ℝ) ^ 4 - 1) / ((n : ℝ) * d5 * d4)) *
      ((m : ℝ) * (1 / d1 - 1 / d2)) * ((n : ℝ) * d1 * d2 * d3 * d4 * d5) =
      -2 * (64 * (n : ℝ) ^ 4 - 1) * (m : ℝ) * (d2 - d1) * d3 := by
    calc (-2 * (64 * (n : ℝ) ^ 4 - 1) / ((n : ℝ) * d5 * d4)) *
          ((m : ℝ) * (1 / d1 - 1 / d2)) * ((n : ℝ) * d1 * d2 * d3 * d4 * d5)
        = ((-2 * (64 * (n : ℝ) ^ 4 - 1) / ((n : ℝ) * d5 * d4)) * ((n : ℝ) * d5 * d4)) *
            (m : ℝ) * (((1 / d1) * d1) * d2 - ((1 / d2) * d2) * d1) * d3 := by ring
      _ = -2 * (64 * (n : ℝ) ^ 4 - 1) * (m : ℝ) * (d2 - d1) * d3 := by
          rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hn_ne hd5) hd4), div_mul_cancel₀ _ hd1,
            div_mul_cancel₀ _ hd2]; ring
  have hR3 : (-8 / d4) * (1 / d3) * ((n : ℝ) * d1 * d2 * d3 * d4 * d5) =
      -8 * (n : ℝ) * d1 * d2 * d5 := by
    calc (-8 / d4) * (1 / d3) * ((n : ℝ) * d1 * d2 * d3 * d4 * d5)
        = ((-8 / d4) * d4) * ((1 / d3) * d3) * (n : ℝ) * d1 * d2 * d5 := by ring
      _ = -8 * (n : ℝ) * d1 * d2 * d5 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd3]; ring
  rw [add_mul, add_mul, hL, hR1, hR2, hR3]
  dsimp only [d1, d2, d3, d4, d5]
  ring

private lemma radiusBranching_partial_fraction {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N τ : ℝ) :
    (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
        radiusBranchingTerm n m =
      (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
        ((-(16 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) +
          (-8 * (n : ℝ) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((m : ℝ) * (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1))) +
          (2 / (4 * (n : ℝ) ^ 2 - 1)) * (1 / (4 * (m : ℝ) ^ 2 - 1)) +
          ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            (1 / (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) := by
  have hd1 := (four_add_sq_sub_one_pos hn hm).ne'
  have hd2 := four_sub_sq_sub_one_ne_zero n m
  have hd3 := (two_sq_add_two_sq_sub_one_pos hn hm).ne'
  have hd4 := (quartic_poly_pos hn).ne'
  have hd5 := (four_sq_sub_one_pos hn).ne'
  have hd6 := (four_sq_sub_one_pos hm).ne'
  rw [radiusBranchingTerm_def,
    show (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
        (-(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
          2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2) =
      (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
        ((1 / (2 * (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) *
          (-(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
            2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2)) by ring]
  congr 1
  set d1 := 4 * ((n : ℝ) + m) ^ 2 - 1
  set d2 := 4 * ((n : ℝ) - m) ^ 2 - 1
  set d3 := 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1
  set d4 := 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1
  set d5 := 4 * (n : ℝ) ^ 2 - 1
  set d6 := 4 * (m : ℝ) ^ 2 - 1
  have hD : 2 * d1 * d2 * d3 * d4 * d5 * d6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd1)
      hd2) hd3) hd4) hd5) hd6
  apply mul_right_cancel₀ hD
  have hL : (1 / (2 * d3)) * (-(1 / d1) - 1 / d2 + 2 / d5 + 2 / d6 + 2) *
      (2 * d1 * d2 * d3 * d4 * d5 * d6) =
      (-d2 * d5 * d6 - d1 * d5 * d6 + 2 * d1 * d2 * d6 + 2 * d1 * d2 * d5 +
        2 * d1 * d2 * d5 * d6) * d4 := by
    calc (1 / (2 * d3)) * (-(1 / d1) - 1 / d2 + 2 / d5 + 2 / d6 + 2) *
          (2 * d1 * d2 * d3 * d4 * d5 * d6)
        = ((1 / (2 * d3)) * (2 * d3)) *
            (-((1 / d1) * d1) * d2 * d5 * d6 - ((1 / d2) * d2) * d1 * d5 * d6 +
              ((2 / d5) * d5) * d1 * d2 * d6 + ((2 / d6) * d6) * d1 * d2 * d5 +
              2 * d1 * d2 * d5 * d6) * d4 := by ring
      _ = (-d2 * d5 * d6 - d1 * d5 * d6 + 2 * d1 * d2 * d6 + 2 * d1 * d2 * d5 +
            2 * d1 * d2 * d5 * d6) * d4 := by
          rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hd3), div_mul_cancel₀ _ hd1,
            div_mul_cancel₀ _ hd2, div_mul_cancel₀ _ hd5, div_mul_cancel₀ _ hd6]; ring
  have hR1 : (-(16 * (n : ℝ) ^ 2 - 1) / d4) * (1 / d1 + 1 / d2) *
      (2 * d1 * d2 * d3 * d4 * d5 * d6) =
      2 * (-(16 * (n : ℝ) ^ 2 - 1)) * (d2 + d1) * d3 * d5 * d6 := by
    calc (-(16 * (n : ℝ) ^ 2 - 1) / d4) * (1 / d1 + 1 / d2) *
          (2 * d1 * d2 * d3 * d4 * d5 * d6)
        = 2 * ((-(16 * (n : ℝ) ^ 2 - 1) / d4) * d4) *
            (((1 / d1) * d1) * d2 + ((1 / d2) * d2) * d1) * d3 * d5 * d6 := by ring
      _ = 2 * (-(16 * (n : ℝ) ^ 2 - 1)) * (d2 + d1) * d3 * d5 * d6 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2]; ring
  have hR2 : (-8 * (n : ℝ) / d4) * ((m : ℝ) * (1 / d1 - 1 / d2)) *
      (2 * d1 * d2 * d3 * d4 * d5 * d6) =
      2 * (-8 * (n : ℝ)) * (m : ℝ) * (d2 - d1) * d3 * d5 * d6 := by
    calc (-8 * (n : ℝ) / d4) * ((m : ℝ) * (1 / d1 - 1 / d2)) *
          (2 * d1 * d2 * d3 * d4 * d5 * d6)
        = 2 * ((-8 * (n : ℝ) / d4) * d4) * (m : ℝ) *
            (((1 / d1) * d1) * d2 - ((1 / d2) * d2) * d1) * d3 * d5 * d6 := by ring
      _ = 2 * (-8 * (n : ℝ)) * (m : ℝ) * (d2 - d1) * d3 * d5 * d6 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2]; ring
  have hR3 : (2 / d5) * (1 / d6) * (2 * d1 * d2 * d3 * d4 * d5 * d6) =
      4 * d1 * d2 * d3 * d4 := by
    calc (2 / d5) * (1 / d6) * (2 * d1 * d2 * d3 * d4 * d5 * d6)
        = 2 * ((2 / d5) * d5) * ((1 / d6) * d6) * d1 * d2 * d3 * d4 := by ring
      _ = 4 * d1 * d2 * d3 * d4 := by rw [div_mul_cancel₀ _ hd5, div_mul_cancel₀ _ hd6]; ring
  have hR4 : ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * (1 / d3) *
      (2 * d1 * d2 * d3 * d4 * d5 * d6) =
      2 * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) * d1 * d2 * d5 * d6 := by
    calc ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * (1 / d3) *
          (2 * d1 * d2 * d3 * d4 * d5 * d6)
        = 2 * (((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * d4) *
            ((1 / d3) * d3) * d1 * d2 * d5 * d6 := by ring
      _ = 2 * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) * d1 * d2 * d5 * d6 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd3]; ring
  rw [add_mul, add_mul, add_mul, hL, hR1, hR2, hR3, hR4]
  dsimp only [d1, d2, d3, d4, d5, d6]
  ring

private lemma radiusDiffusion_partial_fraction {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N τ : ℝ) :
    (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
        radiusDiffusionTerm n m =
      (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
        ((-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) /
              (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) +
          (-8 * (n : ℝ) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((m : ℝ) * (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1))) +
          ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            (1 / (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) := by
  have hd1 := (four_add_sq_sub_one_pos hn hm).ne'
  have hd2 := four_sub_sq_sub_one_ne_zero n m
  have hd3 := (two_sq_add_two_sq_sub_one_pos hn hm).ne'
  have hd4 := (quartic_poly_pos hn).ne'
  rw [radiusDiffusionTerm_def,
    show (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
        (8 * (n : ℝ) * (m : ℝ) *
          (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1))) =
      (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
        ((1 / (2 * (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) *
          (8 * (n : ℝ) * (m : ℝ) *
            (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)))) by ring]
  congr 1
  set d1 := 4 * ((n : ℝ) + m) ^ 2 - 1
  set d2 := 4 * ((n : ℝ) - m) ^ 2 - 1
  set d3 := 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1
  set d4 := 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1
  have hD : 2 * d1 * d2 * d3 * d4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd1) hd2) hd3) hd4
  apply mul_right_cancel₀ hD
  have hL : (1 / (2 * d3)) * (8 * (n : ℝ) * (m : ℝ) * (1 / d1 - 1 / d2)) *
      (2 * d1 * d2 * d3 * d4) =
      8 * (n : ℝ) * (m : ℝ) * (d2 - d1) * d4 := by
    calc (1 / (2 * d3)) * (8 * (n : ℝ) * (m : ℝ) * (1 / d1 - 1 / d2)) *
          (2 * d1 * d2 * d3 * d4)
        = ((1 / (2 * d3)) * (2 * d3)) * (8 * (n : ℝ) * (m : ℝ)) *
            (((1 / d1) * d1) * d2 - ((1 / d2) * d2) * d1) * d4 := by ring
      _ = 8 * (n : ℝ) * (m : ℝ) * (d2 - d1) * d4 := by
          rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hd3), div_mul_cancel₀ _ hd1,
            div_mul_cancel₀ _ hd2]; ring
  have hR1 : (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / d4) * (1 / d1 + 1 / d2) *
      (2 * d1 * d2 * d3 * d4) =
      2 * (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1)) * (d2 + d1) * d3 := by
    calc (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / d4) * (1 / d1 + 1 / d2) *
          (2 * d1 * d2 * d3 * d4)
        = 2 * ((-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / d4) * d4) *
            (((1 / d1) * d1) * d2 + ((1 / d2) * d2) * d1) * d3 := by ring
      _ = 2 * (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1)) * (d2 + d1) * d3 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2]; ring
  have hR2 : (-8 * (n : ℝ) / d4) * ((m : ℝ) * (1 / d1 - 1 / d2)) *
      (2 * d1 * d2 * d3 * d4) =
      2 * (-8 * (n : ℝ)) * (m : ℝ) * (d2 - d1) * d3 := by
    calc (-8 * (n : ℝ) / d4) * ((m : ℝ) * (1 / d1 - 1 / d2)) *
          (2 * d1 * d2 * d3 * d4)
        = 2 * ((-8 * (n : ℝ) / d4) * d4) * (m : ℝ) *
            (((1 / d1) * d1) * d2 - ((1 / d2) * d2) * d1) * d3 := by ring
      _ = 2 * (-8 * (n : ℝ)) * (m : ℝ) * (d2 - d1) * d3 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2]; ring
  have hR3 : ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * (1 / d3) *
      (2 * d1 * d2 * d3 * d4) =
      2 * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) * d1 * d2 := by
    calc ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * (1 / d3) *
          (2 * d1 * d2 * d3 * d4)
        = 2 * (((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * d4) *
            ((1 / d3) * d3) * d1 * d2 := by ring
      _ = 2 * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) * d1 * d2 := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd3]; ring
  rw [add_mul, add_mul, hL, hR1, hR2, hR3]
  dsimp only [d1, d2, d3, d4]
  ring

/-! #### Main Exact Mode-Sum Theorems (`COM50` → `COM100`, `L60` → `L90`) -/

private lemma hasSum_mode_basis {n : ℕ} (hn : 1 ≤ n) (c₁ c₂ c₃ c₄ : ℝ) :
    HasSum
      (fun k : ℕ ↦
        c₁ * (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) +
            1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1)) +
          c₂ * (((k + 1 : ℕ) : ℝ) *
            (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) -
              1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1))) +
          c₃ * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) +
          c₄ * (1 / (2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)))
      (c₁ * (-1 / (4 * (n : ℝ) ^ 2 - 1)) + c₃ * (1 / 2) +
        c₄ * ((Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
            Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
          (4 * (2 * (n : ℝ) ^ 2 - 1)))) := by
  have hs1 := (hasSum_inv_four_add_sq_add_sub_sq hn).mul_left c₁
  have hs2 := (hasSum_mul_inv_four_add_sq_sub_sub_sq hn).mul_left c₂
  have hs3 := hasSum_inv_four_sq_sub_one.mul_left c₃
  have hs4 := (hasSum_inv_two_sq_add_two_sq_sub_one hn).mul_left c₄
  have hcomb := ((hs1.add hs2).add hs3).add hs4
  simpa only [mul_zero, add_zero] using hcomb

private lemma radiusCoeff_inner_identity {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (hc : c = 16 * (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) :
    c + ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
        ((Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
            Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
          (4 * (2 * (n : ℝ) ^ 2 - 1))) =
      8 * (n : ℝ) ^ 2 *
        (Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
          Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
        (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by
  have hd4 := (quartic_poly_pos hn).ne'
  have hd2 := (two_sq_sub_one_pos hn).ne'
  set d4 := 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1
  set d2 := 2 * (n : ℝ) ^ 2 - 1
  set K := Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
    Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))
  rw [hc]
  have hD : 4 * d2 * d4 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd2) hd4
  apply mul_right_cancel₀ hD
  have hL1 : (16 * (n : ℝ) ^ 2 / d4) * (4 * d2 * d4) = 64 * (n : ℝ) ^ 2 * d2 := by
    calc (16 * (n : ℝ) ^ 2 / d4) * (4 * d2 * d4)
        = 4 * ((16 * (n : ℝ) ^ 2 / d4) * d4) * d2 := by ring
      _ = 64 * (n : ℝ) ^ 2 * d2 := by rw [div_mul_cancel₀ _ hd4]; ring
  have hL2 : ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * ((K - 2) / (4 * d2)) *
      (4 * d2 * d4) =
      (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) * (K - 2) := by
    calc ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * ((K - 2) / (4 * d2)) *
          (4 * d2 * d4)
        = (((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / d4) * d4) *
            (((K - 2) / (4 * d2)) * (4 * d2)) := by ring
      _ = (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) * (K - 2) := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hd2)]
  have hR : (8 * (n : ℝ) ^ 2 * K / d4) * (4 * d2 * d4) = 32 * (n : ℝ) ^ 2 * K * d2 := by
    calc (8 * (n : ℝ) ^ 2 * K / d4) * (4 * d2 * d4)
        = 4 * ((8 * (n : ℝ) ^ 2 * K / d4) * d4) * d2 := by ring
      _ = 32 * (n : ℝ) ^ 2 * K * d2 := by rw [div_mul_cancel₀ _ hd4]; ring
  rw [add_mul, hL1, hL2, hR]
  dsimp only [d2, d4]
  ring

private lemma radiusCoeff_sum_identity {n : ℕ} (N τ c : ℝ)
    (hc :
      c + ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
                Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
              (4 * (2 * (n : ℝ) ^ 2 - 1))) =
        8 * (n : ℝ) ^ 2 *
          (Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
            Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
          (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) :
    (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
        (c + ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
                Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
              (4 * (2 * (n : ℝ) ^ 2 - 1)))) =
      (64 / (Real.pi * N)) * radiusCoeff n * Real.exp (-eigenvalue n * |τ|) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpi := Real.pi_ne_zero
    rw [hc, radiusCoeff_def]
    calc (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
          (8 * (n : ℝ) ^ 2 *
            (Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
              Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
            (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))
        = (Real.pi / Real.pi) * (64 / (Real.pi * N)) *
            ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
              Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) /
              (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            Real.exp (-eigenvalue n * |τ|) := by ring
      _ = (64 / (Real.pi * N)) *
            ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
              Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) /
              (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            Real.exp (-eigenvalue n * |τ|) := by rw [div_self hpi, one_mul]

/-- Exact evaluation of the inner $m$-sum for the center-of-mass covariance
(Eqs. `COM40`–`COM50` to `COM100`–`COM110`):
$\sum_{m=1}^\infty s^{(X)}_{nm} = r_n^{(X)} \exp(-(4 n^2 - 1)|\tau|)$ for every $n \ge 1$. -/
theorem hasSum_comTerm {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    HasSum (fun k : ℕ ↦ comTerm n (k + 1) τ) (comCoeff n * Real.exp (-eigenvalue n * |τ|)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomb := (hasSum_mode_basis hn
    (-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) /
      ((4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)))
    (-2 * (64 * (n : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)))
    0
    (-8 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))).mul_left
    (Real.exp (-eigenvalue n * |τ|))
  have hfun :
      (fun k : ℕ ↦
        Real.exp (-eigenvalue n * |τ|) *
          ((-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) /
                ((4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))) *
              (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) +
                1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1)) +
            (-2 * (64 * (n : ℝ) ^ 4 - 1) /
                ((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))) *
              (((k + 1 : ℕ) : ℝ) *
                (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) -
                  1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1))) +
            0 * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) +
            (-8 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (1 / (2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)))) =
      (fun k : ℕ ↦ comTerm n (k + 1) τ) := funext fun k ↦ by
    simp only [zero_mul, add_zero]
    exact (comTerm_partial_fraction hn (Nat.add_pos_right k zero_lt_one) τ).symm
  have hsum_eq :
      Real.exp (-eigenvalue n * |τ|) *
        ((-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) /
              ((4 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))) *
            (-1 / (4 * (n : ℝ) ^ 2 - 1)) +
          0 * (1 / 2) +
          (-8 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
                Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 2) /
              (4 * (2 * (n : ℝ) ^ 2 - 1)))) =
      comCoeff n * Real.exp (-eigenvalue n * |τ|) := by
    have hd4 := (quartic_poly_pos hn).ne'
    have hd5 := (four_sq_sub_one_pos hn).ne'
    have hd2 := (two_sq_sub_one_pos hn).ne'
    rw [comCoeff_def, sextic_poly_factor, mul_comm _ (Real.exp (-eigenvalue n * |τ|))]
    congr 1
    set d4 := 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1
    set d5 := 4 * (n : ℝ) ^ 2 - 1
    set d2 := 2 * (n : ℝ) ^ 2 - 1
    set K := Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
      Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))
    have hD : 4 * d2 * d4 * d5 ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd2) hd4) (pow_ne_zero 2 hd5)
    apply mul_right_cancel₀ hD
    have hL1 : (-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) / (d5 * d4)) * (-1 / d5) *
        (4 * d2 * d4 * d5 ^ 2) =
        -4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) * (-1) * (4 * d2) := by
      calc (-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) / (d5 * d4)) * (-1 / d5) *
            (4 * d2 * d4 * d5 ^ 2)
          = ((-4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) / (d5 * d4)) * (d5 * d4)) *
              ((-1 / d5) * d5) * (4 * d2) := by ring
        _ = -4 * (64 * (n : ℝ) ^ 4 - 8 * (n : ℝ) ^ 2 + 1) * (-1) * (4 * d2) := by
            rw [div_mul_cancel₀ _ (mul_ne_zero hd5 hd4), div_mul_cancel₀ _ hd5]
    have hL2 : (-8 / d4) * ((K - 2) / (4 * d2)) * (4 * d2 * d4 * d5 ^ 2) =
        -8 * (K - 2) * d5 ^ 2 := by
      calc (-8 / d4) * ((K - 2) / (4 * d2)) * (4 * d2 * d4 * d5 ^ 2)
          = ((-8 / d4) * d4) * (((K - 2) / (4 * d2)) * (4 * d2)) * d5 ^ 2 := by ring
        _ = -8 * (K - 2) * d5 ^ 2 := by
            rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hd2)]
    have hR : ((8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
          2 * Real.pi * d5 ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
            Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
          (d5 ^ 2 * (d2 * d4))) * (4 * d2 * d4 * d5 ^ 2) =
        4 * (8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) - 2 * K * d5 ^ 2) := by
      calc ((8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
              2 * Real.pi * d5 ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
                Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2))) /
            (d5 ^ 2 * (d2 * d4))) * (4 * d2 * d4 * d5 ^ 2)
          = 4 * (((8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
              2 * K * d5 ^ 2) / (d5 ^ 2 * (d2 * d4))) * (d5 ^ 2 * (d2 * d4))) := by
              dsimp only [K]; ring
        _ = 4 * (8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) - 2 * K * d5 ^ 2) := by
            rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hd5) (mul_ne_zero hd2 hd4))]
    rw [zero_mul, add_zero, add_mul, hL1, hL2, hR]
    dsimp only [d2, d4, d5]
    ring
  rwa [hfun, hsum_eq] at hcomb

/-- Exact evaluation of the inner $m$-sum for the branching-noise contribution to the
swarm-radius covariance (Eqs. `L60`, `L80` to `L90`, `L100`):
$\frac{8}{\pi^2 N} \sum_{m=1}^\infty \frac{e^{-\lambda_n |\tau|}}{4(n^2+m^2)-2} s^{(b)}_{nm} =
\frac{64}{\pi N} r_n^{(\ell)} e^{-\lambda_n |\tau|}$ for every $n \ge 1$. -/
theorem hasSum_radiusBranching {n : ℕ} (hn : 1 ≤ n) (N τ : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (8 / (Real.pi ^ 2 * N)) *
          (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          radiusBranchingTerm n (k + 1))
      ((64 / (Real.pi * N)) * radiusCoeff n * Real.exp (-eigenvalue n * |τ|)) := by
  have hcomb := (hasSum_mode_basis hn
    (-(16 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))
    (-8 * (n : ℝ) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))
    (2 / (4 * (n : ℝ) ^ 2 - 1))
    ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))).mul_left
    ((8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|))
  have hfun :
      (fun k : ℕ ↦
        (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
          ((-(16 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) +
                1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1)) +
            (-8 * (n : ℝ) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (((k + 1 : ℕ) : ℝ) *
                (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) -
                  1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1))) +
            (2 / (4 * (n : ℝ) ^ 2 - 1)) * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) +
            ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (1 / (2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)))) =
      (fun k : ℕ ↦
        (8 / (Real.pi ^ 2 * N)) *
          (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          radiusBranchingTerm n (k + 1)) :=
    funext fun k ↦ (radiusBranching_partial_fraction hn (Nat.add_pos_right k zero_lt_one) N τ).symm
  have hc :
      (-(16 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
          (-1 / (4 * (n : ℝ) ^ 2 - 1)) +
        (2 / (4 * (n : ℝ) ^ 2 - 1)) * (1 / 2) =
      16 * (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by
    have hd4 := (quartic_poly_pos hn).ne'
    have hd5 := (four_sq_sub_one_pos hn).ne'
    apply mul_right_cancel₀ (mul_ne_zero hd4 hd5)
    calc (((-(16 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            (-1 / (4 * (n : ℝ) ^ 2 - 1)) +
          (2 / (4 * (n : ℝ) ^ 2 - 1)) * (1 / 2)) *
          ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) * (4 * (n : ℝ) ^ 2 - 1)))
        = (((16 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((1 / (4 * (n : ℝ) ^ 2 - 1)) * (4 * (n : ℝ) ^ 2 - 1)) +
          ((1 / (4 * (n : ℝ) ^ 2 - 1)) * (4 * (n : ℝ) ^ 2 - 1)) *
            (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by ring
      _ = 16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) := by
          rw [div_mul_cancel₀ _ hd4, div_mul_cancel₀ _ hd5]; ring
      _ = (16 * (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) * (4 * (n : ℝ) ^ 2 - 1)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hd4]
  have hsum_eq := radiusCoeff_sum_identity N τ _ (radiusCoeff_inner_identity hn _ hc)
  rw [hfun] at hcomb
  rwa [hsum_eq] at hcomb

/-- Exact evaluation of the inner $m$-sum for the diffusion-noise contribution to the
swarm-radius covariance (Eqs. `L60`, `L70` to `L90`, `L100`):
$\frac{8}{\pi^2 N} \sum_{m=1}^\infty \frac{e^{-\lambda_n |\tau|}}{4(n^2+m^2)-2} s^{(d)}_{nm} =
\frac{64}{\pi N} r_n^{(\ell)} e^{-\lambda_n |\tau|}$ for every $n \ge 1$. -/
theorem hasSum_radiusDiffusion {n : ℕ} (hn : 1 ≤ n) (N τ : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (8 / (Real.pi ^ 2 * N)) *
          (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          radiusDiffusionTerm n (k + 1))
      ((64 / (Real.pi * N)) * radiusCoeff n * Real.exp (-eigenvalue n * |τ|)) := by
  have hcomb := (hasSum_mode_basis hn
    (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))
    (-8 * (n : ℝ) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))
    0
    ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1))).mul_left
    ((8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|))
  have hfun :
      (fun k : ℕ ↦
        (8 / (Real.pi ^ 2 * N)) * Real.exp (-eigenvalue n * |τ|) *
          ((-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) /
                (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) +
                1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1)) +
            (-8 * (n : ℝ) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (((k + 1 : ℕ) : ℝ) *
                (1 / (4 * ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1) -
                  1 / (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 - 1))) +
            0 * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) +
            ((64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
              (1 / (2 * (n : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)))) =
      (fun k : ℕ ↦
        (8 / (Real.pi ^ 2 * N)) *
          (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          radiusDiffusionTerm n (k + 1)) := funext fun k ↦ by
    simp only [zero_mul, add_zero]
    exact (radiusDiffusion_partial_fraction hn (Nat.add_pos_right k zero_lt_one) N τ).symm
  have hc :
      (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
          (-1 / (4 * (n : ℝ) ^ 2 - 1)) =
      16 * (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by
    have hd5 := (four_sq_sub_one_pos hn).ne'
    calc (-16 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
          (-1 / (4 * (n : ℝ) ^ 2 - 1))
        = (16 * (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
            ((4 * (n : ℝ) ^ 2 - 1) / (4 * (n : ℝ) ^ 2 - 1)) := by ring
      _ = 16 * (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by
          rw [div_self hd5, mul_one]
  have hsum_eq := radiusCoeff_sum_identity N τ _ (radiusCoeff_inner_identity hn _ hc)
  rw [hfun] at hcomb
  simp only [zero_mul, add_zero] at hcomb
  rwa [hsum_eq] at hcomb

/-- Equality of the branching-noise and diffusion-noise mode sums for the swarm-radius
covariance (Eq. `L90`): $g_\ell^{(b)}(\tau) = g_\ell^{(d)}(\tau)$ term-by-term in $n$. -/
theorem hasSum_radiusBranching_eq_radiusDiffusion {n : ℕ} (hn : 1 ≤ n) (N τ : ℝ) :
    (∑' k : ℕ,
      (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        radiusBranchingTerm n (k + 1)) =
    ∑' k : ℕ,
      (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-eigenvalue n * |τ|) / (4 * ((n : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        radiusDiffusionTerm n (k + 1) := by
  rw [(hasSum_radiusBranching hn N τ).tsum_eq, (hasSum_radiusDiffusion hn N τ).tsum_eq]

end Papers.arxiv_2106_11619
