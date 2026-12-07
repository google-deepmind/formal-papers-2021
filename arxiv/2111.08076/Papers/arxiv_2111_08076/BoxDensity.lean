module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel A. Espinosa-García, Amanda
   Montejano, Edgardo Roldán-Pensado, J. David Suárez, "Sidon-Ramsey and $B_{h}$-Ramsey
   numbers", arXiv:2111.08076, https://arxiv.org/abs/2111.08076. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_08076.Defs

import Papers.arxiv_2111_08076.AdditiveEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Box $B_h$-Density Upper Bounds

This module formalizes under standard Lean axioms the cutoff index, leading constant, box
asymmetry error factor, general higher-dimensional $d$-box $B_h$-density upper bound, and its
specializations to asymmetric Sidon boxes and symmetric $B_h$ and Sidon boxes, all in
`namespace Papers.arxiv_2111_08076`.

## Main declarations

* `boxBhLeadFactor`, `boxCutoffIdx`, `boxAsymmetryTerm`: the leading factor
  $(t!)^{2 / h} t^{d / h}$ (even $h = 2t$) or $(t!)^{2 / h} t^{(d - 1) / h}$ (odd $h = 2t - 1$),
  the 0-indexed box cutoff coordinate $s < d$, and the box asymmetry error factor
  $(N_s / N^{1 / h})^{1 / (d - s + 1)}$.
* `maxBhCardBox_le_boxBhLeadFactor`: the general $d$-dimensional box $B_h$-density upper bound for
  not necessarily symmetric boxes $n_1 \le \dots \le n_d$ and $h \ge 2$.
* `maxSidonCardBox_le_cilleruelo`, `maxBhCardBox_symm_le_rackhamSarka`,
  `maxSidonCardBox_symm_le_lindstrom`: specializations to Cilleruelo's asymmetric Sidon box bound,
  Rackham–Šarka's symmetric $B_h$ box bound, and Lindström's symmetric Sidon box bound.

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`, Section 3):
* Lines 301–355 (Theorem 5): `boxBhLeadFactor`, `boxCutoffIdx`, `boxAsymmetryTerm`,
  `maxBhCardBox_le_boxBhLeadFactor`.
* Lines 220–246 (Equations (5), (7), (9)):
  `maxSidonCardBox_symm_le_lindstrom`, `maxSidonCardBox_le_cilleruelo`,
  `maxBhCardBox_symm_le_rackhamSarka`.

## Formalization notes

None.
-/

public section

open Finset Function
open scoped Pointwise

namespace Papers.arxiv_2111_08076

/-! ### 1. Cutoff Index, Box $B_h$ Leading Factor, and Asymmetry Error Factor -/

section BoxDensityParameters

/-- The leading constant `(t!)^(2/h) * t^(d/h)` for even `h = 2t` and
`(t!)^(2/h) * t^((d-1)/h)` for odd `h = 2t - 1`, where `t = (h + 1) / 2`. -/
noncomputable def boxBhLeadFactor (d h : ℕ) : ℝ :=
  let t : ℕ := (h + 1) / 2
  if Even h then
    (t.factorial : ℝ) ^ (2 / (h : ℝ)) * (t : ℝ) ^ ((d : ℝ) / (h : ℝ))
  else
    (t.factorial : ℝ) ^ (2 / (h : ℝ)) * (t : ℝ) ^ (((d : ℝ) - 1) / (h : ℝ))

theorem boxBhLeadFactor_def (d h : ℕ) :
    boxBhLeadFactor d h =
      if Even h then
        (((h + 1) / 2).factorial : ℝ) ^ (2 / (h : ℝ)) *
          (((h + 1) / 2 : ℕ) : ℝ) ^ ((d : ℝ) / (h : ℝ))
      else
        (((h + 1) / 2).factorial : ℝ) ^ (2 / (h : ℝ)) *
          (((h + 1) / 2 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (h : ℝ)) := by rfl

theorem boxBhLeadFactor_even {d t : ℕ} :
    boxBhLeadFactor d (2 * t) =
      (t.factorial : ℝ) ^ (2 / ((2 * t : ℕ) : ℝ)) * (t : ℝ) ^ ((d : ℝ) / ((2 * t : ℕ) : ℝ)) := by
  simp [boxBhLeadFactor_def, even_two_mul t, show (2 * t + 1) / 2 = t by omega]

theorem boxBhLeadFactor_odd {d t : ℕ} (ht : 1 ≤ t) :
    boxBhLeadFactor d (2 * t - 1) =
      (t.factorial : ℝ) ^ (2 / ((2 * t - 1 : ℕ) : ℝ)) *
        (t : ℝ) ^ (((d : ℝ) - 1) / ((2 * t - 1 : ℕ) : ℝ)) := by
  have hodd : ¬ Even (2 * t - 1) := by intro ⟨k, hk⟩; omega
  simp [boxBhLeadFactor_def, hodd, show (2 * t - 1 + 1) / 2 = t by omega]

@[simp]
theorem boxBhLeadFactor_two (d : ℕ) : boxBhLeadFactor d 2 = 1 := by
  simpa using boxBhLeadFactor_even (d := d) (t := 1)

theorem boxBhLeadFactor_pos {d h : ℕ} (hh : 2 ≤ h) : 0 < boxBhLeadFactor d h := by
  have ht : 1 ≤ (h + 1) / 2 := by omega
  rw [boxBhLeadFactor_def]; split_ifs <;> positivity

theorem one_le_boxBhLeadFactor {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) : 1 ≤ boxBhLeadFactor d h := by
  have ht : 1 ≤ (h + 1) / 2 := by omega
  have htf : (1 : ℝ) ≤ (((h + 1) / 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have htr : (1 : ℝ) ≤ (((h + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast ht
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [boxBhLeadFactor_def]; split_ifs
  · exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow htf (by positivity)) (Real.one_le_rpow htr (by positivity))
  · exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow htf (by positivity)) (Real.one_le_rpow htr (div_nonneg hd1 (by positivity)))

/-- The 0-indexed cutoff coordinate `s < d` corresponding to the least index `1 ≤ s + 1 ≤ d`
with `N^(1/h) ≤ n_s^(d - s + 1) * N_s`, where `N_s = boxPrefixProd n s` and `N = ∏ k, n k`. -/
@[expose]
noncomputable def boxCutoffIdx {d : ℕ} (h : ℕ) (n : Fin d → ℕ) : ℕ :=
  sInf {s : ℕ | ∃ hs : s < d,
    (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) ≤
      (n ⟨s, hs⟩ : ℝ) ^ (d - s + 1) * (boxPrefixProd n s : ℝ)}

theorem boxCutoffIdx_def {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    boxCutoffIdx h n =
      sInf {s : ℕ | ∃ hs : s < d,
        (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) ≤
          (n ⟨s, hs⟩ : ℝ) ^ (d - s + 1) * (boxPrefixProd n s : ℝ)} := by rfl

private lemma last_mem_cutoff_set {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (n : Fin d → ℕ)
    (hpos : ∀ j, 1 ≤ n j) :
    d - 1 ∈ {s : ℕ | ∃ hs : s < d,
      (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) ≤
        (n ⟨s, hs⟩ : ℝ) ^ (d - s + 1) * (boxPrefixProd n s : ℝ)} := by
  have hlt : d - 1 < d := Nat.sub_lt hd Nat.zero_lt_one; refine ⟨hlt, ?_⟩
  have hN1 : (1 : ℝ) ≤ (∏ k, n k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ by have := hpos j; omega)
  have hpow : (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) ≤ (∏ k, n k : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1
      (div_le_one_of_le₀ (by exact_mod_cast hh : (1 : ℝ) ≤ (h : ℝ)) (by positivity))
  have hprod : (n ⟨d - 1, hlt⟩ : ℝ) ^ 2 * (boxPrefixProd n (d - 1) : ℝ) =
      (n ⟨d - 1, hlt⟩ : ℝ) * (∏ k, n k : ℝ) := by
    have hsucc := congrArg (Nat.cast (R := ℝ)) (boxPrefixProd_succ_of_lt n hlt)
    rw [show d - 1 + 1 = d by omega, boxPrefixProd_dim] at hsucc; push_cast at hsucc
    rw [sq, mul_assoc, mul_comm (n ⟨d - 1, hlt⟩ : ℝ) (boxPrefixProd n (d - 1) : ℝ), hsucc]
  have hn_last : (1 : ℝ) ≤ (n ⟨d - 1, hlt⟩ : ℝ) := by exact_mod_cast hpos ⟨d - 1, hlt⟩
  rw [show d - (d - 1) + 1 = 2 by omega, hprod]
  exact hpow.trans (by simpa using mul_le_mul_of_nonneg_right hn_last (by positivity))

theorem boxCutoffIdx_lt_dim {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (n : Fin d → ℕ)
    (hpos : ∀ j, 1 ≤ n j) : boxCutoffIdx h n < d := by
  have hle : boxCutoffIdx h n ≤ d - 1 := Nat.sInf_le (last_mem_cutoff_set hd hh n hpos); omega

theorem boxCutoffIdx_spec {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (n : Fin d → ℕ)
    (hpos : ∀ j, 1 ≤ n j) :
    (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) ≤
      (n ⟨boxCutoffIdx h n, boxCutoffIdx_lt_dim hd hh n hpos⟩ : ℝ) ^
          (d - boxCutoffIdx h n + 1) *
        (boxPrefixProd n (boxCutoffIdx h n) : ℝ) :=
  (Nat.sInf_mem ⟨d - 1, last_mem_cutoff_set hd hh n hpos⟩).2

theorem boxCutoffIdx_min {d h : ℕ} {n : Fin d → ℕ} {j : Fin d}
    (hj : j.val < boxCutoffIdx h n) :
    (n j : ℝ) ^ (d - j.val + 1) * (boxPrefixProd n j.val : ℝ) <
      (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) := by
  by_contra hge; push Not at hge
  exact not_le_of_gt hj (Nat.sInf_le ⟨j.isLt, by simpa using hge⟩)

/-- The box asymmetry error factor
`((boxPrefixProd n s) / (∏ j, n j)^(1/h)) ^ (1 / (d - s + 1))` at `s = boxCutoffIdx h n`. -/
noncomputable def boxAsymmetryTerm {d : ℕ} (h : ℕ) (n : Fin d → ℕ) : ℝ :=
  let s := boxCutoffIdx h n
  ((boxPrefixProd n s : ℝ) / (∏ j, n j : ℝ) ^ (1 / (h : ℝ))) ^ (1 / ((d - s + 1 : ℕ) : ℝ))

theorem boxAsymmetryTerm_def {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    boxAsymmetryTerm h n =
      ((boxPrefixProd n (boxCutoffIdx h n) : ℝ) / (∏ j, n j : ℝ) ^ (1 / (h : ℝ))) ^
        (1 / ((d - boxCutoffIdx h n + 1 : ℕ) : ℝ)) := by rfl

theorem boxAsymmetryTerm_nonneg {d : ℕ} (h : ℕ) (n : Fin d → ℕ) : 0 ≤ boxAsymmetryTerm h n := by
  rw [boxAsymmetryTerm_def]
  exact Real.rpow_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) _

theorem boxAsymmetryTerm_pos {d : ℕ} (h : ℕ) {n : Fin d → ℕ} (hpos : ∀ j, 1 ≤ n j) :
    0 < boxAsymmetryTerm h n := by
  rw [boxAsymmetryTerm_def]
  have hNp : (0 : ℝ) < (boxPrefixProd n (boxCutoffIdx h n) : ℝ) := by
    exact_mod_cast boxPrefixProd_pos (fun j ↦ hpos j) (boxCutoffIdx h n)
  have hN : (0 : ℝ) < (∏ j, n j : ℝ) := by exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j
  exact Real.rpow_pos_of_pos (div_pos hNp (Real.rpow_pos_of_pos hN _)) _

theorem boxAsymmetryTerm_le_one {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) {n : Fin d → ℕ}
    (hpos : ∀ j, 1 ≤ n j) : boxAsymmetryTerm h n ≤ 1 := by
  rw [boxAsymmetryTerm_def]; set s := boxCutoffIdx h n
  have hs_lt : s < d := boxCutoffIdx_lt_dim hd hh n hpos
  have hN1 : (1 : ℝ) ≤ (∏ j, n j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ by have := hpos j; omega)
  have hbase_le : (boxPrefixProd n s : ℝ) / (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    rcases eq_or_ne s 0 with hs0 | hs0
    · simpa [hs0] using Real.one_le_rpow hN1 (by positivity : 0 ≤ 1 / (h : ℝ))
    · let j₀ : Fin d := ⟨s - 1, by omega⟩
      have hsucc := congrArg (Nat.cast (R := ℝ)) (boxPrefixProd_succ n j₀)
      have hj₀s : j₀.val + 1 = s := by simp [j₀]; omega
      rw [hj₀s] at hsucc; push_cast at hsucc
      have hpow_le : (n j₀ : ℝ) ≤ (n j₀ : ℝ) ^ (d - j₀.val + 1) := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hpos j₀ : (1 : ℝ) ≤ n j₀)
          (by omega : 1 ≤ d - j₀.val + 1)
      calc (boxPrefixProd n s : ℝ) = (n j₀ : ℝ) * (boxPrefixProd n j₀.val : ℝ) := by
            rw [hsucc, mul_comm]
        _ ≤ (n j₀ : ℝ) ^ (d - j₀.val + 1) * (boxPrefixProd n j₀.val : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ ≤ (∏ k, n k : ℝ) ^ (1 / (h : ℝ)) :=
            (boxCutoffIdx_min (h := h) (j := j₀) (by simp [j₀]; omega)).le
  exact Real.rpow_le_one (div_nonneg (by positivity) (by positivity)) hbase_le (by positivity)

theorem inv_prod_rpow_le_boxAsymmetryTerm {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) {n : Fin d → ℕ}
    (hpos : ∀ j, 1 ≤ n j) : 1 / (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) ≤ boxAsymmetryTerm h n := by
  rw [boxAsymmetryTerm_def]; set s := boxCutoffIdx h n
  have hs_lt : s < d := boxCutoffIdx_lt_dim hd hh n hpos
  have hN1 : (1 : ℝ) ≤ (∏ j, n j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ by have := hpos j; omega)
  have hu1 : 1 / (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact Real.one_le_rpow hN1 (by positivity)
  have hα : 1 / ((d - s + 1 : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d - s + 1)) (by positivity)
  have hNp1 : (1 : ℝ) ≤ (boxPrefixProd n s : ℝ) := by
    exact_mod_cast boxPrefixProd_pos (fun j ↦ hpos j) s
  exact (Real.self_le_rpow_of_le_one (by positivity) hu1 hα).trans (Real.rpow_le_rpow
    (by positivity) (div_le_div_of_nonneg_right hNp1 (by positivity)) (by positivity))

@[simp]
theorem boxCutoffIdx_const {d h m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    boxCutoffIdx h (fun _ : Fin d ↦ m) = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨hd, ?_⟩)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrpow : ((m : ℝ) ^ d) ^ (1 / (h : ℝ)) ≤ (m : ℝ) ^ d := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hm1)
      (div_le_one_of_le₀ (by exact_mod_cast hh : (1 : ℝ) ≤ (h : ℝ)) (by positivity))
  simpa using hrpow.trans (pow_le_pow_right₀ hm1 (by omega : d ≤ d - 0 + 1))

theorem boxAsymmetryTerm_const {d h m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    boxAsymmetryTerm h (fun _ : Fin d ↦ m) =
      (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) := by
  rw [boxAsymmetryTerm_def, boxCutoffIdx_const hd hh hm, boxPrefixProd_zero]
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hprod : (∏ _j : Fin d, m : ℝ) = (m : ℝ) ^ (d : ℝ) := by simp [Real.rpow_natCast]
  rw [Nat.cast_one, Nat.sub_zero, Nat.cast_add, Nat.cast_one, hprod,
    ← Real.rpow_mul hm0.le, one_div, ← Real.rpow_neg hm0.le, ← Real.rpow_mul hm0.le]
  congr 1; field_simp [(by positivity : (h : ℝ) ≠ 0), (by positivity : (d : ℝ) + 1 ≠ 0)]

end BoxDensityParameters

/-! ### 2. Proof of the General Box $B_h$-Density Upper Bound and Specializations -/

section BoxDensityMain

private lemma one_add_mul_one_add_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) : (1 + a * M) * (1 + b * M) ≤ 1 + (a + b + a * b) * M := by
  have hMM : a * b * (M * M) ≤ a * b * (M * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1 hM0) (mul_nonneg ha hb)
  calc
    (1 + a * M) * (1 + b * M) = 1 + (a + b) * M + a * b * (M * M) := by ring
    _ ≤ 1 + (a + b) * M + a * b * (M * 1) := by linarith
    _ = 1 + (a + b + a * b) * M := by ring

private lemma card_filter_ge_fin {d s : ℕ} (hs : s < d) :
    #(Finset.univ.filter fun j : Fin d ↦ s ≤ j.val) = d - s := by
  have hlt : #(Finset.univ.filter fun j : Fin d ↦ j.val < s) = s := by
    have hcard : #(Finset.univ.filter fun j : Fin d ↦ j.val < s) = #(Finset.range s) :=
      Finset.card_bij (fun j _ ↦ j.val) (fun _ hj ↦ Finset.mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
        ⟨⟨k, (Finset.mem_range.mp hk).trans hs⟩,
          mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
    exact hcard.trans (Finset.card_range s)
  have hcompl : (Finset.univ.filter fun j : Fin d ↦ s ≤ j.val) =
      Finset.univ.filter fun j : Fin d ↦ ¬ j.val < s := by ext j; simp [not_lt]
  have hsum := Finset.card_filter_add_card_filter_not (fun j : Fin d ↦ j.val < s)
    (s := Finset.univ)
  rw [hlt, Finset.card_univ, Fintype.card_fin, ← hcompl] at hsum; omega

private noncomputable def stepBoxBound {d : ℕ} (h t : ℕ) (n : Fin d → ℕ) : Fin d → ℕ :=
  fun j ↦ (if boxCutoffIdx h n ≤ j.val then
    Nat.floor ((t : ℝ) * (n j : ℝ) * boxAsymmetryTerm h n) else 0) + 1

private lemma stepBox_nonempty {d : ℕ} (h t : ℕ) (n : Fin d → ℕ) :
    (zeroBox (stepBoxBound h t n)).Nonempty :=
  zeroBox_nonempty_iff.mpr fun _ ↦ Nat.le_add_left 1 _

private lemma card_stepBox_ge {d h t : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (ht : 1 ≤ t)
    {n : Fin d → ℕ} (hpos : ∀ j, 1 ≤ n j) :
    ((∏ j, n j : ℝ) / (boxPrefixProd n (boxCutoffIdx h n) : ℝ)) *
        boxAsymmetryTerm h n ^ (d - boxCutoffIdx h n) ≤
      (#(zeroBox (stepBoxBound h t n)) : ℝ) := by
  set s := boxCutoffIdx h n; set M := boxAsymmetryTerm h n
  have hM0 : 0 ≤ M := boxAsymmetryTerm_nonneg h n
  have hs_lt : s < d := boxCutoffIdx_lt_dim hd hh n hpos
  have hfloor_ge : ∀ j : Fin d, s ≤ j.val →
      (t : ℝ) * (n j : ℝ) * M ≤ (stepBoxBound h t n j : ℝ) := fun j hj ↦ by
    simp only [stepBoxBound]; split_ifs
    · push_cast; exact (Nat.lt_floor_add_one _).le
    · contradiction
  have hB_eq : (#(zeroBox (stepBoxBound h t n)) : ℝ) =
      ∏ j : Fin d with s ≤ j.val, (stepBoxBound h t n j : ℝ) := by
    rw [card_zeroBox, Nat.cast_prod]
    have hcompl : (Finset.univ.filter fun j : Fin d ↦ ¬ s ≤ j.val) =
        Finset.univ.filter fun j : Fin d ↦ j.val < s := by ext j; simp
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ s ≤ j.val), hcompl]
    have hone : ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < s),
        (stepBoxBound h t n j : ℝ) = 1 := Finset.prod_eq_one fun j hj ↦ by
      have hjlt : ¬ s ≤ j.val := not_le_of_gt (mem_filter.mp hj).2
      simp only [stepBoxBound]
      split_ifs with hc
      · exact False.elim (hjlt hc)
      · norm_num
    rw [hone, mul_one]
  have hprod_ge : (∏ j : Fin d with s ≤ j.val, ((t : ℝ) * (n j : ℝ) * M)) ≤
      (#(zeroBox (stepBoxBound h t n)) : ℝ) := by
    rw [hB_eq]
    refine Finset.prod_le_prod₀
      (fun j _ ↦ mul_nonneg (mul_nonneg (by positivity) (by positivity)) hM0)
      fun j hj ↦ hfloor_ge j (mem_filter.mp hj).2
  have hprod_nj : ∏ j : Fin d with s ≤ j.val, (n j : ℝ) =
      (∏ j, n j : ℝ) / (boxPrefixProd n s : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (boxPrefixProd_mul_prod_ge n s)
    push_cast at hnat
    exact eq_div_of_mul_eq (by exact_mod_cast (boxPrefixProd_pos (fun j ↦ hpos j) s).ne')
      (by rw [mul_comm, hnat])
  have hprod_rhs : (∏ j : Fin d with s ≤ j.val, ((t : ℝ) * (n j : ℝ) * M)) =
      (t : ℝ) ^ (d - s) * (((∏ j, n j : ℝ) / (boxPrefixProd n s : ℝ)) * M ^ (d - s)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      card_filter_ge_fin hs_lt, hprod_nj]; ring
  rw [hprod_rhs] at hprod_ge
  exact (le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by exact_mod_cast ht)) (by positivity))).trans hprod_ge

private lemma card_sumset_add_stepBox_le {d h t : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (ht : 1 ≤ t)
    {n : Fin d → ℕ} (hpos : ∀ j, 1 ≤ n j) {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ Fintype.piFinset fun j ↦ Finset.Icc (t : ℤ) ((t * n j : ℕ) : ℤ)) :
    (#(S + zeroBox (stepBoxBound h t n)) : ℝ) ≤
      (t : ℝ) ^ d * (∏ j, n j : ℝ) * (1 + (2 : ℝ) ^ d * boxAsymmetryTerm h n) := by
  set s := boxCutoffIdx h n; set M := boxAsymmetryTerm h n
  let r : Fin d → ℕ := fun j ↦ stepBoxBound h t n j - 1
  have hs_lt : s < d := boxCutoffIdx_lt_dim hd hh n hpos
  have hM0 : 0 ≤ M := boxAsymmetryTerm_nonneg h n
  have hM1 : M ≤ 1 := boxAsymmetryTerm_le_one hd hh hpos
  have hsub : S + zeroBox (stepBoxBound h t n) ⊆
      Fintype.piFinset fun j ↦ Finset.Icc (t : ℤ) ((t * n j + r j : ℕ) : ℤ) := by
    intro w hw; obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw; rw [Fintype.mem_piFinset]; intro j
    have huj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hS hu) j)
    have hvj := mem_zeroBox.mp hv j
    have hv_le : v j ≤ (r j : ℤ) := by
      have : stepBoxBound h t n j = r j + 1 := by simp [r, stepBoxBound]
      omega
    simp only [Finset.mem_Icc, Pi.add_apply]; push_cast; omega
  have hcard_box : #(Fintype.piFinset fun j ↦ Finset.Icc (t : ℤ) ((t * n j + r j : ℕ) : ℤ)) ≤
      ∏ j : Fin d, (t * n j + r j) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod fun j _ ↦ by simp only [Int.card_Icc]; omega
  have hprod_le : (∏ j : Fin d, ((t * n j + r j : ℕ) : ℝ)) ≤
      (t : ℝ) ^ d * (∏ j, n j : ℝ) * (1 + M) ^ (d - s) := by
    have hcoord : ∀ j : Fin d, ((t * n j + r j : ℕ) : ℝ) ≤
        (t : ℝ) * (n j : ℝ) * (if s ≤ j.val then 1 + M else 1) := fun j ↦ by
      push_cast; simp only [r, stepBoxBound, Nat.add_sub_cancel]; split_ifs
      · have := Nat.floor_le (by positivity : 0 ≤ (t : ℝ) * (n j : ℝ) * M); linarith
      · simp
    have h1 : (∏ j : Fin d, ((t * n j + r j : ℕ) : ℝ)) ≤
        ∏ j : Fin d, ((t : ℝ) * (n j : ℝ) * (if s ≤ j.val then 1 + M else 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hcoord j
    have hite : (∏ j : Fin d, (if s ≤ j.val then (1 + M : ℝ) else 1)) = (1 + M) ^ (d - s) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ s ≤ j.val)]
      have hL : (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ s ≤ j.val),
          (if s ≤ j.val then (1 + M : ℝ) else 1)) = (1 + M) ^ (d - s) := by
        rw [Finset.prod_congr rfl fun j hj ↦
            ite_eq_left_iff.mpr fun hc ↦ False.elim (hc (mem_filter.mp hj).2),
          Finset.prod_const, card_filter_ge_fin hs_lt]
      have hR : (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ s ≤ j.val),
          (if s ≤ j.val then (1 + M : ℝ) else 1)) = 1 := Finset.prod_eq_one fun j hj ↦
        ite_eq_right_iff.mpr fun hc ↦ False.elim ((mem_filter.mp hj).2 hc)
      rw [hL, hR, mul_one]
    have h2 : (∏ j : Fin d, ((t : ℝ) * (n j : ℝ) * (if s ≤ j.val then 1 + M else 1))) =
        (t : ℝ) ^ d * (∏ j, n j : ℝ) * (1 + M) ^ (d - s) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hite]
    exact h1.trans_eq h2
  have hpow_M : (1 + M) ^ (d - s) ≤ 1 + (2 : ℝ) ^ d * M := by
    have hgeom : ∀ k : ℕ, (1 + M) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * M := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (1 + M) ^ (k + 1) ≤ (1 + ((2 : ℝ) ^ k - 1) * M) * (1 + M) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
        have hquad : (1 + ((2 : ℝ) ^ k - 1) * M) * (1 + M) ≤
            1 + ((2 : ℝ) ^ (k + 1) - 1) * M := by
          have := one_add_mul_one_add_le
            (sub_nonneg.mpr (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ k))
            zero_le_one hM0 hM1
          rw [show ((2 : ℝ) ^ k - 1) + 1 + ((2 : ℝ) ^ k - 1) * 1 = (2 : ℝ) ^ (k + 1) - 1 by
            rw [pow_succ']; ring] at this
          simpa using this
        exact hstep.trans hquad
    calc
      (1 + M) ^ (d - s) ≤ (1 + M) ^ d := pow_le_pow_right₀ (by linarith) (Nat.sub_le d s)
      _ ≤ 1 + ((2 : ℝ) ^ d - 1) * M := hgeom d
      _ ≤ 1 + (2 : ℝ) ^ d * M := by nlinarith
  have hcast : (#(S + zeroBox (stepBoxBound h t n)) : ℝ) ≤
      ∏ j : Fin d, ((t * n j + r j : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hcard_box
  exact hcast.trans (hprod_le.trans (mul_le_mul_of_nonneg_left hpow_M (by positivity)))

private lemma list_sum_mem_box {d : ℕ} {n : Fin d → ℕ} (j : Fin d) (l : List (Fin d → ℤ))
    (hl : ∀ v ∈ l, v ∈ intBox n) :
    (l.length : ℤ) ≤ (l.sum) j ∧ (l.sum) j ≤ (l.length : ℤ) * (n j : ℤ) := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    have hv := mem_intBox.mp (hl v (by simp)) j
    have ih' := ih fun u hu ↦ hl u (by simp [hu])
    simp only [List.sum_cons, Pi.add_apply, List.length_cons]; push_cast
    constructor <;> nlinarith

private lemma nsmul_subset_box {d t : ℕ} {n : Fin d → ℕ} {A : Finset (Fin d → ℤ)}
    (hA : A ⊆ intBox n) :
    t • A ⊆ Fintype.piFinset fun j ↦ Finset.Icc (t : ℤ) ((t * n j : ℕ) : ℤ) := by
  intro x hx; obtain ⟨m, hm, rfl⟩ := mem_nsmul_iff_exists_sym.mp hx
  let l : List (Fin d → ℤ) := (m : Multiset _).toList
  have hl_coe : (l : Multiset (Fin d → ℤ)) = (m : Multiset _) := Multiset.coe_toList _
  have hl_len : l.length = t := by simp [l]
  have hl_mem : ∀ v ∈ l, v ∈ intBox n := fun v hv ↦
    hA (mem_sym_iff.mp hm v (Sym.mem_coe.mp (hl_coe ▸ Multiset.mem_coe.mpr hv)))
  rw [Fintype.mem_piFinset]; intro j
  have hbd := list_sum_mem_box j l hl_mem; rw [hl_len] at hbd
  rw [show ((m : Multiset (Fin d → ℤ)).sum) j = (l.sum) j by rw [← hl_coe, Multiset.sum_coe],
    Finset.mem_Icc]
  exact ⟨hbd.1, hbd.2.trans_eq (by push_cast; ring)⟩

private lemma restrictedSumset_subset_box {d : ℕ} (t : ℕ+) {n : Fin d → ℕ}
    {A : Finset (Fin d → ℤ)} (hA : A ⊆ intBox n) :
    A.restrictedSumset t ⊆
      Fintype.piFinset fun j ↦ Finset.Icc ((t : ℕ) : ℤ) (((t : ℕ) * n j : ℕ) : ℤ) := by
  intro x hx
  rw [Finset.restrictedSumset_eq_image_sum, Finset.mem_image] at hx
  obtain ⟨U, hU, rfl⟩ := hx
  obtain ⟨hUA, hUcard⟩ := mem_powersetCard.mp hU; rw [Fintype.mem_piFinset]; intro j
  rw [Finset.sum_apply, Finset.mem_Icc]
  exact ⟨(by simp [hUcard] : ((t : ℕ) : ℤ) = ∑ _u ∈ U, 1).trans_le
      (Finset.sum_le_sum fun u hu ↦ (mem_intBox.mp (hA (hUA hu)) j).1),
    (Finset.sum_le_sum fun u hu ↦ (mem_intBox.mp (hA (hUA hu)) j).2).trans_eq
      (by simp [hUcard])⟩

private lemma card_pow_pred_div_stepBox_le {d h t : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) (ht : 1 ≤ t)
    {n : Fin d → ℕ} (hpos : ∀ j, 1 ≤ n j) {A : Finset (Fin d → ℤ)} (hA : A ⊆ intBox n)
    (hAbh : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) h 1) :
    (#A : ℝ) ^ (h - 1) / (#(zeroBox (stepBoxBound h t n)) : ℝ) ≤
      (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) * boxAsymmetryTerm h n := by
  set s := boxCutoffIdx h n; set M := boxAsymmetryTerm h n; have hh1 : 1 ≤ h := by omega
  have hN_pos : (0 : ℝ) < (∏ j, n j : ℝ) := by exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j
  have hNp_pos : (0 : ℝ) < (boxPrefixProd n s : ℝ) := by
    exact_mod_cast boxPrefixProd_pos (fun j ↦ hpos j) s
  have hM_pos : 0 < M := boxAsymmetryTerm_pos h hpos
  have hB_ge := card_stepBox_ge hd hh1 ht hpos (h := h) (t := t)
  have hpow_real : ((#A : ℝ) ^ (h - 1)) ^ h ≤
      ((h.factorial * h ^ d : ℝ) * (∏ j, n j : ℝ)) ^ (h - 1) := by
    have h1 : (#A : ℝ) ^ h ≤ (h.factorial * h ^ d : ℝ) * (∏ j, n j : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left (card_le_maxBhCardBox hA hAbh) h).trans
        (maxBhCardBox_pow_le hh1 hpos)
    have h2 := pow_le_pow_left₀ (by positivity) h1 (h - 1)
    rwa [← pow_mul, mul_comm h (h - 1), pow_mul] at h2
  have hA_pred : (#A : ℝ) ^ (h - 1) ≤ (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
      (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hpow_r : ((#A : ℝ) ^ (h - 1)) ^ (h : ℝ) ≤
        (((h.factorial * h ^ d : ℝ) * (∏ j, n j : ℝ)) ^ (h - 1 : ℕ)) ^ (1 : ℝ) := by
      simpa [Real.rpow_natCast] using hpow_real
    have hroot := Real.rpow_le_rpow (by positivity) hpow_r (by positivity : 0 ≤ 1 / (h : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hh_pos.ne', Real.rpow_one,
      Real.rpow_one, ← Real.rpow_natCast ((h.factorial * h ^ d : ℝ) * (∏ j, n j : ℝ)),
      ← Real.rpow_mul (by positivity), Nat.cast_sub hh1, Nat.cast_one,
      mul_one_div, Real.mul_rpow (by positivity) hN_pos.le] at hroot
    exact hroot
  have hN_div : (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) /
      (((∏ j, n j : ℝ) / (boxPrefixProd n s : ℝ)) * M ^ (d - s)) = M := by
    have hh0 : (h : ℝ) ≠ 0 := by positivity
    have hexp : ((h : ℝ) - 1) / (h : ℝ) + (-1 : ℝ) = -(1 / (h : ℝ)) := by field_simp [hh0]; ring
    have hN_exp : (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) / (∏ j, n j : ℝ) =
        1 / (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos, hexp,
        Real.rpow_neg hN_pos.le, ← one_div]
    have hM_pow : (boxPrefixProd n s : ℝ) / (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) = M ^ (d - s + 1) := by
      rw [show M = boxAsymmetryTerm h n from rfl, boxAsymmetryTerm_def,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel (by positivity : ((d - s + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one]
    calc (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) /
          (((∏ j, n j : ℝ) / (boxPrefixProd n s : ℝ)) * M ^ (d - s))
          = ((∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) / (∏ j, n j : ℝ)) *
              (boxPrefixProd n s : ℝ) / M ^ (d - s) := by
            field_simp [hNp_pos.ne', hN_pos.ne', pow_ne_zero (d - s) hM_pos.ne']
      _ = M ^ (d - s + 1) / M ^ (d - s) := by rw [hN_exp, one_div_mul_eq_div, hM_pow]
      _ = M := by rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero (d - s) hM_pos.ne')]
  rw [← hN_div, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) hA_pred (by positivity) hB_ge

private lemma inv_one_sub_sq_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 / (1 - δ) ^ 2 ≤ 1 + 8 * δ := by
  rw [div_le_iff₀ (by nlinarith : 0 < (1 - δ) ^ 2)]
  nlinarith [mul_nonneg h0 (by nlinarith [sq_nonneg δ] : 0 ≤ 6 - 15 * δ + 8 * δ ^ 2)]

private lemma rpow_le_lead_mul_one_add {d h : ℕ} (hh1 : 1 ≤ h) {A : Finset (Fin d → ℤ)}
    {L N F C M : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N) (hF : 0 ≤ F) (hCM : 0 ≤ C * M)
    (hlead : L ^ (1 / (h : ℝ)) = F) (hpow : (#A : ℝ) ^ h ≤ (L * N) * (1 + C * M)) :
    (#A : ℝ) ≤ F * N ^ (1 / (h : ℝ)) * (1 + C * M) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hrhs : ((#A : ℝ) ^ (h : ℝ)) ^ (1 / (h : ℝ)) ≤ ((L * N) * (1 + C * M)) ^ (1 / (h : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hpow) (by positivity)
  have hlhs : ((#A : ℝ) ^ (h : ℝ)) ^ (1 / (h : ℝ)) = (#A : ℝ) := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hh_pos.ne', Real.rpow_one]
  have h1CM : (1 + C * M) ^ (1 / (h : ℝ)) ≤ 1 + C * M := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + C * M)
      (div_le_one_of_le₀ (by exact_mod_cast hh1 : (1 : ℝ) ≤ (h : ℝ)) (by positivity))
  rw [hlhs, Real.mul_rpow (mul_nonneg hL hN) (by linarith), Real.mul_rpow hL hN, hlead] at hrhs
  exact hrhs.trans (mul_le_mul_of_nonneg_left h1CM (mul_nonneg hF (Real.rpow_nonneg hN _)))

private lemma maxBhCardBox_le_even {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      (maxBhCardBox (2 * t) n : ℝ) ≤
        boxBhLeadFactor d (2 * t) * (∏ j, n j : ℝ) ^ (1 / ((2 * t : ℕ) : ℝ)) *
          (1 + C * boxAsymmetryTerm (2 * t) n) := by
  let h := 2 * t; let K₁ : ℝ := (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ))
  let C : ℝ := (2 : ℝ) ^ d + K₁ + (2 : ℝ) ^ d * K₁
  have hK₁ : 0 ≤ K₁ := by positivity
  have hC0 : 0 ≤ C := add_nonneg (add_nonneg (by positivity) hK₁) (mul_nonneg (by positivity) hK₁)
  refine ⟨C, hC0, fun n hpos _ ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_bh, hA_card⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardBox h n
  rw [← hA_card]
  have hh2 : 2 ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  have hN_pos : (0 : ℝ) < (∏ j, n j : ℝ) := by exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j
  set M := boxAsymmetryTerm h n
  have hM0 : 0 ≤ M := boxAsymmetryTerm_nonneg h n
  have hM1 : M ≤ 1 := boxAsymmetryTerm_le_one hd hh1 hpos
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (boxBhLeadFactor_pos hh2).le (Real.rpow_nonneg hN_pos.le _))
      (add_nonneg zero_le_one (mul_nonneg hC0 hM0))
  · set B := zeroBox (stepBoxBound h t n)
    have hB_ne : B.Nonempty := stepBox_nonempty h t n
    have hB_pos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast hB_ne.card_pos
    have hK_div : (#A : ℝ) ^ (h - 1) / (#B : ℝ) ≤ K₁ * M :=
      card_pow_pred_div_stepBox_le hd hh2 ht hpos hA_sub hA_bh
    have hL3 := card_sq_le_div_mul_tsum_diffRepCount (A := t • A) hB_ne
    have hL4 := tsum_diffRepCount_nsmul_zeroBox_le ht (stepBoxBound h t n) hA_bh
    have hL34 : (#(t • A) : ℝ) ^ 2 ≤ (#(t • A + B) : ℝ) * (1 + K₁ * M) := by
      have hdiv_eq : (#(t • A + B) : ℝ) / (#B : ℝ) ^ 2 *
          ((#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * t - 1)) =
          (#(t • A + B) : ℝ) * (1 + (#A : ℝ) ^ (h - 1) / (#B : ℝ)) := by
        change _ = (#(t • A + B) : ℝ) * (1 + (#A : ℝ) ^ (2 * t - 1) / (#B : ℝ))
        field_simp [hB_pos.ne']
      calc (#(t • A) : ℝ) ^ 2 ≤ (#(t • A + B) : ℝ) / (#B : ℝ) ^ 2 *
            ((#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * t - 1)) :=
          hL3.trans (mul_le_mul_of_nonneg_left hL4 (by positivity))
        _ = (#(t • A + B) : ℝ) * (1 + (#A : ℝ) ^ (h - 1) / (#B : ℝ)) := hdiv_eq
        _ ≤ (#(t • A + B) : ℝ) * (1 + K₁ * M) := by gcongr
    have hsum_box := card_sumset_add_stepBox_le hd hh1 ht hpos (nsmul_subset_box hA_sub)
    have hcard_tA : (#A : ℝ) ^ h ≤ (t.factorial : ℝ) ^ 2 * (#(t • A) : ℝ) ^ 2 := by
      have hreal : (#A : ℝ) ^ t ≤ (t.factorial : ℝ) * (#(t • A) : ℝ) := by
        exact_mod_cast card_pow_le_factorial_mul_card_nsmul_of_isAddSidonOfOrder (by omega) hA_bh
      have hsq := pow_le_pow_left₀ (by positivity) hreal 2
      rw [mul_pow, ← pow_mul, Nat.mul_comm t 2] at hsq; exact hsq
    have hquad := one_add_mul_one_add_le (a := (2 : ℝ) ^ d) (b := K₁) (by positivity) hK₁ hM0 hM1
    have hpow_h : (#A : ℝ) ^ h ≤
        ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ d * (∏ j, n j : ℝ)) * (1 + C * M) := by
      calc (#A : ℝ) ^ h ≤ (t.factorial : ℝ) ^ 2 * (#(t • A) : ℝ) ^ 2 := hcard_tA
        _ ≤ (t.factorial : ℝ) ^ 2 * ((#(t • A + B) : ℝ) * (1 + K₁ * M)) :=
            mul_le_mul_of_nonneg_left hL34 (by positivity)
        _ ≤ (t.factorial : ℝ) ^ 2 *
              (((t : ℝ) ^ d * (∏ j, n j : ℝ) * (1 + (2 : ℝ) ^ d * M)) * (1 + K₁ * M)) := by gcongr
        _ = ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ d * (∏ j, n j : ℝ)) *
              ((1 + (2 : ℝ) ^ d * M) * (1 + K₁ * M)) := by ring
        _ ≤ ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ d * (∏ j, n j : ℝ)) * (1 + C * M) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
    have hlead_eq :
        ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ d) ^ (1 / (h : ℝ)) = boxBhLeadFactor d h := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (t.factorial : ℝ) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (t : ℝ) d,
        ← Real.rpow_mul (by positivity), mul_one_div, mul_one_div, boxBhLeadFactor_even]
      norm_cast
    exact rpow_le_lead_mul_one_add hh1 (by positivity) hN_pos.le (boxBhLeadFactor_pos hh2).le
      (mul_nonneg hC0 hM0) hlead_eq hpow_h

private lemma maxBhCardBox_le_odd {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      (maxBhCardBox (2 * t - 1) n : ℝ) ≤
        boxBhLeadFactor d (2 * t - 1) * (∏ j, n j : ℝ) ^ (1 / ((2 * t - 1 : ℕ) : ℝ)) *
          (1 + C * boxAsymmetryTerm (2 * t - 1) n) := by
  let h := 2 * t - 1; let K₁ : ℝ := (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ))
  let c_t : ℝ := ((t * (t - 1) : ℕ) : ℝ) / 2
  let C_mid : ℝ := (2 : ℝ) ^ d + (t : ℝ) * K₁ + (2 : ℝ) ^ d * ((t : ℝ) * K₁)
  let C_odd : ℝ := C_mid + 8 * c_t + C_mid * (8 * c_t); let C : ℝ := max (2 * c_t) C_odd
  have hK₁ : 0 ≤ K₁ := by positivity
  have hc_t : 0 ≤ c_t := by positivity
  have hC_mid : 0 ≤ C_mid :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hK₁))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) hK₁))
  have hC_odd : 0 ≤ C_odd := add_nonneg (add_nonneg hC_mid (mul_nonneg (by norm_num) hc_t))
    (mul_nonneg hC_mid (mul_nonneg (by norm_num) hc_t))
  have hC0 : 0 ≤ C := le_max_of_le_right hC_odd
  refine ⟨C, hC0, fun n hpos _ ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_bh, hA_card⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardBox h n
  rw [← hA_card]
  have hh2 : 2 ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  have ht1 : 1 ≤ t := by omega
  have hN_pos : (0 : ℝ) < (∏ j, n j : ℝ) := by exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j
  set M := boxAsymmetryTerm h n
  have hM0 : 0 ≤ M := boxAsymmetryTerm_nonneg h n
  have hM1 : M ≤ 1 := boxAsymmetryTerm_le_one hd hh1 hpos
  by_cases hA_le_lead : (#A : ℝ) ≤ boxBhLeadFactor d h * (∏ j, n j : ℝ) ^ (1 / (h : ℝ))
  · have h1CM : 1 ≤ 1 + C * M := by nlinarith [mul_nonneg hC0 hM0]
    have hlead0 : 0 ≤ boxBhLeadFactor d h * (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) :=
      mul_nonneg (boxBhLeadFactor_pos hh2).le (Real.rpow_nonneg hN_pos.le _)
    exact hA_le_lead.trans (by simpa [h] using mul_le_mul_of_nonneg_left h1CM hlead0)
  · push Not at hA_le_lead
    by_cases hA_small : (#A : ℝ) ≤ 2 * c_t
    · have hinv := inv_prod_rpow_le_boxAsymmetryTerm hd hh1 hpos
      have hNrpow_pos : 0 < (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) := Real.rpow_pos_of_pos hN_pos _
      have hA_bound : (#A : ℝ) ≤ (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) * (2 * c_t * M) := by
        calc (#A : ℝ) ≤ 2 * c_t := hA_small
          _ = (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) *
                (2 * c_t * (1 / (∏ j, n j : ℝ) ^ (1 / (h : ℝ)))) := by field_simp [hNrpow_pos.ne']
          _ ≤ (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) * (2 * c_t * M) := by gcongr
      have h1CM : 2 * c_t * M ≤ 1 + C * M := by
        have h2C : 2 * c_t ≤ C := le_max_left _ _; nlinarith [mul_le_mul_of_nonneg_right h2C hM0]
      have htail : 0 ≤ (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) * (1 + C * M) :=
        mul_nonneg (Real.rpow_nonneg hN_pos.le _) (add_nonneg zero_le_one (mul_nonneg hC0 hM0))
      have hmid : (#A : ℝ) ≤ (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) * (1 + C * M) :=
        hA_bound.trans (mul_le_mul_of_nonneg_left h1CM (Real.rpow_nonneg hN_pos.le _))
      exact hmid.trans (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right (one_le_boxBhLeadFactor hd hh2) htail)
    · push Not at hA_small
      have hA_gt_N : (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) < (#A : ℝ) :=
        (le_mul_of_one_le_left (Real.rpow_nonneg hN_pos.le _)
          (one_le_boxBhLeadFactor hd hh2)).trans_lt hA_le_lead
      have hA_pos : (0 : ℝ) < (#A : ℝ) := (Real.rpow_pos_of_pos hN_pos _).trans hA_gt_N
      let δ : ℝ := c_t / (#A : ℝ)
      have hδ0 : 0 ≤ δ := div_nonneg hc_t hA_pos.le
      have hδ_half : δ ≤ 1 / 2 := (div_le_iff₀ hA_pos).mpr (by linarith)
      have h1δ_pos : 0 < 1 - δ := by linarith
      let t' : ℕ+ := ⟨t, ht1⟩
      have hcard_D : (#A : ℝ) ^ t * (1 - δ) ≤
          (t.factorial : ℝ) * (#(A.restrictedSumset t') : ℝ) := by
        have h1 :=
          card_pow_sub_le_factorial_mul_card_restrictedSumset
            (t := t') (h := h) (by dsimp [t']; omega) hA_bh
        have hApow : (#A : ℝ) ^ t = (#A : ℝ) ^ (t - 1) * (#A : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
        have heq : (#A : ℝ) ^ t - c_t * (#A : ℝ) ^ (t - 1) = (#A : ℝ) ^ t * (1 - δ) := by
          rw [hApow]; simp only [δ]; field_simp [hA_pos.ne']
        dsimp only [c_t] at heq; rw [← heq]; exact h1
      have hcard_D_sq : (#A : ℝ) ^ (2 * t) * (1 - δ) ^ 2 ≤
          (t.factorial : ℝ) ^ 2 * (#(A.restrictedSumset t') : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hcard_D 2
        simpa [mul_pow, ← pow_mul, Nat.mul_comm t 2] using hsq
      set B := zeroBox (stepBoxBound h t n)
      have hB_ne : B.Nonempty := stepBox_nonempty h t n
      have hB_pos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast hB_ne.card_pos
      have hK_div : (#A : ℝ) ^ (h - 1) / (#B : ℝ) ≤ K₁ * M :=
        card_pow_pred_div_stepBox_le hd hh2 ht1 hpos hA_sub hA_bh
      have hL3 := card_sq_le_div_mul_tsum_diffRepCount (A := A.restrictedSumset t') hB_ne
      have hL4 :=
        tsum_diffRepCount_restrictedSumset_zeroBox_le t' (stepBoxBound h t n) hA_bh
      have hL34 : (#(A.restrictedSumset t') : ℝ) ^ 2 ≤
          (#(A.restrictedSumset t' + B) : ℝ) * ((#A : ℝ) / (t : ℝ)) * (1 + (t : ℝ) * K₁ * M) := by
        have hpow_2t1 : (#A : ℝ) ^ (2 * t - 1) = (#A : ℝ) * (#A : ℝ) ^ (h - 1) := by
          rw [(by omega : 2 * t - 1 = 1 + (h - 1)), pow_add, pow_one]
        have hdiv_eq : (#(A.restrictedSumset t' + B) : ℝ) / (#B : ℝ) ^ 2 *
            ((#A : ℝ) / (t : ℝ) * (#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * t - 1)) =
            (#(A.restrictedSumset t' + B) : ℝ) * ((#A : ℝ) / (t : ℝ)) *
              (1 + (t : ℝ) * ((#A : ℝ) ^ (h - 1) / (#B : ℝ))) := by
          rw [hpow_2t1]
          field_simp [hB_pos.ne', (by positivity : (t : ℝ) ≠ 0)]
        calc (#(A.restrictedSumset t') : ℝ) ^ 2
            ≤ (#(A.restrictedSumset t' + B) : ℝ) / (#B : ℝ) ^ 2 *
                ((#A : ℝ) / (t : ℝ) * (#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * t - 1)) :=
            hL3.trans (mul_le_mul_of_nonneg_left hL4 (by positivity))
          _ = (#(A.restrictedSumset t' + B) : ℝ) * ((#A : ℝ) / (t : ℝ)) *
                (1 + (t : ℝ) * ((#A : ℝ) ^ (h - 1) / (#B : ℝ))) := hdiv_eq
          _ ≤ (#(A.restrictedSumset t' + B) : ℝ) * ((#A : ℝ) / (t : ℝ)) *
                (1 + (t : ℝ) * K₁ * M) := by
              have h3 := mul_le_mul_of_nonneg_left hK_div (by positivity : (0 : ℝ) ≤ (t : ℝ))
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hsum_box :=
        card_sumset_add_stepBox_le hd hh1 ht1 hpos (restrictedSumset_subset_box t' hA_sub)
      have hinv_δ : 1 / (1 - δ) ^ 2 ≤ 1 + 8 * c_t * M := by
        have hinvA : 1 / (#A : ℝ) ≤ M :=
          (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN_pos _) hA_gt_N.le).trans
            (inv_prod_rpow_le_boxAsymmetryTerm hd hh1 hpos)
        have hδ_le : δ ≤ c_t * M := by
          simpa [δ, div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hinvA hc_t
        exact (inv_one_sub_sq_le hδ0 hδ_half).trans (by linarith)
      have hquad1 := one_add_mul_one_add_le (a := (2 : ℝ) ^ d) (b := (t : ℝ) * K₁)
        (by positivity) (mul_nonneg (by positivity) hK₁) hM0 hM1
      have hquad2 :=
        one_add_mul_one_add_le (a := C_mid) (b := 8 * c_t) hC_mid (by positivity) hM0 hM1
      have hmul_3 :
          (1 + (2 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M) ≤ 1 + C * M := by
        have hCC : C_odd ≤ C := le_max_right _ _
        calc (1 + (2 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M)
            ≤ (1 + C_mid * M) * (1 + 8 * c_t * M) :=
              mul_le_mul_of_nonneg_right hquad1 (add_nonneg zero_le_one (by positivity))
          _ ≤ 1 + C_odd * M := hquad2
          _ ≤ 1 + C * M := by linarith [mul_le_mul_of_nonneg_right hCC hM0]
      have ht_pow_div : (t : ℝ) ^ d / (t : ℝ) = (t : ℝ) ^ (d - 1 : ℕ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
        field_simp [(by positivity : (t : ℝ) ≠ 0)]
      have hstep1 : (#A : ℝ) ^ h * ((#A : ℝ) * (1 - δ) ^ 2) ≤
          (#A : ℝ) * ((t.factorial : ℝ) ^ 2 / (t : ℝ) * (#(A.restrictedSumset t' + B) : ℝ) *
            (1 + (t : ℝ) * K₁ * M)) := by
        calc (#A : ℝ) ^ h * ((#A : ℝ) * (1 - δ) ^ 2) = (#A : ℝ) ^ (2 * t) * (1 - δ) ^ 2 := by
              rw [← mul_assoc, ← pow_succ]; congr 2; omega
          _ ≤ (t.factorial : ℝ) ^ 2 * (#(A.restrictedSumset t') : ℝ) ^ 2 := hcard_D_sq
          _ ≤ (t.factorial : ℝ) ^ 2 * ((#(A.restrictedSumset t' + B) : ℝ) * ((#A : ℝ) / (t : ℝ)) *
                (1 + (t : ℝ) * K₁ * M)) := mul_le_mul_of_nonneg_left hL34 (by positivity)
          _ = (#A : ℝ) * ((t.factorial : ℝ) ^ 2 / (t : ℝ) * (#(A.restrictedSumset t' + B) : ℝ) *
                (1 + (t : ℝ) * K₁ * M)) := by ring
      have hstep2 : (#A : ℝ) ^ h ≤ ((t.factorial : ℝ) ^ 2 / (t : ℝ) *
          (#(A.restrictedSumset t' + B) : ℝ) * (1 + (t : ℝ) * K₁ * M)) * (1 / (1 - δ) ^ 2) :=
        ((le_div_iff₀ (by positivity : 0 < (#A : ℝ) * (1 - δ) ^ 2)).mpr hstep1).trans_eq
          (by field_simp [hA_pos.ne', h1δ_pos.ne'])
      have hpow_h : (#A : ℝ) ^ h ≤
          ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ (d - 1 : ℕ) * (∏ j, n j : ℝ)) * (1 + C * M) := by
        have h0a : 0 ≤ (t.factorial : ℝ) ^ 2 / (t : ℝ) *
            (#(A.restrictedSumset t' + B) : ℝ) * (1 + (t : ℝ) * K₁ * M) :=
          mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by positivity) hK₁) hM0))
        calc (#A : ℝ) ^ h ≤ ((t.factorial : ℝ) ^ 2 / (t : ℝ) *
              (#(A.restrictedSumset t' + B) : ℝ) * (1 + (t : ℝ) * K₁ * M)) *
              (1 / (1 - δ) ^ 2) := hstep2
          _ ≤ ((t.factorial : ℝ) ^ 2 / (t : ℝ) * ((t : ℝ) ^ d * (∏ j, n j : ℝ) *
                (1 + (2 : ℝ) ^ d * M)) * (1 + (t : ℝ) * K₁ * M)) * (1 + 8 * c_t * M) := by
              have h0b : 0 ≤ 1 / (1 - δ) ^ 2 := by positivity
              gcongr
          _ = ((t.factorial : ℝ) ^ 2 * ((t : ℝ) ^ d / (t : ℝ)) * (∏ j, n j : ℝ)) *
                ((1 + (2 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M)) := by ring
          _ ≤ ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ (d - 1 : ℕ) * (∏ j, n j : ℝ)) * (1 + C * M) := by
              rw [ht_pow_div]; exact mul_le_mul_of_nonneg_left hmul_3 (by positivity)
      have hlead_eq : ((t.factorial : ℝ) ^ 2 * (t : ℝ) ^ (d - 1 : ℕ)) ^ (1 / (h : ℝ)) =
          boxBhLeadFactor d h := by
        have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (t.factorial : ℝ) 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (t : ℝ) (d - 1), hd_sub,
          ← Real.rpow_mul (by positivity), mul_one_div, mul_one_div, boxBhLeadFactor_odd ht1]
        norm_cast
      exact rpow_le_lead_mul_one_add hh1 (by positivity) hN_pos.le (boxBhLeadFactor_pos hh2).le
        (mul_nonneg hC0 hM0) hlead_eq hpow_h

/-- **Main higher-dimensional box $B_h$-density upper bound**: for fixed `1 ≤ d` and `2 ≤ h`,
there exists a constant `C ≥ 0` depending only on `d` and `h` such that for every monotone
positive box `n₁ ≤ ⋯ ≤ n_d`,
`F_h(n_1, ..., n_d) ≤ boxBhLeadFactor d h * N^(1/h) * (1 + C * boxAsymmetryTerm h n)`. -/
theorem maxBhCardBox_le_boxBhLeadFactor {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      (maxBhCardBox h n : ℝ) ≤
        boxBhLeadFactor d h * (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) *
          (1 + C * boxAsymmetryTerm h n) := by
  rcases Nat.even_or_odd h with ⟨t, ht_eq⟩ | ⟨k, hk_eq⟩
  · rw [(by omega : h = 2 * t)]; exact maxBhCardBox_le_even hd (by omega)
  · rw [(by omega : h = 2 * (k + 1) - 1)]; exact maxBhCardBox_le_odd hd (by omega)

/-- Cilleruelo's asymmetric box Sidon upper bound (`h = 2`):
`F_2(n_1, ..., n_d) ≤ N^(1/2) * (1 + C * boxAsymmetryTerm 2 n)`. -/
theorem maxSidonCardBox_le_cilleruelo {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      (maxBhCardBox 2 n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) * (1 + C * boxAsymmetryTerm 2 n) := by
  obtain ⟨C, hC0, hC⟩ := maxBhCardBox_le_boxBhLeadFactor (d := d) (h := 2) hd (le_refl 2)
  exact ⟨C, hC0, fun n hpos hmono ↦ by simpa using hC n hpos hmono⟩

private lemma symm_error_exponent_identity {d h m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    ((m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * boxAsymmetryTerm h (fun _ : Fin d ↦ m) =
      (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhh : (h : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [boxAsymmetryTerm_const hd hh hm, ← Real.rpow_add hm0]; congr 1; field_simp [hhh, hd1]; ring

/-- Rackham–Šarka's symmetric box $B_h$ upper bound (`h ≥ 2`):
`F_h(m, ..., m) ≤ boxBhLeadFactor d h * m^(d/h) + C * m^(d^2 / (h * (d + 1)))`. -/
theorem maxBhCardBox_symm_le_rackhamSarka {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (maxBhCardBox h (fun _ : Fin d ↦ m) : ℝ) ≤
        boxBhLeadFactor d h * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
          C * (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
  obtain ⟨C₀, hC₀, hbound⟩ := maxBhCardBox_le_boxBhLeadFactor (d := d) (h := h) hd hh
  refine ⟨boxBhLeadFactor d h * C₀, mul_nonneg (boxBhLeadFactor_pos hh).le hC₀, fun m hm ↦ ?_⟩
  have hspec := hbound (fun _ : Fin d ↦ m) (fun _ ↦ hm) (fun _ _ _ ↦ le_rfl)
  have hprod : (∏ _j : Fin d, m : ℝ) ^ (1 / (h : ℝ)) = (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul (by positivity), mul_one_div]
  rw [hprod] at hspec
  have hexp := symm_error_exponent_identity (d := d) (h := h) (m := m) hd (by omega) hm
  calc (maxBhCardBox h (fun _ : Fin d ↦ m) : ℝ)
      ≤ boxBhLeadFactor d h * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) *
          (1 + C₀ * boxAsymmetryTerm h (fun _ : Fin d ↦ m)) := hspec
    _ = boxBhLeadFactor d h * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) + (boxBhLeadFactor d h * C₀) *
          (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
        rw [← hexp]; ring

/-- Lindström's symmetric box Sidon upper bound (`h = 2`):
`F_2(m, ..., m) ≤ m^(d/2) + C * m^(d^2 / (2d + 2))`. -/
theorem maxSidonCardBox_symm_le_lindstrom {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (maxBhCardBox 2 (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) / 2) + C * (m : ℝ) ^ ((d : ℝ) ^ 2 / (2 * (d : ℝ) + 2)) := by
  obtain ⟨C, hC0, hC⟩ := maxBhCardBox_symm_le_rackhamSarka (d := d) (h := 2) hd (le_refl 2)
  exact ⟨C, hC0, fun m hm ↦ by
    simpa [boxBhLeadFactor_two, show (2 : ℝ) * ((d : ℝ) + 1) = 2 * (d : ℝ) + 2 by ring] using
      hC m hm⟩

end BoxDensityMain

end Papers.arxiv_2111_08076
