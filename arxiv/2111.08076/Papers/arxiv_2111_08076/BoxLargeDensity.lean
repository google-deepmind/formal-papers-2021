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

public import Papers.arxiv_2111_08076.BoxDensity

import Papers.arxiv_2111_08076.AdditiveEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-$h$ Symmetric Box $B_h$-Density Upper Bound

This module formalizes under standard Lean axioms the Rackham–Šarka large-$h$ symmetric box
$B_h$-density bound (Equation (11)), the convergence $\epsilon(h) \to 0$ as $h \to \infty$,
strict asymptotic improvement of the leading factor over Equation (9) for large $h$, and the
enclosing-box corollary mentioned in Section 3 (`elbueno3107.tex:256–263, 360`), all in
`namespace Papers.arxiv_2111_08076`.

## Main declarations

* `boxBhLargeEps`, `tendsto_boxBhLargeEps`: the explicit $h$-only correction $\epsilon(h) =
  4^{1 / h} - 1$ satisfying $\epsilon(h) \ge 0$ and $\epsilon(h) \to 0$ as $h \to \infty$.
* `boxBhLargeLeadFactor`, `boxBhLargeLeadFactor_even`, `boxBhLargeLeadFactor_odd`: the large-$h$
  leading factor $(\pi d)^{d / (2h)} (1 + \epsilon) t^{d / (2h)} (t!)^{2 / h}$ (even $h = 2t$) or
  $(\pi d)^{d / (2h)} (1 + \epsilon) t^{(d - 2) / (2h)} (t!)^{2 / h}$ (odd $h = 2t - 1$).
* `boxBhLargeLeadFactor_lt_boxBhLeadFactor`, `eventually_boxBhLargeLeadFactor_lt`: proves that
  `boxBhLargeLeadFactor d h (boxBhLargeEps h) < boxBhLeadFactor d h` for all sufficiently large
  $h$ (explicitly whenever $16 \pi d < (h + 1) / 2$).
* `maxBhCardBox_symm_le_rackhamSarka_large`, `maxBhCardBox_symm_le_rackhamSarka_large_even`,
  `maxBhCardBox_symm_le_rackhamSarka_large_odd`: Rackham–Šarka large-$h$ symmetric box $B_h$
  density upper bound (Equation (11)) in unified and explicit even/odd parity forms.
* `maxBhCardBox_le_rackhamSarka_large_enclosing`: enclosing symmetric-box corollary for monotone
  boxes (`elbueno3107.tex:360`).

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`, Section 3):
* Lines 256–263 (Equation (11)): `boxBhLargeEps`, `tendsto_boxBhLargeEps`,
  `boxBhLargeLeadFactor`, `eventually_boxBhLargeLeadFactor_lt`,
  `maxBhCardBox_symm_le_rackhamSarka_large`, `maxBhCardBox_symm_le_rackhamSarka_large_even`,
  `maxBhCardBox_symm_le_rackhamSarka_large_odd`.
* Line 360: `maxBhCardBox_le_rackhamSarka_large_enclosing`.

## Formalization notes

None.
-/

public section

open Finset Function Filter
open scoped Pointwise

namespace Papers.arxiv_2111_08076

/-! ### 1. Large-$h$ Correction Term $\epsilon(h)$ and Leading Factor -/

section LargeHParameters

/-- The uniform-in-$d$ large-$h$ leading-factor error $\epsilon(h) = 4^{1 / h} - 1$. -/
noncomputable def boxBhLargeEps (h : ℕ) : ℝ :=
  (4 : ℝ) ^ (1 / (h : ℝ)) - 1

theorem boxBhLargeEps_def (h : ℕ) : boxBhLargeEps h = (4 : ℝ) ^ (1 / (h : ℝ)) - 1 := by rfl

theorem boxBhLargeEps_nonneg (h : ℕ) : 0 ≤ boxBhLargeEps h := by
  rw [boxBhLargeEps_def]
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / (h : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  linarith

theorem one_add_boxBhLargeEps (h : ℕ) : 1 + boxBhLargeEps h = (4 : ℝ) ^ (1 / (h : ℝ)) := by
  rw [boxBhLargeEps_def]; ring

theorem boxBhLargeEps_le_three_div {h : ℕ} (hh : 1 ≤ h) : boxBhLargeEps h ≤ 3 / (h : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hbern : (4 : ℝ) ≤ (1 + 3 / (h : ℝ)) ^ h := by
    have h1 := one_add_mul_le_pow (R := ℝ) (a := 3 / (h : ℝ))
      (by linarith [show (0 : ℝ) ≤ 3 / (h : ℝ) by positivity]) h
    have hmul : (h : ℝ) * (3 / (h : ℝ)) = 3 := by field_simp [hh_pos.ne']
    linarith
  have hr := Real.rpow_le_rpow (by norm_num) hbern (by positivity : 0 ≤ 1 / (h : ℝ))
  have hrhs : ((1 + 3 / (h : ℝ)) ^ h) ^ (1 / (h : ℝ)) = 1 + 3 / (h : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hh_pos.ne', Real.rpow_one]
  rw [hrhs] at hr
  rw [boxBhLargeEps_def]; linarith

/-- The correction term $\epsilon(h) = 4^{1 / h} - 1$ satisfies $\epsilon(h) \to 0$ as
$h \to \infty$. -/
theorem tendsto_boxBhLargeEps : Tendsto boxBhLargeEps atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (3 / ε) + 1, fun h hh ↦ ?_⟩
  have hh1 : 1 ≤ h := by omega
  have hceil : 3 / ε < (h : ℝ) := by
    have h1 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (3 / ε) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hlt : 3 / (h : ℝ) < ε := (div_lt_iff₀ hh_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hceil])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boxBhLargeEps_nonneg h)]
  exact (boxBhLargeEps_le_three_div hh1).trans_lt hlt

/-- The Rackham–Šarka large-$h$ leading factor:
`(π d)^(d / (2h)) * (1 + ε) * t^(d / (2h)) * (t!)^(2 / h)` for even `h = 2t`, and
`(π d)^(d / (2h)) * (1 + ε) * t^((d - 2) / (2h)) * (t!)^(2 / h)` for odd `h = 2t - 1`, where
`t = (h + 1) / 2`. -/
noncomputable def boxBhLargeLeadFactor (d h : ℕ) (ε : ℝ) : ℝ :=
  let t : ℕ := (h + 1) / 2
  if Even h then
    (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) * (1 + ε) *
      (t : ℝ) ^ ((d : ℝ) / (2 * (h : ℝ))) * (t.factorial : ℝ) ^ (2 / (h : ℝ))
  else
    (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) * (1 + ε) *
      (t : ℝ) ^ (((d : ℝ) - 2) / (2 * (h : ℝ))) * (t.factorial : ℝ) ^ (2 / (h : ℝ))

theorem boxBhLargeLeadFactor_def (d h : ℕ) (ε : ℝ) :
    boxBhLargeLeadFactor d h ε =
      if Even h then
        (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) * (1 + ε) *
          (((h + 1) / 2 : ℕ) : ℝ) ^ ((d : ℝ) / (2 * (h : ℝ))) *
          (((h + 1) / 2).factorial : ℝ) ^ (2 / (h : ℝ))
      else
        (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) * (1 + ε) *
          (((h + 1) / 2 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / (2 * (h : ℝ))) *
          (((h + 1) / 2).factorial : ℝ) ^ (2 / (h : ℝ)) := by rfl

theorem boxBhLargeLeadFactor_even {d t : ℕ} (ε : ℝ) :
    boxBhLargeLeadFactor d (2 * t) ε =
      (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * ((2 * t : ℕ) : ℝ))) * (1 + ε) *
        (t : ℝ) ^ ((d : ℝ) / (2 * ((2 * t : ℕ) : ℝ))) *
        (t.factorial : ℝ) ^ (2 / ((2 * t : ℕ) : ℝ)) := by
  simp [boxBhLargeLeadFactor_def, even_two_mul t, show (2 * t + 1) / 2 = t by omega]

theorem boxBhLargeLeadFactor_odd {d t : ℕ} (ht : 1 ≤ t) (ε : ℝ) :
    boxBhLargeLeadFactor d (2 * t - 1) ε =
      (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * ((2 * t - 1 : ℕ) : ℝ))) * (1 + ε) *
        (t : ℝ) ^ (((d : ℝ) - 2) / (2 * ((2 * t - 1 : ℕ) : ℝ))) *
        (t.factorial : ℝ) ^ (2 / ((2 * t - 1 : ℕ) : ℝ)) := by
  have hodd : ¬ Even (2 * t - 1) := by intro ⟨k, hk⟩; omega
  simp [boxBhLargeLeadFactor_def, hodd, show (2 * t - 1 + 1) / 2 = t by omega]

theorem boxBhLargeLeadFactor_pos {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) {ε : ℝ} (hε : -1 < ε) :
    0 < boxBhLargeLeadFactor d h ε := by
  have ht : 1 ≤ (h + 1) / 2 := by omega
  have hpi : 0 < Real.pi := by linarith [Real.two_le_pi]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1ε : 0 < 1 + ε := by linarith
  rw [boxBhLargeLeadFactor_def]
  split_ifs <;> positivity

theorem one_le_boxBhLargeLeadFactor {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ boxBhLargeLeadFactor d h ε := by
  set t : ℕ := (h + 1) / 2
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hpi_d : 1 ≤ Real.pi * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [Real.two_le_pi]
  have hpid_ge1 : 1 ≤ (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) :=
    Real.one_le_rpow hpi_d (by positivity)
  have h1ε : 1 ≤ 1 + ε := by linarith
  have htf_ge1 : (1 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  rw [boxBhLargeLeadFactor_def]
  split_ifs
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpid_ge1 h1ε)
        (Real.one_le_rpow ht_ge1 (by positivity)))
      (Real.one_le_rpow htf_ge1 (by positivity))
  · have htail : 1 ≤ (t : ℝ) ^ (((d : ℝ) - 2) / (2 * (h : ℝ))) *
        (t.factorial : ℝ) ^ (2 / (h : ℝ)) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have htf4 : (t : ℝ) ≤ (t.factorial : ℝ) ^ 4 := by
          have htf1 : (t : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial t
          calc (t : ℝ) ≤ (t.factorial : ℝ) := htf1
            _ ≤ (t.factorial : ℝ) ^ 4 := le_self_pow₀ htf_ge1 (by norm_num)
        have hbase : 1 ≤ (t.factorial : ℝ) ^ 4 * (t : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div ht_pos]
          exact htf4
        have hr := Real.one_le_rpow hbase (by positivity : 0 ≤ 1 / (2 * (h : ℝ)))
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (t.factorial : ℝ) 4,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul ht_pos.le] at hr
        have he1 : ((4 : ℕ) : ℝ) * (1 / (2 * (h : ℝ))) = 2 / (h : ℝ) := by
          push_cast; field_simp [hh_pos.ne']; ring
        have he2 : (-1 : ℝ) * (1 / (2 * (h : ℝ))) = ((1 : ℕ) - 2 : ℝ) / (2 * (h : ℝ)) := by
          simp only [Nat.cast_one]; field_simp [hh_pos.ne']; ring
        rw [he1, he2] at hr
        simpa [mul_comm] using hr
      · have hd2_r : (0 : ℝ) ≤ (d : ℝ) - 2 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          linarith
        exact one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow ht_ge1 (div_nonneg hd2_r (by positivity)))
          (Real.one_le_rpow htf_ge1 (by positivity))
    have hpre : 1 ≤ (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) * (1 + ε) :=
      one_le_mul_of_one_le_of_one_le hpid_ge1 h1ε
    calc (1 : ℝ) ≤ ((Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * (h : ℝ))) * (1 + ε)) *
          ((t : ℝ) ^ (((d : ℝ) - 2) / (2 * (h : ℝ))) * (t.factorial : ℝ) ^ (2 / (h : ℝ))) :=
        one_le_mul_of_one_le_of_one_le hpre htail
      _ = _ := by ring

/-- Strict improvement of Equation (11) over Equation (9): whenever
`16 * π * d < (h + 1) / 2` (and `1 ≤ d`, `2 ≤ h`), `boxBhLargeLeadFactor` at `boxBhLargeEps h`
is strictly smaller than `boxBhLeadFactor d h`. -/
theorem boxBhLargeLeadFactor_lt_boxBhLeadFactor {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h)
    (hlt : (16 : ℝ) * Real.pi * (d : ℝ) < (((h + 1) / 2 : ℕ) : ℝ)) :
    boxBhLargeLeadFactor d h (boxBhLargeEps h) < boxBhLeadFactor d h := by
  set t : ℕ := (h + 1) / 2
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hpi : 0 < Real.pi := by linarith [Real.two_le_pi]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_half : 0 < (d : ℝ) / 2 := by positivity
  have h4_le : (4 : ℝ) ≤ (16 : ℝ) ^ ((d : ℝ) / 2) := by
    have h4eq : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hle : (1 / 2 : ℝ) ≤ (d : ℝ) / 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact h4eq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have h16_lt : (4 : ℝ) * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) < (t : ℝ) ^ ((d : ℝ) / 2) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hlt hd_half
    rw [show (16 : ℝ) * Real.pi * (d : ℝ) = 16 * (Real.pi * (d : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)] at hpow
    exact (mul_le_mul_of_nonneg_right h4_le (by positivity)).trans_lt hpow
  have hroot := Real.rpow_lt_rpow (by positivity) h16_lt (by positivity : 0 < 1 / (h : ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul ht_pos.le, show ((d : ℝ) / 2) * (1 / (h : ℝ)) = (d : ℝ) / (2 * (h : ℝ)) by
      ring, ← one_add_boxBhLargeEps h] at hroot
  have htf_pos : 0 < (t.factorial : ℝ) ^ (2 / (h : ℝ)) := by positivity
  rw [boxBhLargeLeadFactor_def, boxBhLeadFactor_def]
  split_ifs
  · have hmul := mul_lt_mul_of_pos_right hroot (mul_pos (by positivity : 0 < (t : ℝ) ^
        ((d : ℝ) / (2 * (h : ℝ)))) htf_pos)
    have hrhs_eq : (t : ℝ) ^ ((d : ℝ) / (2 * (h : ℝ))) *
        ((t : ℝ) ^ ((d : ℝ) / (2 * (h : ℝ))) * (t.factorial : ℝ) ^ (2 / (h : ℝ))) =
        (t.factorial : ℝ) ^ (2 / (h : ℝ)) * (t : ℝ) ^ ((d : ℝ) / (h : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add ht_pos,
        show (d : ℝ) / (2 * (h : ℝ)) + (d : ℝ) / (2 * (h : ℝ)) = (d : ℝ) / (h : ℝ) by ring,
        mul_comm]
    linarith [hmul, hrhs_eq]
  · have hmul := mul_lt_mul_of_pos_right hroot (mul_pos (by positivity : 0 < (t : ℝ) ^
        (((d : ℝ) - 2) / (2 * (h : ℝ)))) htf_pos)
    have hrhs_eq : (t : ℝ) ^ ((d : ℝ) / (2 * (h : ℝ))) *
        ((t : ℝ) ^ (((d : ℝ) - 2) / (2 * (h : ℝ))) * (t.factorial : ℝ) ^ (2 / (h : ℝ))) =
        (t.factorial : ℝ) ^ (2 / (h : ℝ)) * (t : ℝ) ^ (((d : ℝ) - 1) / (h : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add ht_pos,
        show (d : ℝ) / (2 * (h : ℝ)) + ((d : ℝ) - 2) / (2 * (h : ℝ)) =
          ((d : ℝ) - 1) / (h : ℝ) by field_simp [hh_pos.ne']; ring,
        mul_comm]
    linarith [hmul, hrhs_eq]

/-- For every fixed dimension `d ≥ 1`, Equation (11) strictly improves on Equation (9)
for all sufficiently large `h`. -/
theorem eventually_boxBhLargeLeadFactor_lt {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ h in atTop, boxBhLargeLeadFactor d h (boxBhLargeEps h) < boxBhLeadFactor d h := by
  rw [eventually_atTop]
  refine ⟨2 * Nat.ceil ((16 : ℝ) * Real.pi * (d : ℝ)) + 2, fun h hh ↦ ?_⟩
  have hlt : (16 : ℝ) * Real.pi * (d : ℝ) < (((h + 1) / 2 : ℕ) : ℝ) := by
    have h1 : (16 : ℝ) * Real.pi * (d : ℝ) ≤ (Nat.ceil ((16 : ℝ) * Real.pi * (d : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((16 : ℝ) * Real.pi * (d : ℝ)) : ℝ) + 1 ≤ (((h + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((16 : ℝ) * Real.pi * (d : ℝ)) + 1 ≤ (h + 1) / 2)
    linarith
  exact boxBhLargeLeadFactor_lt_boxBhLeadFactor hd (by omega) hlt

end LargeHParameters

/-! ### 2. Chebyshev-Cube Variance Argument and Proof of Equation (11) -/

section LargeHProof

private lemma inv_one_sub_sq_le' {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 / (1 - δ) ^ 2 ≤ 1 + 8 * δ := by
  rw [div_le_iff₀ (by nlinarith : 0 < (1 - δ) ^ 2)]
  nlinarith [mul_nonneg h0 (by nlinarith [sq_nonneg δ] : 0 ≤ 6 - 15 * δ + 8 * δ ^ 2)]

private lemma one_add_two_mul_pow_le_sub {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    ∀ k : ℕ, (1 + 2 * M) ^ k ≤ 1 + ((3 : ℝ) ^ k - 1) * M
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_two_mul_pow_le_sub hM0 hM1 k
    have hk : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hMM : M ^ 2 ≤ M := by nlinarith
    have h1 : (1 + ((3 : ℝ) ^ k - 1) * M) * (1 + 2 * M) ≤ 1 + ((3 : ℝ) ^ (k + 1) - 1) * M := by
      calc (1 + ((3 : ℝ) ^ k - 1) * M) * (1 + 2 * M)
          = 1 + ((3 : ℝ) ^ k + 1) * M + 2 * ((3 : ℝ) ^ k - 1) * M ^ 2 := by ring
        _ ≤ 1 + ((3 : ℝ) ^ k + 1) * M + 2 * ((3 : ℝ) ^ k - 1) * M := by
            gcongr
        _ = 1 + (3 * (3 : ℝ) ^ k - 1) * M := by ring
        _ = 1 + ((3 : ℝ) ^ (k + 1) - 1) * M := by rw [pow_succ']
    calc (1 + 2 * M) ^ (k + 1) = (1 + 2 * M) ^ k * (1 + 2 * M) := pow_succ _ k
      _ ≤ (1 + ((3 : ℝ) ^ k - 1) * M) * (1 + 2 * M) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + ((3 : ℝ) ^ (k + 1) - 1) * M := h1

private lemma one_add_two_mul_pow_le {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (k : ℕ) :
    (1 + 2 * M) ^ k ≤ 1 + (3 : ℝ) ^ k * M := by
  linarith [one_add_two_mul_pow_le_sub hM0 hM1 k]

private lemma one_add_mul_one_add_le' {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) : (1 + a * M) * (1 + b * M) ≤ 1 + (a + b + a * b) * M := by
  have hMM : a * b * (M * M) ≤ a * b * (M * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1 hM0) (mul_nonneg ha hb)
  calc (1 + a * M) * (1 + b * M) = 1 + (a + b) * M + a * b * (M * M) := by ring
    _ ≤ 1 + (a + b) * M + a * b * (M * 1) := by linarith
    _ = 1 + (a + b + a * b) * M := by ring

private lemma rpow_le_lead_mul_one_add' {h : ℕ} (hh1 : 1 ≤ h) {A L N F C M : ℝ}
    (hA0 : 0 ≤ A) (hL : 0 ≤ L) (hN : 0 ≤ N) (hF : 0 ≤ F) (hCM : 0 ≤ C * M)
    (hlead : L ^ (1 / (h : ℝ)) = F) (hpow : A ^ h ≤ (L * N) * (1 + C * M)) :
    A ≤ F * N ^ (1 / (h : ℝ)) * (1 + C * M) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hrhs : (A ^ (h : ℝ)) ^ (1 / (h : ℝ)) ≤ ((L * N) * (1 + C * M)) ^ (1 / (h : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hpow) (by positivity)
  have hlhs : (A ^ (h : ℝ)) ^ (1 / (h : ℝ)) = A := by
    rw [← Real.rpow_mul hA0, mul_one_div_cancel hh_pos.ne', Real.rpow_one]
  have h1CM : (1 + C * M) ^ (1 / (h : ℝ)) ≤ 1 + C * M := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + C * M)
      (div_le_one_of_le₀ (by exact_mod_cast hh1 : (1 : ℝ) ≤ (h : ℝ)) (by positivity))
  rw [hlhs, Real.mul_rpow (mul_nonneg hL hN) (by linarith), Real.mul_rpow hL hN, hlead] at hrhs
  exact hrhs.trans (mul_le_mul_of_nonneg_left h1CM (mul_nonneg hF (Real.rpow_nonneg hN _)))

private lemma card_filter_mem_powersetCard {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ℕ}
    (ht : 1 ≤ t) {a : ι} (ha : a ∈ s) :
    #((s.powersetCard t).filter fun U ↦ a ∈ U) = (#s - 1).choose (t - 1) := by
  have hbij : #((s.powersetCard t).filter fun U ↦ a ∈ U) =
      #((s.erase a).powersetCard (t - 1)) := by
    refine Finset.card_nbij' (fun U ↦ U.erase a) (fun V ↦ insert a V) (fun U hU ↦ ?_)
      (fun V hV ↦ ?_) (fun U hU ↦ ?_) (fun V hV ↦ ?_)
    · simp only [mem_coe, mem_filter, mem_powersetCard] at hU ⊢
      exact ⟨Finset.erase_subset_erase a hU.1.1, by rw [Finset.card_erase_of_mem hU.2, hU.1.2]⟩
    · simp only [mem_coe, mem_powersetCard, mem_filter] at hV ⊢
      have haV : a ∉ V := fun hav ↦ (Finset.notMem_erase a s) (hV.1 hav)
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨ha, hV.1.trans (Finset.erase_subset a s)⟩, ?_⟩,
        Finset.mem_insert_self a V⟩
      rw [Finset.card_insert_of_notMem haV, hV.2]; omega
    · simp only [mem_coe, mem_filter] at hU
      exact Finset.insert_erase hU.2
    · simp only [mem_coe, mem_powersetCard] at hV
      exact Finset.erase_insert (fun hav ↦ (Finset.notMem_erase a s) (hV.1 hav))
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]

private lemma card_filter_pair_mem_powersetCard {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ℕ}
    (ht : 2 ≤ t) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    #((s.powersetCard t).filter fun U ↦ a ∈ U ∧ b ∈ U) = (#s - 2).choose (t - 2) := by
  have hbij : #((s.powersetCard t).filter fun U ↦ a ∈ U ∧ b ∈ U) =
      #(((s.erase a).erase b).powersetCard (t - 2)) := by
    refine Finset.card_nbij' (fun U ↦ (U.erase a).erase b) (fun V ↦ insert a (insert b V))
      (fun U hU ↦ ?_) (fun V hV ↦ ?_) (fun U hU ↦ ?_) (fun V hV ↦ ?_)
    · simp only [mem_coe, mem_filter, mem_powersetCard] at hU ⊢
      have hb_erase : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hU.2.2⟩
      refine ⟨Finset.erase_subset_erase b (Finset.erase_subset_erase a hU.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem hU.2.1, hU.1.2]
      omega
    · simp only [mem_coe, mem_powersetCard, mem_filter] at hV ⊢
      have haV : a ∉ V := fun hav ↦
        (Finset.notMem_erase a s) ((Finset.erase_subset b _) (hV.1 hav))
      have hbV : b ∉ V := fun hbv ↦ (Finset.notMem_erase b _) (hV.1 hbv)
      have ha_ins : a ∉ insert b V := fun h ↦
        (Finset.mem_insert.mp h).elim (fun heq ↦ hab heq) haV
      have hsub : insert a (insert b V) ⊆ s :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
          ⟨hb, hV.1.trans ((Finset.erase_subset b _).trans (Finset.erase_subset a s))⟩⟩
      refine ⟨⟨hsub, ?_⟩, Finset.mem_insert_self a _, Finset.mem_insert_of_mem
        (Finset.mem_insert_self b _)⟩
      rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbV, hV.2]; omega
    · simp only [mem_coe, mem_filter] at hU
      have hb_erase : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hU.2.2⟩
      dsimp only
      rw [Finset.insert_erase hb_erase, Finset.insert_erase hU.2.1]
    · simp only [mem_coe, mem_powersetCard] at hV
      have haV : a ∉ V := fun hav ↦
        (Finset.notMem_erase a s) ((Finset.erase_subset b _) (hV.1 hav))
      have hbV : b ∉ V := fun hbv ↦ (Finset.notMem_erase b _) (hV.1 hbv)
      have ha_ins : a ∉ insert b V := fun h ↦
        (Finset.mem_insert.mp h).elim (fun heq ↦ hab heq) haV
      dsimp only
      rw [Finset.erase_insert ha_ins, Finset.erase_insert hbV]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]
  rfl

private lemma sum_powersetCard_sq_le_of_sum_zero {ι : Type*} (s : Finset ι)
    {t : ℕ} (ht : 1 ≤ t) (y : ι → ℝ) (hy : ∑ a ∈ s, y a = 0) :
    ∑ U ∈ s.powersetCard t, (∑ a ∈ U, y a) ^ 2 ≤
      (((#s - 1).choose (t - 1) : ℕ) : ℝ) * ∑ a ∈ s, y a ^ 2 := by
  classical
  let P₂ := (s ×ˢ s).filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hexpand : ∀ U ∈ s.powersetCard t,
      (∑ a ∈ U, y a) ^ 2 = (∑ a ∈ s, if a ∈ U then y a ^ 2 else 0) +
        ∑ p ∈ P₂, if p.1 ∈ U ∧ p.2 ∈ U then y p.1 * y p.2 else 0 := by
    intro U hU
    have hUs : U ⊆ s := (Finset.mem_powersetCard.mp hU).1
    have hdiag : ∑ p ∈ (U ×ˢ U).filter (fun p : ι × ι ↦ p.1 = p.2), y p.1 * y p.2 =
        ∑ a ∈ U, y a ^ 2 := by
      refine Finset.sum_nbij' (fun p ↦ p.1) (fun a ↦ (a, a)) (fun p hp ↦ ?_) (fun a ha ↦ ?_)
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl) fun p hp ↦ ?_
      · simp only [mem_filter, mem_product] at hp; exact hp.1.1
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩
      · simp only [mem_filter] at hp; exact Prod.ext rfl hp.2
      · simp only [mem_filter] at hp; rw [hp.2, sq]
    have hoff : ∑ p ∈ (U ×ˢ U).filter (fun p : ι × ι ↦ p.1 ≠ p.2), y p.1 * y p.2 =
        ∑ p ∈ P₂, if p.1 ∈ U ∧ p.2 ∈ U then y p.1 * y p.2 else 0 := by
      rw [← Finset.sum_filter (s := P₂)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [P₂, mem_filter, mem_product]; tauto
    have hsplit : (∑ a ∈ U, y a) ^ 2 =
        (∑ p ∈ (U ×ˢ U).filter (fun p : ι × ι ↦ p.1 = p.2), y p.1 * y p.2) +
          ∑ p ∈ (U ×ˢ U).filter (fun p : ι × ι ↦ p.1 ≠ p.2), y p.1 * y p.2 := by
      rw [sq, Finset.sum_mul_sum,
        ← Finset.sum_product (s := U) (t := U) (f := fun p : ι × ι ↦ y p.1 * y p.2),
        ← Finset.sum_filter_add_sum_filter_not (U ×ˢ U) (fun p : ι × ι ↦ p.1 = p.2)]
    rw [hsplit, hdiag, hoff, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hUs]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
  have hdiag_sum :
      (∑ U ∈ s.powersetCard t, ∑ a ∈ s, if a ∈ U then y a ^ 2 else 0) =
        (((#s - 1).choose (t - 1) : ℕ) : ℝ) * ∑ a ∈ s, y a ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_filter (s := s.powersetCard t), Finset.sum_const, nsmul_eq_mul,
      card_filter_mem_powersetCard ht ha]
  have hoff_sum :
      (∑ U ∈ s.powersetCard t, ∑ p ∈ P₂, if p.1 ∈ U ∧ p.2 ∈ U then y p.1 * y p.2 else 0) ≤ 0 := by
    rw [Finset.sum_comm]
    have hP₂_sum : ∑ p ∈ P₂, y p.1 * y p.2 = -∑ a ∈ s, y a ^ 2 := by
      have hsq0 : ∑ p ∈ s ×ˢ s, y p.1 * y p.2 = 0 := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum, hy, zero_mul]
      have hdiag_s : ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 = p.2), y p.1 * y p.2 =
          ∑ a ∈ s, y a ^ 2 := by
        refine Finset.sum_nbij' (fun p ↦ p.1) (fun a ↦ (a, a)) (fun p hp ↦ ?_) (fun a ha ↦ ?_)
          (fun p hp ↦ ?_) (fun _ _ ↦ rfl) fun p hp ↦ ?_
        · simp only [mem_filter, mem_product] at hp; exact hp.1.1
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩
        · simp only [mem_filter] at hp; exact Prod.ext rfl hp.2
        · simp only [mem_filter] at hp; rw [hp.2, sq]
      rw [← Finset.sum_filter_add_sum_filter_not (s ×ˢ s)
        (fun p : ι × ι ↦ p.1 = p.2), hdiag_s] at hsq0
      change (∑ a ∈ s, y a ^ 2) + ∑ p ∈ P₂, y p.1 * y p.2 = 0 at hsq0
      linarith
    rcases eq_or_lt_of_le ht with rfl | ht2
    · refine Finset.sum_nonpos fun p hp ↦ ?_
      have hcard0 : ((s.powersetCard 1).filter fun U ↦ p.1 ∈ U ∧ p.2 ∈ U) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro U hU hmem
        have h1 : #U = 1 := (Finset.mem_powersetCard.mp hU).2
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hle : ({p.1, p.2} : Finset ι).card ≤ #U :=
          Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hmem.1, Finset.singleton_subset_iff.mpr hmem.2⟩)
        rw [Finset.card_pair hne, h1] at hle; omega
      rw [← Finset.sum_filter, hcard0, Finset.sum_empty]
    · have hconst : ∑ p ∈ P₂, ∑ U ∈ s.powersetCard t,
          (if p.1 ∈ U ∧ p.2 ∈ U then y p.1 * y p.2 else 0) =
          (((#s - 2).choose (t - 2) : ℕ) : ℝ) * ∑ p ∈ P₂, y p.1 * y p.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := Finset.mem_filter.mp hp; have hp_s := Finset.mem_product.mp hp'.1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_pair_mem_powersetCard ht2 hp_s.1 hp_s.2 hp'.2]
      rw [hconst, hP₂_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

private lemma sum_sub_mean_sq_le_card_mul_sq_div_four {d n : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : A ⊆ intBox (fun _ : Fin d ↦ n)) (j : Fin d) :
    let μ : ℝ := (∑ a ∈ A, (a j : ℝ)) / (#A : ℝ)
    ∑ a ∈ A, ((a j : ℝ) - μ) ^ 2 ≤ (#A : ℝ) * (n : ℝ) ^ 2 / 4 := by
  intro μ
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hAne.card_pos
    have hmean0 : ∑ a ∈ A, ((a j : ℝ) - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ]; field_simp [hApos.ne']; ring
    let c : ℝ := ((n : ℝ) + 1) / 2
    have hshift : ∑ a ∈ A, ((a j : ℝ) - c) ^ 2 =
        (∑ a ∈ A, ((a j : ℝ) - μ) ^ 2) + (#A : ℝ) * (μ - c) ^ 2 := by
      have hid : ∀ a ∈ A, ((a j : ℝ) - c) ^ 2 =
          ((a j : ℝ) - μ) ^ 2 + 2 * (μ - c) * ((a j : ℝ) - μ) + (μ - c) ^ 2 := fun a _ ↦ by ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hmean0, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hpt : ∑ a ∈ A, ((a j : ℝ) - c) ^ 2 ≤ (#A : ℝ) * (n : ℝ) ^ 2 / 4 := by
      have hterm : ∀ a ∈ A, ((a j : ℝ) - c) ^ 2 ≤ (n : ℝ) ^ 2 / 4 := fun a ha ↦ by
        have haj := mem_intBox.mp (hA ha) j
        have h1 : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast haj.1
        have h2 : (a j : ℝ) ≤ (n : ℝ) := by exact_mod_cast haj.2
        have hlo : -((n : ℝ) / 2) ≤ (a j : ℝ) - c := by dsimp [c]; linarith
        have hhi : (a j : ℝ) - c ≤ (n : ℝ) / 2 := by dsimp [c]; linarith
        nlinarith [sq_le_sq' hlo hhi]
      exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    nlinarith [sq_nonneg (μ - c), hApos]

private lemma sum_restrictedSumset_dist_sq_le {d h : ℕ} (t : ℕ+) {n : ℕ} (hth : (t : ℕ) ≤ h)
    {A : Finset (Fin d → ℤ)} (hA_sub : A ⊆ intBox (fun _ : Fin d ↦ n))
    (hA_bh : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) h 1) (htA : (t : ℕ) ≤ #A) :
    let μ : Fin d → ℝ := fun j ↦ (∑ a ∈ A, (a j : ℝ)) / (#A : ℝ)
    ∑ x ∈ A.restrictedSumset t, ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤
      (#(A.restrictedSumset t) : ℝ) * ((d : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 / 4) := by
  intro μ
  have ht1 : 1 ≤ (t : ℕ) := t.pos
  have hAne : A.Nonempty := Finset.card_pos.mp (ht1.trans htA)
  have hA1 : 1 ≤ #A := hAne.card_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA1
  have hchoose_id : ((#A - 1).choose ((t : ℕ) - 1) : ℝ) =
      (t : ℝ) * ((#A).choose (t : ℕ) : ℝ) / (#A : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (#A - 1) ((t : ℕ) - 1)
    rw [Nat.sub_add_cancel hA1, Nat.sub_add_cancel ht1] at hnat
    have hcast : (#A : ℝ) * ((#A - 1).choose ((t : ℕ) - 1) : ℝ) =
        ((#A).choose (t : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast hnat
    field_simp [hApos.ne']; linarith
  have hcardD : (#(A.restrictedSumset t) : ℝ) = ((#A).choose (t : ℕ) : ℝ) := by
    exact_mod_cast card_restrictedSumset_of_isAddSidonOfOrder hth hA_bh
  have hinj := injOn_sum_powersetCard_of_isAddSidonOfOrder (t := (t : ℕ)) hth hA_bh
  have hcoord : ∀ j : Fin d,
      ∑ x ∈ A.restrictedSumset t, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤
        (#(A.restrictedSumset t) : ℝ) * ((t : ℝ) * (n : ℝ) ^ 2 / 4) := fun j ↦ by
    have hsum_img : ∑ x ∈ A.restrictedSumset t, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 =
        ∑ U ∈ A.powersetCard (t : ℕ), (∑ a ∈ U, ((a j : ℝ) - μ j)) ^ 2 := by
      rw [Finset.restrictedSumset_eq_image_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hUc : #U = (t : ℕ) := (Finset.mem_powersetCard.mp hU).2
      rw [Finset.sum_apply, Int.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, hUc,
        nsmul_eq_mul]
    have hmean0 : ∑ a ∈ A, ((a j : ℝ) - μ j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ]; field_simp [hApos.ne']; ring
    have h1 := sum_powersetCard_sq_le_of_sum_zero A ht1 (fun a ↦ (a j : ℝ) - μ j) hmean0
    have h2 := sum_sub_mean_sq_le_card_mul_sq_div_four hA_sub j
    have h3 : (((#A - 1).choose ((t : ℕ) - 1) : ℕ) : ℝ) * ∑ a ∈ A, ((a j : ℝ) - μ j) ^ 2 ≤
        (((#A - 1).choose ((t : ℕ) - 1) : ℕ) : ℝ) * ((#A : ℝ) * (n : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have h4 : (((#A - 1).choose ((t : ℕ) - 1) : ℕ) : ℝ) * ((#A : ℝ) * (n : ℝ) ^ 2 / 4) =
        (#(A.restrictedSumset t) : ℝ) * ((t : ℝ) * (n : ℝ) ^ 2 / 4) := by
      rw [hchoose_id, hcardD]; field_simp [hApos.ne']
    linarith [hsum_img, h1, h3, h4]
  rw [Finset.sum_comm]
  calc ∑ j : Fin d, ∑ x ∈ A.restrictedSumset t, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2
      ≤ ∑ _j : Fin d, (#(A.restrictedSumset t) : ℝ) * ((t : ℝ) * (n : ℝ) ^ 2 / 4) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (#(A.restrictedSumset t) : ℝ) * ((d : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma card_sumset_add_largeBox_le {d h n : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (t : ℕ+) {S' : Finset (Fin d → ℤ)} {μ : Fin d → ℝ}
    (hS' : ∀ x ∈ S',
      ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤ (d : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 / 2) :
    let M : ℝ := (n : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))
    let R : ℝ := Real.sqrt ((d : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 / 2)
    let r : ℕ := Nat.floor (2 * R * M)
    let B := zeroBox (fun _ : Fin d ↦ r + 1)
    (#(S' + B) : ℝ) ≤ (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ d *
      (1 + (3 : ℝ) ^ d * M) := by
  intro M R r B
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h2R_eq : 2 * R = Real.sqrt (2 * (d : ℝ) * (t : ℝ)) * (n : ℝ) := by
    have hsq : (2 * R) ^ 2 = (Real.sqrt (2 * (d : ℝ) * (t : ℝ)) * (n : ℝ)) ^ 2 := by
      dsimp only [R]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have h2R_pow : (2 * R) ^ d = (2 * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ d := by
    rw [h2R_eq, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  rcases S'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Finset.empty_add]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · let L : Fin d → ℤ := fun j ↦ Int.ceil ((t : ℝ) * μ j - R)
    let U : Fin d → ℤ := fun j ↦ Int.floor ((t : ℝ) * μ j + R)
    have hbound : ∀ x ∈ S', ∀ j : Fin d, L j ≤ x j ∧ x j ≤ U j := by
      intro x hx j
      have hj_sq : ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg ((x k : ℝ) - (t : ℝ) * μ k))
          (mem_univ j)).trans (hS' x hx)
      have hdiff_abs : |((x j : ℝ) - (t : ℝ) * μ j)| ≤ R :=
        (sq_le_sq.mp hj_sq).trans_eq (abs_of_nonneg hR0)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_abs
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    have hsub : S' + B ⊆ Fintype.piFinset fun j ↦ Finset.Icc (L j) (U j + (r : ℤ)) := by
      intro w hw
      obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hw
      rw [Fintype.mem_piFinset]; intro j
      have hxj := hbound x hx j; have hbj := mem_zeroBox.mp hb j
      rw [Finset.mem_Icc, Pi.add_apply]; omega
    have hLU_le : ∀ j, L j ≤ U j := fun j ↦ (hbound x₀ hx₀ j).1.trans (hbound x₀ hx₀ j).2
    have h1_le_2RM : 1 ≤ 2 * R * M := by
      have h2dt1 : (1 : ℝ) ≤ 2 * (d : ℝ) * (t : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast t.pos
        nlinarith
      have hsqrt1 : 1 ≤ Real.sqrt (2 * (d : ℝ) * (t : ℝ)) := by
        simpa using Real.sqrt_le_sqrt h2dt1
      have hn_le_2R : (n : ℝ) ≤ 2 * R := by
        rw [h2R_eq]; exact le_mul_of_one_le_left (by positivity) hsqrt1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : (-1 : ℝ) ≤ -(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)) := by
        rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
        have hd1 : (0 : ℝ) ≤ (d : ℝ) := by positivity
        have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        nlinarith
      have hinvn : 1 / (n : ℝ) ≤ M := by
        rw [one_div, ← Real.rpow_neg_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
      calc (1 : ℝ) = (n : ℝ) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
        _ ≤ 2 * R * M := mul_le_mul hn_le_2R hinvn (by positivity) (by positivity)
    have hcoord_le : ∀ j : Fin d,
        (#(Finset.Icc (L j) (U j + (r : ℤ))) : ℝ) ≤ 2 * R * (1 + 2 * M) := fun j ↦ by
      have hle_sum : L j ≤ U j + (r : ℤ) + 1 := by have := hLU_le j; omega
      have hcast : (#(Finset.Icc (L j) (U j + (r : ℤ))) : ℝ) =
          (U j : ℝ) - (L j : ℝ) + (r : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnat : ((Int.toNat (U j + (r : ℤ) + 1 - L j) : ℤ) : ℝ) =
            ((U j + (r : ℤ) + 1 - L j : ℤ) : ℝ) := by
          congr 1; exact Int.toNat_of_nonneg (by omega)
        push_cast at hnat ⊢; linarith
      have hUr : (U j : ℝ) ≤ (t : ℝ) * μ j + R := Int.floor_le _
      have hLr : (t : ℝ) * μ j - R ≤ (L j : ℝ) := Int.le_ceil _
      have hr_le : (r : ℝ) ≤ 2 * R * M := Nat.floor_le (by positivity)
      linarith
    have hcard_prod : (#(S' + B) : ℝ) ≤ (2 * R * (1 + 2 * M)) ^ d := by
      have h1 : (#(S' + B) : ℝ) ≤ ∏ j : Fin d, (#(Finset.Icc (L j) (U j + (r : ℤ))) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset _)
      have h2 : (∏ j : Fin d, (#(Finset.Icc (L j) (U j + (r : ℤ))) : ℝ)) ≤
          ∏ _j : Fin d, (2 * R * (1 + 2 * M)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ hcoord_le j
      simpa using h1.trans h2
    have h2pi : (2 * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) ≤
        (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.two_le_pi (by positivity))
        (by positivity)
    calc (#(S' + B) : ℝ) ≤ (2 * R) ^ d * (1 + 2 * M) ^ d := by
          simpa [mul_pow] using hcard_prod
      _ ≤ ((Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ d) *
            (1 + (3 : ℝ) ^ d * M) :=
          mul_le_mul (h2R_pow ▸ mul_le_mul_of_nonneg_right h2pi (by positivity))
            (one_add_two_mul_pow_le hM0 hM1 d) (by positivity) (by positivity)
      _ = _ := by ring

private lemma card_pow_pred_div_largeBox_le {d h n : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (t : ℕ+) {A : Finset (Fin d → ℤ)} (hA : A ⊆ intBox (fun _ : Fin d ↦ n))
    (hAbh : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) h 1) :
    let M : ℝ := (n : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))
    let R : ℝ := Real.sqrt ((d : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 / 2)
    let r : ℕ := Nat.floor (2 * R * M)
    let B := zeroBox (fun _ : Fin d ↦ r + 1)
    (#A : ℝ) ^ (h - 1) / (#B : ℝ) ≤
      (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) * M := by
  intro M R r B
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2R_eq : 2 * R = Real.sqrt (2 * (d : ℝ) * (t : ℝ)) * (n : ℝ) := by
    have hsq : (2 * R) ^ 2 = (Real.sqrt (2 * (d : ℝ) * (t : ℝ)) * (n : ℝ)) ^ 2 := by
      dsimp only [R]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have h2R_ge_n : (n : ℝ) ≤ 2 * R := by
    have h2dt1 : (1 : ℝ) ≤ 2 * (d : ℝ) * (t : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast t.pos
      nlinarith
    have hsqrt1 : 1 ≤ Real.sqrt (2 * (d : ℝ) * (t : ℝ)) := by simpa using Real.sqrt_le_sqrt h2dt1
    rw [h2R_eq]; exact le_mul_of_one_le_left (by positivity) hsqrt1
  have hB_ge : (n : ℝ) ^ d * M ^ d ≤ (#B : ℝ) := by
    have h1 : (n : ℝ) * M ≤ (r : ℝ) + 1 :=
      (mul_le_mul_of_nonneg_right h2R_ge_n (by positivity)).trans (Nat.lt_floor_add_one _).le
    have hpow := pow_le_pow_left₀ (by positivity) h1 d
    have hB_eq : (#B : ℝ) = ((r : ℝ) + 1) ^ d := by simp [B, card_zeroBox]
    rw [mul_pow, ← hB_eq] at hpow
    exact hpow
  have hpow_real : ((#A : ℝ) ^ (h - 1)) ^ h ≤
      ((h.factorial * h ^ d : ℝ) * (n : ℝ) ^ d) ^ (h - 1) := by
    have h1 : (#A : ℝ) ^ h ≤ (h.factorial * h ^ d : ℝ) * (n : ℝ) ^ d := by
      have hn_prod : ∏ _j : Fin d, n = n ^ d := by simp
      have hm := maxBhCardBox_pow_le (d := d) (h := h) (n := fun _ ↦ n) hh1 (fun _ ↦ hn)
      rw [hn_prod] at hm
      exact_mod_cast (Nat.pow_le_pow_left (card_le_maxBhCardBox hA hAbh) h).trans hm
    have h2 := pow_le_pow_left₀ (by positivity) h1 (h - 1)
    rwa [← pow_mul, mul_comm h (h - 1), pow_mul] at h2
  have hA_pred : (#A : ℝ) ^ (h - 1) ≤ (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
      (n : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) := by
    have hpow_r : ((#A : ℝ) ^ (h - 1)) ^ (h : ℝ) ≤
        (((h.factorial * h ^ d : ℝ) * (n : ℝ) ^ d) ^ (h - 1 : ℕ)) ^ (1 : ℝ) := by
      simpa [Real.rpow_natCast] using hpow_real
    have hroot := Real.rpow_le_rpow (by positivity) hpow_r (by positivity : 0 ≤ 1 / (h : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hh_pos.ne', Real.rpow_one,
      Real.rpow_one, ← Real.rpow_natCast ((h.factorial * h ^ d : ℝ) * (n : ℝ) ^ d),
      ← Real.rpow_mul (by positivity), Nat.cast_sub hh1, Nat.cast_one, mul_one_div,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) d,
      ← Real.rpow_mul hn_pos.le] at hroot
    exact hroot
  have hdiv_eq : (n : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) / ((n : ℝ) ^ d * M ^ d) = M := by
    have hMd : M ^ d = (n : ℝ) ^ (-((d : ℝ) ^ 2) / ((h : ℝ) * ((d : ℝ) + 1))) := by
      dsimp only [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hMd, ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    dsimp only [M]; congr 1
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hh_pos.ne', hd1]; ring
  have hBM_pos : 0 < (n : ℝ) ^ d * M ^ d := by positivity
  calc (#A : ℝ) ^ (h - 1) / (#B : ℝ)
      ≤ ((h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
          (n : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)))) / ((n : ℝ) ^ d * M ^ d) :=
        div_le_div₀ (by positivity) hA_pred hBM_pos hB_ge
    _ = (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) * M := by
        rw [mul_div_assoc, hdiv_eq]

private lemma largeBox_tsum_mono {d : ℕ} {S' Y B : Finset (Fin d → ℤ)} (hS'Y : S' ⊆ Y) :
    (∑' z : Fin d → ℤ, (S'.diffRepCount z : ℝ) * (B.diffRepCount z : ℝ)) ≤
      ∑' z : Fin d → ℤ, (Y.diffRepCount z : ℝ) * (B.diffRepCount z : ℝ) :=
  (summable_diffRepCount_mul S' B).tsum_le_tsum
    (fun z ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (diffRepCount_le_of_subset hS'Y z)) (Nat.cast_nonneg _))
    (summable_diffRepCount_mul Y B)

private lemma largeBox_even_finish {d h t n : ℕ} (hh1 : 1 ≤ h) (ht1 : 1 ≤ t)
    (hh_eq : h = 2 * t) (hn_pos : 0 < (n : ℝ))
    {cardA cardS' cardB cardSB M δ K₁ c_t C_odd L : ℝ}
    (hcardA0 : 0 ≤ cardA) (hB_pos : 0 < cardB) (hSB0 : 0 ≤ cardSB)
    (hM0 : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hC_odd : 0 ≤ C_odd) (h1δ_pos : 0 < 1 - δ) (hL0 : 0 ≤ L)
    (hcard_S'_sq : cardA ^ (2 * t) * (1 - δ) ^ 2 ≤ 4 * (t.factorial : ℝ) ^ 2 * cardS' ^ 2)
    (hL3 : cardS' ^ 2 ≤ cardSB / cardB ^ 2 * (cardB ^ 2 + cardB * cardA ^ (2 * t - 1)))
    (hK_div : cardA ^ (h - 1) / cardB ≤ K₁ * M)
    (hsum_box : cardSB ≤ (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ d *
      (1 + (3 : ℝ) ^ d * M))
    (hinv_δ : 1 / (1 - δ) ^ 2 ≤ 1 + 8 * c_t * M)
    (hmul_3 : (1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M) ≤ 1 + C_odd * M)
    (hlead_eq : (4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ ((d : ℝ) / 2) *
      (t.factorial : ℝ) ^ 2) ^ (1 / (h : ℝ)) = L) :
    cardA ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C_odd * M) := by
  have hdiv_eq : cardSB / cardB ^ 2 * (cardB ^ 2 + cardB * cardA ^ (2 * t - 1)) =
      cardSB * (1 + cardA ^ (h - 1) / cardB) := by
    rw [hh_eq]; field_simp [hB_pos.ne']
  have hL34 : cardS' ^ 2 ≤ cardSB * (1 + (t : ℝ) * K₁ * M) := by
    have h1 : cardS' ^ 2 ≤ cardSB * (1 + K₁ * M) := by
      calc cardS' ^ 2
          ≤ cardSB / cardB ^ 2 * (cardB ^ 2 + cardB * cardA ^ (2 * t - 1)) := hL3
        _ = cardSB * (1 + cardA ^ (h - 1) / cardB) := hdiv_eq
        _ ≤ cardSB * (1 + K₁ * M) := mul_le_mul_of_nonneg_left (by linarith) hSB0
    have hK_le : K₁ ≤ (t : ℝ) * K₁ := le_mul_of_one_le_left hK₁ (by exact_mod_cast ht1)
    have h1KM : 1 + K₁ * M ≤ 1 + (t : ℝ) * K₁ * M := by
      linarith [mul_le_mul_of_nonneg_right hK_le hM0]
    exact h1.trans (mul_le_mul_of_nonneg_left h1KM hSB0)
  have hstep_div : cardA ^ h ≤
      (4 * (t.factorial : ℝ) ^ 2 * cardSB * (1 + (t : ℝ) * K₁ * M)) * (1 / (1 - δ) ^ 2) := by
    have hA2t : cardA ^ h = cardA ^ (2 * t) := by rw [hh_eq]
    rw [← hA2t, ← le_div_iff₀ (sq_pos_of_pos h1δ_pos)] at hcard_S'_sq
    calc cardA ^ h ≤ 4 * (t.factorial : ℝ) ^ 2 * cardS' ^ 2 / (1 - δ) ^ 2 := hcard_S'_sq
      _ ≤ 4 * (t.factorial : ℝ) ^ 2 * cardSB * (1 + (t : ℝ) * K₁ * M) * (1 / (1 - δ) ^ 2) := by
          rw [div_eq_mul_inv, ← one_div]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc 4 * (t.factorial : ℝ) ^ 2 * cardS' ^ 2
              ≤ 4 * (t.factorial : ℝ) ^ 2 * (cardSB * (1 + (t : ℝ) * K₁ * M)) :=
                mul_le_mul_of_nonneg_left hL34 (by positivity)
            _ = _ := by ring
  let L_pow : ℝ := 4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ ((d : ℝ) / 2) *
      (t.factorial : ℝ) ^ 2
  have hpi_split : (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) =
      (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hpow_h : cardA ^ h ≤ (L_pow * (n : ℝ) ^ d) * (1 + C_odd * M) := by
    have hbox_mul : 4 * (t.factorial : ℝ) ^ 2 * cardSB * (1 + (t : ℝ) * K₁ * M) ≤
        4 * (t.factorial : ℝ) ^ 2 * ((Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) *
          (n : ℝ) ^ d * (1 + (3 : ℝ) ^ d * M)) * (1 + (t : ℝ) * K₁ * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_box (by positivity))
        (by positivity)
    calc cardA ^ h
        ≤ (4 * (t.factorial : ℝ) ^ 2 * cardSB * (1 + (t : ℝ) * K₁ * M)) *
            (1 / (1 - δ) ^ 2) := hstep_div
      _ ≤ (4 * (t.factorial : ℝ) ^ 2 * ((Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) *
            (n : ℝ) ^ d * (1 + (3 : ℝ) ^ d * M)) * (1 + (t : ℝ) * K₁ * M)) *
            (1 + 8 * c_t * M) :=
          mul_le_mul hbox_mul hinv_δ (by positivity) (by positivity)
      _ = (L_pow * (n : ℝ) ^ d) *
            ((1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M)) := by
          dsimp only [L_pow]; rw [hpi_split]; ring
      _ ≤ (L_pow * (n : ℝ) ^ d) * (1 + C_odd * M) :=
          mul_le_mul_of_nonneg_left hmul_3 (by positivity)
  have hrpow := rpow_le_lead_mul_one_add' hh1 hcardA0 (by positivity) (by positivity) hL0
    (mul_nonneg hC_odd hM0) hlead_eq hpow_h
  have hnd : ((n : ℝ) ^ d) ^ (1 / (h : ℝ)) = (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_pos.le, mul_one_div]
  rwa [hnd] at hrpow

private lemma largeBox_odd_finish {d h t n : ℕ} (hh1 : 1 ≤ h) (ht1 : 1 ≤ t)
    (hh_eq : h = 2 * t - 1) (hn_pos : 0 < (n : ℝ))
    {cardA cardS' cardB cardSB M δ K₁ c_t C_odd L : ℝ}
    (hcardA_pos : 0 < cardA) (hB_pos : 0 < cardB) (hSB0 : 0 ≤ cardSB)
    (hM0 : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hC_odd : 0 ≤ C_odd) (h1δ_pos : 0 < 1 - δ) (hL0 : 0 ≤ L)
    (hcard_S'_sq : cardA ^ (2 * t) * (1 - δ) ^ 2 ≤ 4 * (t.factorial : ℝ) ^ 2 * cardS' ^ 2)
    (hL3 : cardS' ^ 2 ≤ cardSB / cardB ^ 2 * (cardA / (t : ℝ) * cardB ^ 2 +
      cardB * cardA ^ (2 * t - 1)))
    (hK_div : cardA ^ (h - 1) / cardB ≤ K₁ * M)
    (hsum_box : cardSB ≤ (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ d *
      (1 + (3 : ℝ) ^ d * M))
    (hinv_δ : 1 / (1 - δ) ^ 2 ≤ 1 + 8 * c_t * M)
    (hmul_3 : (1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M) ≤ 1 + C_odd * M)
    (hlead_eq : (4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ (((d : ℝ) - 2) / 2) *
      (t.factorial : ℝ) ^ 2) ^ (1 / (h : ℝ)) = L) :
    cardA ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C_odd * M) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hpow_2t1 : cardA ^ (2 * t - 1) = cardA * cardA ^ (h - 1) := by
    rw [(by omega : 2 * t - 1 = 1 + (h - 1)), pow_add, pow_one]
  have hdiv_eq : cardSB / cardB ^ 2 * (cardA / (t : ℝ) * cardB ^ 2 + cardB * cardA ^ (2 * t - 1)) =
      cardSB * (cardA / (t : ℝ)) * (1 + (t : ℝ) * (cardA ^ (h - 1) / cardB)) := by
    rw [hpow_2t1]; field_simp [hB_pos.ne', ht_pos.ne']
  have hL34 : cardS' ^ 2 ≤ cardSB * (cardA / (t : ℝ)) * (1 + (t : ℝ) * K₁ * M) := by
    calc cardS' ^ 2
        ≤ cardSB / cardB ^ 2 * (cardA / (t : ℝ) * cardB ^ 2 + cardB * cardA ^ (2 * t - 1)) := hL3
      _ = cardSB * (cardA / (t : ℝ)) * (1 + (t : ℝ) * (cardA ^ (h - 1) / cardB)) := hdiv_eq
      _ ≤ cardSB * (cardA / (t : ℝ)) * (1 + (t : ℝ) * K₁ * M) := by
          have h3 := mul_le_mul_of_nonneg_left hK_div ht_pos.le
          exact mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hSB0 (div_nonneg hcardA_pos.le ht_pos.le))
  have hstep1 : cardA ^ h * (cardA * (1 - δ) ^ 2) ≤
      cardA * (4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * cardSB * (1 + (t : ℝ) * K₁ * M)) := by
    calc cardA ^ h * (cardA * (1 - δ) ^ 2) = cardA ^ (2 * t) * (1 - δ) ^ 2 := by
          rw [← mul_assoc, ← pow_succ]; congr 2; omega
      _ ≤ 4 * (t.factorial : ℝ) ^ 2 * cardS' ^ 2 := hcard_S'_sq
      _ ≤ 4 * (t.factorial : ℝ) ^ 2 * (cardSB * (cardA / (t : ℝ)) *
            (1 + (t : ℝ) * K₁ * M)) := mul_le_mul_of_nonneg_left hL34 (by positivity)
      _ = cardA * (4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * cardSB * (1 + (t : ℝ) * K₁ * M)) := by
          ring
  have hstep2 : cardA ^ h ≤ (4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * cardSB *
      (1 + (t : ℝ) * K₁ * M)) * (1 / (1 - δ) ^ 2) := by
    have hden_pos : 0 < cardA * (1 - δ) ^ 2 := mul_pos hcardA_pos (sq_pos_of_pos h1δ_pos)
    refine ((le_div_iff₀ hden_pos).mpr hstep1).trans_eq ?_
    field_simp [hcardA_pos.ne', h1δ_pos.ne']
  let L_pow : ℝ := 4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ (((d : ℝ) - 2) / 2) *
      (t.factorial : ℝ) ^ 2
  have ht_div_eq : (t : ℝ) ^ ((d : ℝ) / 2) / (t : ℝ) = (t : ℝ) ^ (((d : ℝ) - 2) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (t : ℝ), ← Real.rpow_add ht_pos]; congr 1; ring
  have hpi_split : (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) =
      (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hpow_h : cardA ^ h ≤ (L_pow * (n : ℝ) ^ d) * (1 + C_odd * M) := by
    have hbox_mul : 4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * cardSB * (1 + (t : ℝ) * K₁ * M) ≤
        4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * ((Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) *
          (n : ℝ) ^ d * (1 + (3 : ℝ) ^ d * M)) * (1 + (t : ℝ) * K₁ * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_box (by positivity))
        (by positivity)
    calc cardA ^ h
        ≤ (4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * cardSB * (1 + (t : ℝ) * K₁ * M)) *
            (1 / (1 - δ) ^ 2) := hstep2
      _ ≤ (4 * (t.factorial : ℝ) ^ 2 / (t : ℝ) * ((Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) *
            (n : ℝ) ^ d * (1 + (3 : ℝ) ^ d * M)) * (1 + (t : ℝ) * K₁ * M)) *
            (1 + 8 * c_t * M) :=
          mul_le_mul hbox_mul hinv_δ (by positivity) (by positivity)
      _ = (4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * ((t : ℝ) ^ ((d : ℝ) / 2) / (t : ℝ)) *
            (t.factorial : ℝ) ^ 2 * (n : ℝ) ^ d) *
            ((1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M)) := by
          rw [hpi_split]; ring
      _ = (L_pow * (n : ℝ) ^ d) *
            ((1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M)) := by
          rw [ht_div_eq]
      _ ≤ (L_pow * (n : ℝ) ^ d) * (1 + C_odd * M) :=
          mul_le_mul_of_nonneg_left hmul_3 (by positivity)
  have hrpow := rpow_le_lead_mul_one_add' hh1 hcardA_pos.le (by positivity) (by positivity) hL0
    (mul_nonneg hC_odd hM0) hlead_eq hpow_h
  have hnd : ((n : ℝ) ^ d) ^ (1 / (h : ℝ)) = (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_pos.le, mul_one_div]
  rwa [hnd] at hrpow

private lemma maxBhCardBox_symm_le_rackhamSarka_large_aux {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (maxBhCardBox h (fun _ : Fin d ↦ n) : ℝ) ≤
        boxBhLargeLeadFactor d h (boxBhLargeEps h) * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
          C * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
  let t : ℕ := (h + 1) / 2
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have hth : t ≤ h := by dsimp [t]; omega
  let t' : ℕ+ := ⟨t, ht1⟩
  let K₁ : ℝ := (h.factorial * h ^ d : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ))
  let c_t : ℝ := ((t * (t - 1) : ℕ) : ℝ) / 2
  let C_mid : ℝ := (3 : ℝ) ^ d + (t : ℝ) * K₁ + (3 : ℝ) ^ d * ((t : ℝ) * K₁)
  let C_odd : ℝ := C_mid + 8 * c_t + C_mid * (8 * c_t)
  let L : ℝ := boxBhLargeLeadFactor d h (boxBhLargeEps h)
  let C : ℝ := max (2 * c_t) (L * C_odd)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hc_t : 0 ≤ c_t := by positivity
  have hC_mid : 0 ≤ C_mid := by positivity
  have hC_odd : 0 ≤ C_odd := by positivity
  have hL1 : 1 ≤ L := one_le_boxBhLargeLeadFactor hd hh (boxBhLargeEps_nonneg h)
  have hL0 : 0 ≤ L := by linarith
  have hC0 : 0 ≤ C := le_max_of_le_left (by positivity)
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_bh, hA_card⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardBox h (fun _ ↦ n)
  rw [← hA_card]
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  by_cases hA_le_lead : (#A : ℝ) ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ))
  · exact hA_le_lead.trans (le_add_of_nonneg_right (mul_nonneg hC0 (Real.rpow_nonneg hn_pos.le _)))
  · push Not at hA_le_lead
    by_cases hA_small : (#A : ℝ) ≤ 2 * c_t
    · have hpow_ge1 : 1 ≤ (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) :=
        Real.one_le_rpow hn1 (by positivity)
      have hC_ge : 2 * c_t ≤ C := le_max_left _ _
      calc (#A : ℝ) ≤ 2 * c_t := hA_small
        _ ≤ C * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by nlinarith
        _ ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
              C * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) :=
            le_add_of_nonneg_left (mul_nonneg (by linarith) (Real.rpow_nonneg hn_pos.le _))
    · push Not at hA_small
      have hA_gt_N : (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) < (#A : ℝ) :=
        (le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) hL1).trans_lt hA_le_lead
      have hA_pos : (0 : ℝ) < (#A : ℝ) := (Real.rpow_pos_of_pos hn_pos _).trans hA_gt_N
      have htA : t ≤ #A := by
        rcases eq_or_lt_of_le ht1 with ht_eq | ht2
        · have h1A : (1 : ℝ) < (#A : ℝ) :=
            (Real.one_le_rpow hn1 (by positivity)).trans_lt hA_gt_N
          have h1nat : 1 < #A := by exact_mod_cast h1A
          omega
        · have h2ct_ge : t ≤ 2 * (t * (t - 1) / 2) := by
            have hdiv : 2 ∣ t * (t - 1) := Nat.even_mul_pred_self t |>.two_dvd
            have hmul : t ≤ t * (t - 1) := Nat.le_mul_of_pos_right t (by omega)
            omega
          have hreal_gt : ((2 * (t * (t - 1) / 2) : ℕ) : ℝ) < (#A : ℝ) := by
            have hdiv : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self t |>.two_dvd)
            rw [hdiv]; dsimp only [c_t] at hA_small; linarith
          exact h2ct_ge.trans (Nat.cast_lt (α := ℝ).mp hreal_gt).le
      let M : ℝ := (n : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))
      have hM0 : 0 ≤ M := by positivity
      have hM1 : M ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have hN_err : (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) * M =
          (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
        dsimp only [M]; rw [← Real.rpow_add hn_pos]; congr 1
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hh_pos.ne', hd1]; ring
      let δ : ℝ := c_t / (#A : ℝ)
      have hδ0 : 0 ≤ δ := div_nonneg hc_t hA_pos.le
      have hδ_half : δ ≤ 1 / 2 := (div_le_iff₀ hA_pos).mpr (by linarith)
      have h1δ_pos : 0 < 1 - δ := by linarith
      have hcard_D : (#A : ℝ) ^ t * (1 - δ) ≤
          (t.factorial : ℝ) * (#(A.restrictedSumset t') : ℝ) := by
        have h1 := card_pow_sub_le_factorial_mul_card_restrictedSumset (t := t') (h := h)
          (by dsimp [t']; exact hth) hA_bh
        have hApow : (#A : ℝ) ^ t = (#A : ℝ) ^ (t - 1) * (#A : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
        have heq : (#A : ℝ) ^ t - c_t * (#A : ℝ) ^ (t - 1) = (#A : ℝ) ^ t * (1 - δ) := by
          rw [hApow]; simp only [δ]; field_simp [hA_pos.ne']
        dsimp only [c_t] at heq; dsimp only [t'] at h1 ⊢; rw [← heq]; exact h1
      let μ : Fin d → ℝ := fun j ↦ (∑ a ∈ A, (a j : ℝ)) / (#A : ℝ)
      let R2 : ℝ := (d : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 / 2
      have hR2_pos : 0 < R2 := by positivity
      let S' : Finset (Fin d → ℤ) :=
        (A.restrictedSumset t').filter fun x ↦ ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤ R2
      have hS'_sub : S' ⊆ A.restrictedSumset t' := Finset.filter_subset _ _
      have hmarkov : (#(A.restrictedSumset t') : ℝ) ≤ 2 * (#S' : ℝ) := by
        let S_bad := (A.restrictedSumset t').filter fun x ↦
          ¬ ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤ R2
        have hbad_sum : (#S_bad : ℝ) * R2 ≤
            ∑ x ∈ A.restrictedSumset t', ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 := by
          calc (#S_bad : ℝ) * R2 = ∑ _x ∈ S_bad, R2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ S_bad, ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 :=
                Finset.sum_le_sum fun x hx ↦
                  le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
            _ ≤ ∑ x ∈ A.restrictedSumset t', ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hvar := sum_restrictedSumset_dist_sq_le t' hth hA_sub hA_bh htA
        have hbad_le : (#S_bad : ℝ) * R2 ≤ (#(A.restrictedSumset t') : ℝ) * (R2 / 2) :=
          hbad_sum.trans (hvar.trans_eq (by simp only [R2, t', PNat.mk_coe]; ring))
        have hmul_le : 2 * (#S_bad : ℝ) * R2 ≤ (#(A.restrictedSumset t') : ℝ) * R2 := by
          linarith [hbad_le]
        have hbad_half : 2 * (#S_bad : ℝ) ≤ (#(A.restrictedSumset t') : ℝ) :=
          le_of_mul_le_mul_right hmul_le hR2_pos
        have hcard_split : #S' + #S_bad = #(A.restrictedSumset t') :=
          Finset.card_filter_add_card_filter_not (s := A.restrictedSumset t')
            fun x ↦ ∑ j : Fin d, ((x j : ℝ) - (t : ℝ) * μ j) ^ 2 ≤ R2
        have hsplit_r : (#S' : ℝ) + (#S_bad : ℝ) = (#(A.restrictedSumset t') : ℝ) := by
          exact_mod_cast hcard_split
        linarith
      have hcard_S'_sq : (#A : ℝ) ^ (2 * t) * (1 - δ) ^ 2 ≤
          4 * (t.factorial : ℝ) ^ 2 * (#S' : ℝ) ^ 2 := by
        have h1 : (#A : ℝ) ^ t * (1 - δ) ≤ 2 * (t.factorial : ℝ) * (#S' : ℝ) :=
          hcard_D.trans (by
            calc (t.factorial : ℝ) * (#(A.restrictedSumset t') : ℝ)
                ≤ (t.factorial : ℝ) * (2 * (#S' : ℝ)) :=
                  mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg _)
              _ = 2 * (t.factorial : ℝ) * (#S' : ℝ) := by ring)
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        simpa [mul_pow, ← pow_mul, Nat.mul_comm t 2, (by norm_num : (2 : ℝ) ^ 2 = 4)] using hsq
      let R : ℝ := Real.sqrt R2
      let r : ℕ := Nat.floor (2 * R * M)
      let B := zeroBox (fun _ : Fin d ↦ r + 1)
      have hB_ne : B.Nonempty := zeroBox_nonempty_iff.mpr fun _ ↦ Nat.le_add_left 1 _
      have hB_pos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast hB_ne.card_pos
      have hS'_spec : ∀ x ∈ S',
          ∑ j : Fin d, ((x j : ℝ) - (t' : ℝ) * μ j) ^ 2 ≤ (d : ℝ) * (t' : ℝ) * (n : ℝ) ^ 2 / 2 :=
        fun x hx ↦ by simpa [t', R2] using (Finset.mem_filter.mp hx).2
      have hsum_box : (#(S' + B) : ℝ) ≤ (Real.pi * (d : ℝ) * (t : ℝ)) ^ ((d : ℝ) / 2) *
          (n : ℝ) ^ d * (1 + (3 : ℝ) ^ d * M) :=
        card_sumset_add_largeBox_le hd hh hn t' hS'_spec
      have hK_div : (#A : ℝ) ^ (h - 1) / (#B : ℝ) ≤ K₁ * M :=
        card_pow_pred_div_largeBox_le hd hh hn t' hA_sub hA_bh
      have hL3 := card_sq_le_div_mul_tsum_diffRepCount (A := S') hB_ne
      have hinv_δ : 1 / (1 - δ) ^ 2 ≤ 1 + 8 * c_t * M := by
        have hinvA : 1 / (#A : ℝ) ≤ M := by
          have hexp : -((d : ℝ) / (h : ℝ)) ≤ -(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)) := by
            rw [neg_div, neg_le_neg_iff]
            rw [div_eq_mul_inv (d : ℝ), div_eq_mul_inv (d : ℝ), mul_inv]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith)))
              (by positivity)
          have hinv1 := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hA_gt_N.le
          have hinv1' : 1 / (#A : ℝ) ≤ (n : ℝ) ^ (-((d : ℝ) / (h : ℝ))) :=
            hinv1.trans_eq (by rw [one_div, ← Real.rpow_neg hn_pos.le])
          exact hinv1'.trans (Real.rpow_le_rpow_of_exponent_le hn1 hexp)
        have hδ_le : δ ≤ c_t * M := by
          simpa [δ, div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hinvA hc_t
        exact (inv_one_sub_sq_le' hδ0 hδ_half).trans (by linarith)
      have hquad1 := one_add_mul_one_add_le' (a := (3 : ℝ) ^ d) (b := (t : ℝ) * K₁)
        (by positivity) (mul_nonneg (by positivity) hK₁) hM0 hM1
      have hquad2 :=
        one_add_mul_one_add_le' (a := C_mid) (b := 8 * c_t) hC_mid (by positivity) hM0 hM1
      have hmul_3 :
          (1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M) ≤ 1 + C_odd * M := by
        calc (1 + (3 : ℝ) ^ d * M) * (1 + (t : ℝ) * K₁ * M) * (1 + 8 * c_t * M)
            ≤ (1 + C_mid * M) * (1 + 8 * c_t * M) :=
              mul_le_mul_of_nonneg_right hquad1 (add_nonneg zero_le_one (by positivity))
          _ ≤ 1 + C_odd * M := hquad2
      rcases Nat.even_or_odd h with heven | hodd
      · have hh_eq : h = 2 * t := by obtain ⟨k, hk⟩ := heven; dsimp [t]; omega
        have hS'Y : S' ⊆ t • A := hS'_sub.trans (restrictedSumset_subset_nsmul t' A)
        have hL4 : (∑' z : Fin d → ℤ, (S'.diffRepCount z : ℝ) * (B.diffRepCount z : ℝ)) ≤
            (#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * t - 1) :=
          (largeBox_tsum_mono hS'Y).trans (tsum_diffRepCount_nsmul_zeroBox_le ht1 (fun _ ↦ r + 1)
            (hh_eq ▸ hA_bh))
        have hlead_eq : (4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) * (t : ℝ) ^ ((d : ℝ) / 2) *
            (t.factorial : ℝ) ^ 2) ^ (1 / (h : ℝ)) = L := by
          dsimp only [L]
          rw [boxBhLargeLeadFactor_def, ite_eq_left heven]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← one_add_boxBhLargeEps h, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (t.factorial : ℝ) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_one_div, div_div]
          dsimp [t]; ring_nf
        have hfin := largeBox_even_finish hh1 ht1 hh_eq hn_pos hA_pos.le
          hB_pos (Nat.cast_nonneg _) hM0 hK₁ hC_odd h1δ_pos hL0 hcard_S'_sq
          (hL3.trans (mul_le_mul_of_nonneg_left hL4
            (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))
          hK_div hsum_box hinv_δ hmul_3 hlead_eq
        calc (#A : ℝ) ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C_odd * M) := hfin
          _ = L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
                (L * C_odd) * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
              rw [← hN_err]; ring
          _ ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
                C * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
              gcongr; exact le_max_right _ _
      · have hh_eq : h = 2 * t - 1 := by obtain ⟨k, hk⟩ := hodd; dsimp [t]; omega
        have heven_not : ¬ Even h := Nat.not_even_iff_odd.mpr hodd
        have hL4 : (∑' z : Fin d → ℤ, (S'.diffRepCount z : ℝ) * (B.diffRepCount z : ℝ)) ≤
            (#A : ℝ) / (t : ℝ) * (#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * t - 1) :=
          (largeBox_tsum_mono hS'_sub).trans
            (tsum_diffRepCount_restrictedSumset_zeroBox_le t' (fun _ ↦ r + 1) (hh_eq ▸ hA_bh))
        have hlead_eq : (4 * (Real.pi * (d : ℝ)) ^ ((d : ℝ) / 2) *
            (t : ℝ) ^ (((d : ℝ) - 2) / 2) * (t.factorial : ℝ) ^ 2) ^ (1 / (h : ℝ)) = L := by
          dsimp only [L]
          rw [boxBhLargeLeadFactor_def, ite_eq_right heven_not]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← one_add_boxBhLargeEps h, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast (t.factorial : ℝ) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_one_div, div_div]
          dsimp [t]; ring_nf
        have hfin := largeBox_odd_finish hh1 ht1 hh_eq hn_pos hA_pos hB_pos (Nat.cast_nonneg _)
          hM0 hK₁ hC_odd h1δ_pos hL0 hcard_S'_sq
          (hL3.trans (mul_le_mul_of_nonneg_left hL4
            (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))
          hK_div hsum_box hinv_δ hmul_3 hlead_eq
        calc (#A : ℝ) ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C_odd * M) := hfin
          _ = L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
                (L * C_odd) * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
              rw [← hN_err]; ring
          _ ≤ L * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
                C * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
              gcongr; exact le_max_right _ _

end LargeHProof

/-! ### 3. Public Large-$h$ Theorems (Equation (11) and Enclosing-Box Corollary) -/

section LargeHTheorems

/-- Rackham–Šarka large-$h$ symmetric box $B_h$-density upper bound (Equation (11)):
for `1 ≤ d` and `2 ≤ h`, there exists `C ≥ 0` depending only on `d` and `h` such that
`F_h(n, ..., n) ≤ boxBhLargeLeadFactor d h (boxBhLargeEps h) * n^(d/h) + C * n^(d^2 / (h*(d+1)))`
for every `n ≥ 1`, with `Tendsto boxBhLargeEps atTop (nhds 0)`. -/
theorem maxBhCardBox_symm_le_rackhamSarka_large {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (maxBhCardBox h (fun _ : Fin d ↦ n) : ℝ) ≤
        boxBhLargeLeadFactor d h (boxBhLargeEps h) * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
          C * (n : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) :=
  maxBhCardBox_symm_le_rackhamSarka_large_aux hd hh

/-- Even-order explicit form of Equation (11) (`h = 2 * t`, `1 ≤ t`):
`F_{2t}(n, ..., n) ≤ (π d)^{d/(2h)} (1 + boxBhLargeEps h) t^{d/(2h)} (t!)^{2/h} n^{d/h} +
C n^{d^2 / (h (d + 1))}`. -/
theorem maxBhCardBox_symm_le_rackhamSarka_large_even {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (maxBhCardBox (2 * t) (fun _ : Fin d ↦ n) : ℝ) ≤
        (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * ((2 * t : ℕ) : ℝ))) *
            (1 + boxBhLargeEps (2 * t)) * (t : ℝ) ^ ((d : ℝ) / (2 * ((2 * t : ℕ) : ℝ))) *
            (t.factorial : ℝ) ^ (2 / ((2 * t : ℕ) : ℝ)) *
            (n : ℝ) ^ ((d : ℝ) / ((2 * t : ℕ) : ℝ)) +
          C * (n : ℝ) ^ ((d : ℝ) ^ 2 / (((2 * t : ℕ) : ℝ) * ((d : ℝ) + 1))) := by
  obtain ⟨C, hC0, hC⟩ := maxBhCardBox_symm_le_rackhamSarka_large (d := d) (h := 2 * t) hd (by omega)
  exact ⟨C, hC0, fun n hn ↦ by simpa [boxBhLargeLeadFactor_even] using hC n hn⟩

/-- Odd-order explicit form of Equation (11) (`h = 2 * t - 1`, `2 ≤ t`):
`F_{2t-1}(n, ..., n) ≤ (π d)^{d/(2h)} (1 + boxBhLargeEps h) t^{(d-2)/(2h)} (t!)^{2/h} n^{d/h} +
C n^{d^2 / (h (d + 1))}`. -/
theorem maxBhCardBox_symm_le_rackhamSarka_large_odd {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (maxBhCardBox (2 * t - 1) (fun _ : Fin d ↦ n) : ℝ) ≤
        (Real.pi * (d : ℝ)) ^ ((d : ℝ) / (2 * ((2 * t - 1 : ℕ) : ℝ))) *
            (1 + boxBhLargeEps (2 * t - 1)) *
            (t : ℝ) ^ (((d : ℝ) - 2) / (2 * ((2 * t - 1 : ℕ) : ℝ))) *
            (t.factorial : ℝ) ^ (2 / ((2 * t - 1 : ℕ) : ℝ)) *
            (n : ℝ) ^ ((d : ℝ) / ((2 * t - 1 : ℕ) : ℝ)) +
          C * (n : ℝ) ^ ((d : ℝ) ^ 2 / (((2 * t - 1 : ℕ) : ℝ) * ((d : ℝ) + 1))) := by
  have hh : 2 ≤ 2 * t - 1 := by omega
  obtain ⟨C, hC0, hC⟩ := maxBhCardBox_symm_le_rackhamSarka_large (d := d) (h := 2 * t - 1) hd hh
  exact ⟨C, hC0, fun n hn ↦ by simpa [boxBhLargeLeadFactor_odd (by omega : 1 ≤ t)] using hC n hn⟩

/-- Enclosing-symmetric-box corollary (`elbueno3107.tex:360`): embedding a monotone positive box
`n₁ ≤ ⋯ ≤ n_d` inside the symmetric cube `[1, n_d]^d` yields a large-$h$ density bound in terms of
`m = n ⟨d - 1, _⟩` using Equation (11). -/
theorem maxBhCardBox_le_rackhamSarka_large_enclosing {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      let m : ℕ := n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
      (maxBhCardBox h n : ℝ) ≤
        boxBhLargeLeadFactor d h (boxBhLargeEps h) * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
          C * (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
  obtain ⟨C, hC0, hC⟩ := maxBhCardBox_symm_le_rackhamSarka_large (d := d) (h := h) hd hh
  refine ⟨C, hC0, fun n hpos hmono ↦ ?_⟩
  let m : ℕ := n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hm_ge : ∀ j : Fin d, n j ≤ m := fun j ↦ hmono (Fin.le_iff_val_le_val.mpr (by
    dsimp; have := j.isLt; omega))
  have hle : (maxBhCardBox h n : ℝ) ≤ (maxBhCardBox h (fun _ : Fin d ↦ m) : ℝ) := by
    exact_mod_cast maxBhCardBox_mono hm_ge
  exact hle.trans (hC m (hpos ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩))

end LargeHTheorems

end Papers.arxiv_2111_08076
