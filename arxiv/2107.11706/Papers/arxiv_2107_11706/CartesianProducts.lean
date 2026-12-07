module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2107_11706.BoundedDegreeInfinite

/-!
# Cartesian Products with Complete Graphs (Theorem 18)

This module formalizes Theorem 18 from Section 4 ("Cloning and hypercubes") of `arXiv:2107.11706v3`
under standard Lean axioms (Questions 19 and 20 live in
`Papers.arxiv_2107_11706.ProductQuestions`):

- **Theorem 18 (`totalDiffChromaticNumber_completeGraph_boxProd_le`)**: For every `m : ℕ` and
  every simple graph `G` (finite or infinite),
  $$\chi_{td}(K_m \mathbin{\square} G) \le m \, \chi_{td}(G) + \frac{m(m-1)}{2}.$$
  The proof defines the recursive shift offset `prodD : ℕ → ℕ` (`prodD 0 = 0`,
  `prodD n = 2 * prodD (n / 2) + (n / 2 + 1) / 2`) and sets
  $s_i := i k + (\lfloor m / 2 \rfloor \cdot i - \mathrm{prodD}(i))$ and
  $g(i, v) := f(v) + s_i$. Monotonicity (`0 ≤ prodD (n + 1) - prodD n ≤ ⌊m / 2⌋`),
  double-avoidance (`c_{2i} ≤ 2 c_i` and `c_{2i+1} ≥ 2 c_i + 1`), exact 3-AP-freeness of
  `prodD`, and the near-AP bound `|prodD a + prodD r - 2 * prodD b| ≤ r / 2` yield a valid
  `(m * k + m * (m - 1) / 2)`-total difference vertex labeling for all `k ≥ 1`.

## Source correspondence

Corresponds to Section 4 (lines 1196–1207) of `arXiv:2107.11706v3`
(`main.tex`):
- Theorem 18 (lines 1205–1206): `totalDiffChromaticNumber_completeGraph_boxProd_le`,
  `totalDiffChromaticNumber_top_boxProd_le`, `totalDiffChromaticNumber_boxProd_completeGraph_le`.

## Formalization Notes

None (see `README.md` regarding the constructive proof of Theorem 18).
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Recursive Shift Sequence `prodD` and Arithmetic Obstruction Lemmas -/

section ProdD

private def prodD : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * prodD ((n + 1) / 2) + ((n + 1) / 2 + 1) / 2

private lemma prodD_zero : prodD 0 = 0 := by simp [prodD]

private lemma prodD_eq (n : ℕ) : prodD n = 2 * prodD (n / 2) + (n / 2 + 1) / 2 := by
  cases n <;> simp [prodD]

private lemma prodD_two_mul (i : ℕ) : prodD (2 * i) = 2 * prodD i + (i + 1) / 2 := by
  rw [prodD_eq]; simp

private lemma prodD_two_mul_add_one (i : ℕ) : prodD (2 * i + 1) = prodD (2 * i) := by
  rw [prodD_eq, prodD_two_mul, show (2 * i + 1) / 2 = i by omega]

private lemma prodD_step_le (n : ℕ) :
    prodD n ≤ prodD (n + 1) ∧ prodD (n + 1) - prodD n ≤ (n + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [prodD]
    · rcases Nat.even_or_odd (n + 1) with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hni : n + 1 = 2 * i := by omega
        rw [hni, prodD_two_mul_add_one]
        exact ⟨le_rfl, by omega⟩
      · have hni : n + 1 = 2 * i + 1 := hi
        rw [hni, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
          prodD_two_mul_add_one, prodD_two_mul i, prodD_two_mul (i + 1)]
        rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have heven : prodD (q + q + 1) = prodD (q + q) := by
            rw [show q + q + 1 = 2 * q + 1 by omega, show q + q = 2 * q by omega,
              prodD_two_mul_add_one]
          rw [heven]
          omega
        · have hih := ih (2 * q + 1) (by omega)
          rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega] at hih
          omega

private lemma prodD_monotone : Monotone prodD :=
  monotone_nat_of_le_succ fun n ↦ (prodD_step_le n).1

private lemma prodD_two_step_le (n : ℕ) :
    prodD n ≤ prodD (n + 2) ∧ prodD (n + 2) - prodD n ≤ (n + 2) / 2 := by
  rcases Nat.even_or_odd n with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have h0 : prodD (i + i + 1) = prodD (i + i) := by
      rw [show i + i = 2 * i by omega, prodD_two_mul_add_one]
    have hstep := prodD_step_le (i + i + 1)
    rw [show i + i + 1 + 1 = i + i + 2 by omega, h0] at hstep
    omega
  · have h1 : prodD (2 * i + 1 + 2) = prodD (2 * (i + 1)) := by
      rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega, prodD_two_mul_add_one]
    have hstep := prodD_step_le (2 * i + 1)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hstep
    rw [h1]
    omega

private lemma prodD_le_half_mul (m : ℕ) : ∀ i, i < m → prodD i ≤ (m / 2) * i
  | 0, _ => by simp [prodD_zero]
  | i + 1, hi => by
    have hprev := prodD_le_half_mul m i (by omega)
    have hstep := prodD_step_le i
    have hdiv : (i + 1) / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
    have hmul : (m / 2) * (i + 1) = (m / 2) * i + m / 2 := Nat.mul_succ _ _
    omega

private lemma prodD_sub_le_pred_mul (m u d : ℕ) (hd : 2 ≤ d) (hud : u + d < m) :
    prodD (u + d) - prodD u ≤ (m / 2) * (d - 1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | hd4
    · have h2 := (prodD_two_step_le u).2
      have hdiv : (u + 2) / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
      rw [show 2 - 1 = 1 by rfl, Nat.mul_one]
      omega
    · have h2 := (prodD_two_step_le u).2
      have h1 := (prodD_step_le (u + 2)).2
      have hdiv1 : (u + 2) / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
      have hdiv2 : (u + 2 + 1) / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
      have hmono1 : prodD u ≤ prodD (u + 2) := (prodD_two_step_le u).1
      have hmono2 : prodD (u + 2) ≤ prodD (u + 3) := (prodD_step_le (u + 2)).1
      rw [show u + 2 + 1 = u + 3 by omega] at h1 hmono2 hdiv2
      calc prodD (u + 3) - prodD u
          = (prodD (u + 3) - prodD (u + 2)) + (prodD (u + 2) - prodD u) := by omega
        _ ≤ m / 2 + m / 2 := by omega
        _ = (m / 2) * (3 - 1) := by ring
    · have hih := ih (d - 2) (by omega) (by omega) (by omega)
      have h2 := (prodD_two_step_le (u + (d - 2))).2
      have hdiv : (u + (d - 2) + 2) / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
      have hmono1 : prodD u ≤ prodD (u + (d - 2)) := prodD_monotone (by omega)
      have hmono2 : prodD (u + (d - 2)) ≤ prodD (u + d) := prodD_monotone (by omega)
      have heq : u + (d - 2) + 2 = u + d := by omega
      rw [heq] at h2
      have hmul : (m / 2) * (d - 2 - 1) + m / 2 ≤ (m / 2) * (d - 1) := by
        calc (m / 2) * (d - 2 - 1) + m / 2 = (m / 2) * ((d - 2 - 1) + 1) := by ring
          _ ≤ (m / 2) * (d - 1) := Nat.mul_le_mul_left _ (by omega)
      omega

private lemma near_ap_div2 {a b r : ℕ} (ht : |(a : ℤ) + r - 2 * b| ≤ 1) :
    |((a / 2 : ℕ) : ℤ) + (r / 2 : ℕ) - 2 * (b / 2 : ℕ)| ≤ 1 := by
  rw [abs_le] at ht ⊢
  have ha := Nat.div_add_mod a 2
  have hb := Nat.div_add_mod b 2
  have hr := Nat.div_add_mod r 2
  have hma : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hmb : b % 2 < 2 := Nat.mod_lt b (by decide)
  have hmr : r % 2 < 2 := Nat.mod_lt r (by decide)
  omega

private lemma near_ap_succ_div2 {a b r : ℕ}
    (ht : |((a / 2 : ℕ) : ℤ) + (r / 2 : ℕ) - 2 * (b / 2 : ℕ)| ≤ 1) :
    |(((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
      2 * ((b / 2 + 1) / 2 : ℕ)| ≤ 1 := by
  apply near_ap_div2 (a := a / 2 + 1) (b := b / 2 + 1) (r := r / 2 + 1)
  rw [abs_le] at ht ⊢
  omega

private lemma prodD_threeAP_rec (a b r : ℕ) :
    (prodD a : ℤ) + prodD r - 2 * prodD b =
      2 * ((prodD (a / 2) : ℤ) + prodD (r / 2) - 2 * prodD (b / 2)) +
        ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
          2 * ((b / 2 + 1) / 2 : ℕ)) := by
  conv_lhs => rw [prodD_eq a, prodD_eq r, prodD_eq b]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma prodD_threeAP_aux : ∀ r a b : ℕ,
    a ≤ b → b ≤ r → |(a : ℤ) + r - 2 * b| ≤ 1 →
      (prodD a : ℤ) + prodD r - 2 * prodD b = 0 → a / 2 = r / 2
  | r, a, b, hab, hbr, ht, hzero => by
    by_cases hr : r < 2
    · omega
    · have ha1_le : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have hb1_le : b / 2 ≤ r / 2 := Nat.div_le_div_right hbr
      have ht1 := near_ap_div2 ht
      have hrec := prodD_threeAP_rec a b r
      rw [hrec] at hzero
      have hwd := near_ap_succ_div2 ht1
      rw [abs_le] at hwd
      have hwd0 : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
          2 * ((b / 2 + 1) / 2 : ℕ)) = 0 := by omega
      have hdf0 : (prodD (a / 2) : ℤ) + prodD (r / 2) - 2 * prodD (b / 2) = 0 := by omega
      have hih := prodD_threeAP_aux (r / 2) (a / 2) (b / 2) ha1_le hb1_le ht1 hdf0
      by_contra hne
      have ha_lt : a / 2 < r / 2 := lt_of_le_of_ne (ha1_le.trans hb1_le) hne
      set q := a / 2 / 2
      have hq_r : r / 2 / 2 = q := hih.symm
      have ha_m := Nat.div_add_mod (a / 2) 2
      have hr_m := Nat.div_add_mod (r / 2) 2
      have hma : (a / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hmr : (r / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
      have ha_ev : a / 2 = 2 * q := by omega
      have hr_odd : r / 2 = 2 * q + 1 := by omega
      rcases (show b / 2 = 2 * q ∨ b / 2 = 2 * q + 1 by omega) with hb_eq | hb_eq <;>
        · rw [ha_ev, hr_odd, hb_eq] at hwd0
          have h1 : (2 * q + 1) / 2 = q := by omega
          have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
          omega
termination_by r => r

private lemma prodD_threeAP_ne {a b r : ℕ} (hab : a < b) (hbr : b < r) (hap : a + r = 2 * b) :
    prodD a + prodD r ≠ 2 * prodD b := by
  intro hEq
  have ht : |(a : ℤ) + r - 2 * b| ≤ 1 := by rw [abs_le]; omega
  have hdiv : a / 2 = r / 2 :=
    prodD_threeAP_aux r a b hab.le hbr.le ht (by omega)
  omega

private lemma prodD_near_ap_bound : ∀ r a b : ℕ,
    a ≤ b → b ≤ r → |(a : ℤ) + r - 2 * b| ≤ 1 →
      |(prodD a : ℤ) + prodD r - 2 * prodD b| ≤ (r / 2 : ℕ) ∧
      (2 ≤ r → |(prodD a : ℤ) + prodD r - 2 * prodD b| = (r / 2 : ℕ) →
        2 * (r / 2) - 2 ≤ a ∧ a ≤ 2 * (r / 2) - 1 ∧
        2 * (r / 2) - 1 ≤ b ∧ b ≤ 2 * (r / 2))
  | r, a, b, hab, hbr, ht => by
    have htabs := abs_le.mp ht
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with
      rfl | rfl | rfl | rfl | hr4
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp [prodD_zero]
    · rcases (show a = 0 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 1 by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [prodD]
    · rcases (show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2) by
          omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [prodD]
    · rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
          (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 3) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [prodD]
    · have ha1_le : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have hb1_le : b / 2 ≤ r / 2 := Nat.div_le_div_right hbr
      have ht1 := near_ap_div2 ht
      have hr1_ge : 2 ≤ r / 2 := by omega
      obtain ⟨hbound1, heq1⟩ :=
        prodD_near_ap_bound (r / 2) (a / 2) (b / 2) ha1_le hb1_le ht1
      have hrec := prodD_threeAP_rec a b r
      have hwd := near_ap_succ_div2 ht1
      rw [abs_le] at hwd
      have hr1_mod := Nat.div_add_mod (r / 2) 2
      have hmr1 : (r / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases lt_or_eq_of_le hbound1 with hlt1 | heq_df1
      · have hlt1_abs := abs_lt.mp hlt1
        have hle : |(prodD a : ℤ) + prodD r - 2 * prodD b| ≤ ((r / 2 : ℕ) : ℤ) - 1 := by
          rw [abs_le]; omega
        exact ⟨by omega, fun _ hEq ↦ by omega⟩
      · obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := heq1 hr1_ge heq_df1
        have hq1_pos : 1 ≤ r / 2 / 2 := by omega
        obtain ⟨p, hp⟩ : ∃ p, r / 2 / 2 = p + 1 := ⟨r / 2 / 2 - 1, by omega⟩
        have ha_cases : a / 2 = 2 * p ∨ a / 2 = 2 * p + 1 := by omega
        have hb_cases : b / 2 = 2 * p + 1 ∨ b / 2 = 2 * p + 2 := by omega
        have hr_cases : r / 2 = 2 * p + 2 ∨ r / 2 = 2 * p + 3 := by omega
        have ha_mod := Nat.div_add_mod a 2
        have hb_mod := Nat.div_add_mod b 2
        have hr_mod := Nat.div_add_mod r 2
        have hma : a % 2 < 2 := Nat.mod_lt a (by decide)
        have hmb : b % 2 < 2 := Nat.mod_lt b (by decide)
        have hmr : r % 2 < 2 := Nat.mod_lt r (by decide)
        have ht1abs := abs_le.mp ht1
        rcases hr_cases with hr1_eq | hr1_eq
        · rcases ha_cases with ha1_eq | ha1_eq <;> rcases hb_cases with hb1_eq | hb1_eq
          · have hmono : prodD (2 * p) ≤ prodD (2 * p + 2) := prodD_monotone (by omega)
            have hodd : prodD (2 * p + 1) = prodD (2 * p) := prodD_two_mul_add_one p
            have hdf_nn : 0 ≤ (prodD (a / 2) : ℤ) + prodD (r / 2) - 2 * prodD (b / 2) := by
              rw [ha1_eq, hb1_eq, hr1_eq, hodd]; omega
            have hdf_eq : (prodD (a / 2) : ℤ) + prodD (r / 2) - 2 * prodD (b / 2) = p + 1 := by
              rw [abs_of_nonneg hdf_nn, hp] at heq_df1
              exact_mod_cast heq_df1
            have hw : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
                2 * ((b / 2 + 1) / 2 : ℕ)) = -1 := by
              rw [ha1_eq, hb1_eq, hr1_eq]
              have d1 : (2 * p + 1) / 2 = p := by omega
              have d2 : (2 * p + 2 + 1) / 2 = p + 1 := by omega
              have d3 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
              omega
            have hval : (prodD a : ℤ) + prodD r - 2 * prodD b = 2 * p + 1 := by
              rw [hrec, hdf_eq, hw]; ring
            have hval_abs : |(prodD a : ℤ) + prodD r - 2 * prodD b| = 2 * p + 1 := by
              rw [hval, abs_of_nonneg (by omega)]
            refine ⟨by omega, fun _ hEq ↦ by omega⟩
          · exfalso; omega
          · have hw0 : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
                2 * ((b / 2 + 1) / 2 : ℕ)) = 0 := by
              rw [ha1_eq, hb1_eq, hr1_eq]
              have d1 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
              have d2 : (2 * p + 2 + 1) / 2 = p + 1 := by omega
              omega
            have hval_abs : |(prodD a : ℤ) + prodD r - 2 * prodD b| = 2 * p + 2 := by
              rw [hrec, hw0, add_zero, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2),
                heq_df1, hp]
              push_cast; ring
            refine ⟨by omega, fun _ _ ↦ by omega⟩
          · have hw0 : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
                2 * ((b / 2 + 1) / 2 : ℕ)) = 0 := by
              rw [ha1_eq, hb1_eq, hr1_eq]
              have d1 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
              have d2 : (2 * p + 2 + 1) / 2 = p + 1 := by omega
              omega
            have hval_abs : |(prodD a : ℤ) + prodD r - 2 * prodD b| = 2 * p + 2 := by
              rw [hrec, hw0, add_zero, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2),
                heq_df1, hp]
              push_cast; ring
            refine ⟨by omega, fun _ _ ↦ by omega⟩
        · rcases ha_cases with ha1_eq | ha1_eq <;> rcases hb_cases with hb1_eq | hb1_eq
          · have hw0 : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
                2 * ((b / 2 + 1) / 2 : ℕ)) = 0 := by
              rw [ha1_eq, hb1_eq, hr1_eq]
              have d1 : (2 * p + 1) / 2 = p := by omega
              have d2 : (2 * p + 3 + 1) / 2 = p + 2 := by omega
              have d3 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
              omega
            have hval_abs : |(prodD a : ℤ) + prodD r - 2 * prodD b| = 2 * p + 2 := by
              rw [hrec, hw0, add_zero, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2),
                heq_df1, hp]
              push_cast; ring
            refine ⟨by omega, fun _ hEq ↦ by omega⟩
          · have hw0 : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
                2 * ((b / 2 + 1) / 2 : ℕ)) = 0 := by
              rw [ha1_eq, hb1_eq, hr1_eq]
              have d1 : (2 * p + 1) / 2 = p := by omega
              have d2 : (2 * p + 3 + 1) / 2 = p + 2 := by omega
              have d3 : (2 * p + 2 + 1) / 2 = p + 1 := by omega
              omega
            have hval_abs : |(prodD a : ℤ) + prodD r - 2 * prodD b| = 2 * p + 2 := by
              rw [hrec, hw0, add_zero, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2),
                heq_df1, hp]
              push_cast; ring
            refine ⟨by omega, fun _ hEq ↦ by omega⟩
          · exfalso; omega
          · have hmono : prodD (2 * p + 1) ≤ prodD (2 * p + 2) := prodD_monotone (by omega)
            have hodd : prodD (2 * p + 3) = prodD (2 * p + 2) := by
              rw [show 2 * p + 3 = 2 * (p + 1) + 1 by omega,
                show 2 * p + 2 = 2 * (p + 1) by omega, prodD_two_mul_add_one]
            have hdf_np : (prodD (a / 2) : ℤ) + prodD (r / 2) - 2 * prodD (b / 2) ≤ 0 := by
              rw [ha1_eq, hb1_eq, hr1_eq, hodd]; omega
            have hdf_eq : (prodD (a / 2) : ℤ) + prodD (r / 2) - 2 * prodD (b / 2) = -(p + 1) := by
              rw [abs_of_nonpos hdf_np, hp] at heq_df1
              omega
            have hw : ((((a / 2 + 1) / 2 : ℕ) : ℤ) + ((r / 2 + 1) / 2 : ℕ) -
                2 * ((b / 2 + 1) / 2 : ℕ)) = 1 := by
              rw [ha1_eq, hb1_eq, hr1_eq]
              have d1 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
              have d2 : (2 * p + 3 + 1) / 2 = p + 2 := by omega
              have d3 : (2 * p + 2 + 1) / 2 = p + 1 := by omega
              omega
            have hval : (prodD a : ℤ) + prodD r - 2 * prodD b = -(2 * p + 1) := by
              rw [hrec, hdf_eq, hw]; ring
            have hval_abs : |(prodD a : ℤ) + prodD r - 2 * prodD b| = 2 * p + 1 := by
              rw [hval, abs_neg, abs_of_nonneg (by omega)]
            refine ⟨by omega, fun _ hEq ↦ by omega⟩
termination_by r => r

end ProdD

/-! ### 2. Theorem 18: Cartesian Product with Complete Graphs `K_m □ G` -/

section CompleteBoxProd

private def prodOffset (m i : ℕ) : ℕ := (m / 2) * i - prodD i

private def prodShift (m k i : ℕ) : ℕ := i * k + prodOffset m i

private def prodShiftLabeling {V : Type*} (m k : ℕ) (f : V → ℕ) (p : Fin m × V) : ℕ :=
  f p.2 + prodShift m k p.1.1

private lemma prodOffset_zero (m : ℕ) : prodOffset m 0 = 0 := by
  simp [prodOffset, prodD_zero]

private lemma prodOffset_le (m i : ℕ) (hi : i < m) : prodOffset m i ≤ m * (m - 1) / 2 := by
  have h1 : prodOffset m i ≤ (m / 2) * i := Nat.sub_le _ _
  have h2 : (m / 2) * i ≤ (m / 2) * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (m / 2) * (m - 1) ≤ m * (m - 1) / 2 := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (q + q) / 2 = q by omega, show q + q = 2 * q by omega, Nat.mul_assoc,
        Nat.mul_div_right _ (by decide)]
    · rw [show (2 * q + 1) / 2 = q by omega, show 2 * q + 1 - 1 = 2 * q by omega]
      calc q * (2 * q) = (2 * q) * q := by ring
        _ ≤ (2 * q + 1) * q := Nat.mul_le_mul_right q (by omega)
        _ = (2 * q + 1) * (2 * q) / 2 := by
            rw [show (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) by ring,
              Nat.mul_div_right _ (by decide)]
  omega

private lemma prodOffset_step_le {m n : ℕ} (hn : n + 1 < m) :
    prodOffset m n ≤ prodOffset m (n + 1) := by
  have h0 := prodD_le_half_mul m n (by omega)
  have h1 := prodD_le_half_mul m (n + 1) hn
  have hstep := prodD_step_le n
  have hdiv : (n + 1) / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
  dsimp only [prodOffset]
  have hmul : (m / 2) * (n + 1) = (m / 2) * n + m / 2 := by ring
  omega

private lemma prodOffset_mono {m i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    prodOffset m i ≤ prodOffset m j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact (ih (by omega) (by omega)).trans (prodOffset_step_le hj)

private lemma prodShift_step {m k i j : ℕ} (hij : i < j) (hj : j < m) :
    prodShift m k i + k ≤ prodShift m k j := by
  have hmono := prodOffset_mono hij.le hj
  have hmul : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right k hij
  have hik : (i + 1) * k = i * k + k := by ring
  dsimp only [prodShift]
  omega

private lemma prodOffset_two_mul {m i : ℕ} (hi : 2 * i < m) :
    prodOffset m (2 * i) ≤ 2 * prodOffset m i := by
  have h1 := prodD_le_half_mul m i (by omega)
  have h2 := prodD_le_half_mul m (2 * i) hi
  have hdm := prodD_two_mul i
  dsimp only [prodOffset]
  have hmul : (m / 2) * (2 * i) = 2 * ((m / 2) * i) := by ring
  omega

private lemma prodOffset_two_mul_add_one {m i : ℕ} (hi : 2 * i + 1 < m) :
    2 * prodOffset m i + 1 ≤ prodOffset m (2 * i + 1) := by
  have h1 := prodD_le_half_mul m i (by omega)
  have h2 := prodD_le_half_mul m (2 * i + 1) hi
  have hd_eq := prodD_two_mul_add_one i
  have hdm := prodD_two_mul i
  have hdiv1 : i + 1 ≤ m / 2 := by omega
  have hdiv2 : (i + 1) / 2 < m / 2 := by omega
  dsimp only [prodOffset]
  have hmul : (m / 2) * (2 * i + 1) = 2 * ((m / 2) * i) + m / 2 := by ring
  omega

private lemma prodOffset_lt_two_mul_le {m i j : ℕ} (hj_lt : j < 2 * i) (hj_m : j < m)
    (hi_m : i < m) : prodOffset m j ≤ 2 * prodOffset m i := by
  by_cases h2i : 2 * i < m
  · exact (prodOffset_mono hj_lt.le h2i).trans (prodOffset_two_mul h2i)
  · have hm_pos : 1 ≤ m / 2 := by omega
    have hj_pred : j ≤ m - 1 := by omega
    have hq_le : m / 2 ≤ i := by omega
    have hmono_j : prodOffset m j ≤ prodOffset m (m - 1) := prodOffset_mono hj_pred (by omega)
    have hmono_i : prodOffset m (m / 2) ≤ prodOffset m i := prodOffset_mono hq_le hi_m
    refine hmono_j.trans (le_trans ?_ (Nat.mul_le_mul_left 2 hmono_i))
    rcases Nat.even_or_odd m with ⟨q, hmq⟩ | ⟨q, hmq⟩
    · have hmq2 : m = 2 * q := by omega
      have hq1 : 1 ≤ q := by omega
      have hdm : prodD (2 * q) = 2 * prodD q + (q + 1) / 2 := prodD_two_mul q
      have hstep := prodD_step_le (2 * q - 1)
      rw [show 2 * q - 1 + 1 = 2 * q by omega, show 2 * q / 2 = q by omega] at hstep
      have hsub1 := prodD_le_half_mul (2 * q) (2 * q - 1) (by omega)
      have hsubq := prodD_le_half_mul (2 * q) q (by omega)
      dsimp only [prodOffset]
      rw [show 2 * q / 2 = q by omega] at hsub1 hsubq
      rw [hmq2, show 2 * q / 2 = q by omega]
      have hm1 : q * (2 * q - 1) + q = 2 * (q * q) := by
        calc q * (2 * q - 1) + q = q * (2 * q - 1 + 1) := by ring
          _ = q * (2 * q) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * (q * q) := by ring
      omega
    · have hm1 : m - 1 = 2 * (m / 2) := by omega
      rw [hm1]
      exact prodOffset_two_mul (by omega)

private lemma prodShift_double_ne {m k i j : ℕ} (hk : 1 ≤ k) (hij : i < j) (hj : j < m)
    {x : ℕ} (hx1 : 1 ≤ x) (hxk : x ≤ k) :
    prodShift m k j ≠ 2 * prodShift m k i + x := by
  intro hEq
  dsimp only [prodShift] at hEq
  rcases lt_trichotomy j (2 * i) with hlt | rfl | hgt
  · have hc := prodOffset_lt_two_mul_le hlt hj (hij.trans hj)
    have hmul : (j + 1) * k ≤ 2 * i * k := Nat.mul_le_mul_right k hlt
    have hjk : (j + 1) * k = j * k + k := by ring
    have hmul2 : 2 * (i * k + prodOffset m i) = 2 * i * k + 2 * prodOffset m i := by ring
    omega
  · have hc := prodOffset_two_mul hj
    have hmul : 2 * (i * k) = 2 * i * k := by ring
    omega
  · have h2i1 : 2 * i + 1 < m := by omega
    have hmono : prodOffset m (2 * i + 1) ≤ prodOffset m j := prodOffset_mono hgt hj
    have hc := (prodOffset_two_mul_add_one h2i1).trans hmono
    have hmul : (2 * i + 1) * k ≤ j * k := Nat.mul_le_mul_right k hgt
    have hmul1 : (2 * i + 1) * k = 2 * (i * k) + k := by ring
    omega

private lemma prodShift_threeAP_ne {m k a b r : ℕ} (hk : 1 ≤ k) (hab : a < b) (hbr : b < r)
    (hr : r < m) : prodShift m k a + prodShift m k r ≠ 2 * prodShift m k b := by
  intro hEq
  have ha_d := prodD_le_half_mul m a (by omega)
  have hb_d := prodD_le_half_mul m b (by omega)
  have hr_d := prodD_le_half_mul m r hr
  have hcast : ((a : ℤ) + r - 2 * b) * ((m / 2 : ℕ) + k) =
      (prodD a : ℤ) + prodD r - 2 * prodD b := by
    dsimp only [prodShift, prodOffset] at hEq
    have hEqZ : ((a * k + ((m / 2) * a - prodD a) +
        (r * k + ((m / 2) * r - prodD r)) : ℕ) : ℤ) =
        ((2 * (b * k + ((m / 2) * b - prodD b)) : ℕ) : ℤ) := congrArg Nat.cast hEq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha_d, Nat.cast_sub hr_d,
      Nat.cast_sub hb_d, Nat.cast_ofNat] at hEqZ
    linarith
  set t : ℤ := (a : ℤ) + r - 2 * b
  rcases (show t = 0 ∨ t = 1 ∨ t = -1 ∨ 2 ≤ t ∨ t ≤ -2 by omega) with
    ht0 | ht1 | htm1 | ht2 | htm2
  · have hzero : (prodD a : ℤ) + prodD r - 2 * prodD b = 0 := by rw [← hcast, ht0]; simp
    exact prodD_threeAP_ne hab hbr (by omega) (by omega)
  · have hbd := (prodD_near_ap_bound r a b hab.le hbr.le (by
      rw [show (a : ℤ) + r - 2 * b = t from rfl, ht1]; decide)).1
    rw [abs_le] at hbd
    have hdiv : r / 2 ≤ m / 2 := Nat.div_le_div_right hr.le
    rw [ht1, one_mul] at hcast
    omega
  · have hbd := (prodD_near_ap_bound r a b hab.le hbr.le (by
      rw [show (a : ℤ) + r - 2 * b = t from rfl, htm1]; decide)).1
    rw [abs_le] at hbd
    have hdiv : r / 2 ≤ m / 2 := Nat.div_le_div_right hr.le
    rw [htm1] at hcast
    omega
  · set r' : ℕ := 2 * b - a
    have hr'_eq : r' + Int.toNat t = r := by omega
    have hr'_le : b ≤ r' := by omega
    have hr'_lt : r' < r := by omega
    have hbd1 := (prodD_near_ap_bound r' a b hab.le hr'_le (by rw [abs_le]; omega)).1
    have ht_ge2 : 2 ≤ Int.toNat t := by omega
    have hsub := prodD_sub_le_pred_mul m r' (Int.toNat t) ht_ge2 (by rw [hr'_eq]; exact hr)
    rw [hr'_eq] at hsub
    have hmono : prodD r' ≤ prodD r := prodD_monotone (by omega)
    have hdiv : r' / 2 ≤ m / 2 := Nat.div_le_div_right (by omega)
    have htri : |(prodD a : ℤ) + prodD r - 2 * prodD b| ≤
        (m / 2 : ℕ) * ((Int.toNat t : ℤ)) := by
      have hsplit : (prodD a : ℤ) + prodD r - 2 * prodD b =
          ((prodD a : ℤ) + prodD r' - 2 * prodD b) + ((prodD r : ℤ) - prodD r') := by ring
      have h1 : |(prodD a : ℤ) + prodD r' - 2 * prodD b| ≤ (m / 2 : ℕ) :=
        hbd1.trans (by exact_mod_cast hdiv)
      have h2 : (prodD r : ℤ) - prodD r' ≤ (m / 2 : ℕ) * ((Int.toNat t : ℤ) - 1) := by
        have := Int.ofNat_le.mpr hsub
        rw [Nat.cast_sub hmono, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Int.toNat t)] at this
        simpa using this
      have h2' : |(prodD r : ℤ) - prodD r'| ≤ (m / 2 : ℕ) * ((Int.toNat t : ℤ) - 1) := by
        rw [abs_of_nonneg (by omega)]; exact h2
      have h3 : |(prodD a : ℤ) + prodD r - 2 * prodD b| ≤
          |(prodD a : ℤ) + prodD r' - 2 * prodD b| + |(prodD r : ℤ) - prodD r'| := by
        rw [hsplit]; exact abs_add_le _ _
      calc |(prodD a : ℤ) + prodD r - 2 * prodD b|
          ≤ |(prodD a : ℤ) + prodD r' - 2 * prodD b| + |(prodD r : ℤ) - prodD r'| := h3
        _ ≤ (m / 2 : ℕ) + (m / 2 : ℕ) * ((Int.toNat t : ℤ) - 1) := add_le_add h1 h2'
        _ = (m / 2 : ℕ) * ((Int.toNat t : ℤ)) := by ring
    have htk : (0 : ℤ) < t * k := mul_pos (by omega) (by omega)
    have hlt : (m / 2 : ℕ) * (t : ℤ) < t * ((m / 2 : ℕ) + k) := by
      calc (m / 2 : ℕ) * (t : ℤ) < (m / 2 : ℕ) * (t : ℤ) + t * k := lt_add_of_pos_right _ htk
        _ = t * ((m / 2 : ℕ) + k) := by ring
    have hle_rhs : t * ((m / 2 : ℕ) + k) ≤ |(prodD a : ℤ) + prodD r - 2 * prodD b| := by
      rw [hcast]; exact le_abs_self _
    have hnat_t : (Int.toNat t : ℤ) = t := Int.toNat_of_nonneg (by omega)
    rw [hnat_t] at htri
    exact absurd (hle_rhs.trans htri) (not_le_of_gt hlt)
  · set s : ℕ := Int.toNat (-t)
    have hs_ge2 : 2 ≤ s := by omega
    have ha_s_eq : a + s = 2 * b - r := by omega
    have ha_s_le : a + s ≤ b := by omega
    have hbd1 := (prodD_near_ap_bound r (a + s) b ha_s_le hbr.le (by rw [abs_le]; omega)).1
    have hsub := prodD_sub_le_pred_mul m a s hs_ge2 (by omega)
    have hmono : prodD a ≤ prodD (a + s) := prodD_monotone (by omega)
    have hdiv : r / 2 ≤ m / 2 := Nat.div_le_div_right hr.le
    have htri : |(prodD a : ℤ) + prodD r - 2 * prodD b| ≤ (m / 2 : ℕ) * (s : ℤ) := by
      have hsplit : (prodD a : ℤ) + prodD r - 2 * prodD b =
          ((prodD (a + s) : ℤ) + prodD r - 2 * prodD b) -
            ((prodD (a + s) : ℤ) - prodD a) := by
        ring
      have h1 : |(prodD (a + s) : ℤ) + prodD r - 2 * prodD b| ≤ (m / 2 : ℕ) :=
        hbd1.trans (by exact_mod_cast hdiv)
      have h2 : (prodD (a + s) : ℤ) - prodD a ≤ (m / 2 : ℕ) * ((s : ℤ) - 1) := by
        have := Int.ofNat_le.mpr hsub
        rw [Nat.cast_sub hmono, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at this
        simpa using this
      have h2' : |(prodD (a + s) : ℤ) - prodD a| ≤ (m / 2 : ℕ) * ((s : ℤ) - 1) := by
        rw [abs_of_nonneg (by omega)]; exact h2
      have h3 : |(prodD a : ℤ) + prodD r - 2 * prodD b| ≤
          |(prodD (a + s) : ℤ) + prodD r - 2 * prodD b| + |(prodD (a + s) : ℤ) - prodD a| := by
        rw [hsplit]; exact abs_sub _ _
      calc |(prodD a : ℤ) + prodD r - 2 * prodD b|
          ≤ |(prodD (a + s) : ℤ) + prodD r - 2 * prodD b| + |(prodD (a + s) : ℤ) - prodD a| := h3
        _ ≤ (m / 2 : ℕ) + (m / 2 : ℕ) * ((s : ℤ) - 1) := add_le_add h1 h2'
        _ = (m / 2 : ℕ) * (s : ℤ) := by ring
    have hneg : t * ((m / 2 : ℕ) + k) = -(s : ℤ) * ((m / 2 : ℕ) + k) := by
      have : (s : ℤ) = -t := by omega
      rw [this]; ring
    have hnonpos : (prodD a : ℤ) + prodD r - 2 * prodD b ≤ 0 := by
      rw [← hcast, hneg]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hle_rhs : (s : ℤ) * ((m / 2 : ℕ) + k) ≤ |(prodD a : ℤ) + prodD r - 2 * prodD b| := by
      have : |(prodD a : ℤ) + prodD r - 2 * prodD b| = -((prodD a : ℤ) + prodD r - 2 * prodD b) :=
        abs_of_nonpos hnonpos
      rw [this, ← hcast, hneg]; ring_nf; exact le_rfl
    have hsk : (0 : ℤ) < (s : ℤ) * k := mul_pos (by omega) (by omega)
    have hlt : (m / 2 : ℕ) * (s : ℤ) < (s : ℤ) * ((m / 2 : ℕ) + k) := by
      calc (m / 2 : ℕ) * (s : ℤ) < (m / 2 : ℕ) * (s : ℤ) + (s : ℤ) * k :=
            lt_add_of_pos_right _ hsk
        _ = (s : ℤ) * ((m / 2 : ℕ) + k) := by ring
    exact absurd (hle_rhs.trans htri) (not_le_of_gt hlt)

private lemma isTotalDiffVertexLabeling_prodShiftLabeling {V : Type*} {G : SimpleGraph V}
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {f : V → ℕ} (hf : IsTotalDiffVertexLabeling G k f) :
    IsTotalDiffVertexLabeling (completeGraph (Fin m) □ G) (m * k + m * (m - 1) / 2)
      (prodShiftLabeling m k f) := by
  obtain ⟨hIcc, hne, hnd, hns, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hf
  have hB : ∀ v, 1 ≤ f v ∧ f v ≤ k := fun v ↦ Set.mem_Icc.mp (hIcc v)
  rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
    hasLabelStaircase_iff]
  refine ⟨fun ⟨i, v⟩ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hv := hB v
    have hoffs := prodOffset_le m i.1 i.isLt
    have hi_le : i.1 * k ≤ (m - 1) * k := Nat.mul_le_mul_right k (by omega)
    have hmk : k + (m - 1) * k = m * k := by
      calc k + (m - 1) * k = (1 + (m - 1)) * k := by ring
        _ = m * k := by rw [Nat.add_sub_cancel' hm]
    dsimp only [prodShiftLabeling, prodShift]
    exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ hadj hEq
    rw [boxProd_adj] at hadj
    dsimp only at hadj
    dsimp only [prodShiftLabeling] at hEq
    rcases hadj with ⟨hij, rfl⟩ | ⟨huv, rfl⟩
    · rcases lt_or_gt_of_ne hij.ne with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt j.isLt
        have := hB u; omega
      · have hstep := prodShift_step (k := k) hgt i.isLt
        have := hB u; omega
    · exact hne huv (by omega)
  · rintro ⟨⟨i, u⟩, ⟨j, v⟩, hadj, hEq⟩
    rw [boxProd_adj] at hadj
    dsimp only at hadj
    dsimp only [prodShiftLabeling] at hEq
    have hu := hB u; have hv := hB v
    rcases hadj with ⟨hij, rfl⟩ | ⟨huv, rfl⟩
    · rcases lt_or_gt_of_ne hij.ne with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt j.isLt
        omega
      · exact prodShift_double_ne hk hgt i.isLt hu.1 hu.2 (by omega)
    · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have h0 : prodShift m k i.1 = 0 := by simp [prodShift, hi0, prodOffset_zero]
        rw [h0, add_zero, add_zero] at hEq
        exact hnd (hasLabelDouble_iff.mpr ⟨u, v, huv, hEq⟩)
      · have hs : k ≤ prodShift m k i.1 := by
          have : 1 * k ≤ i.1 * k := Nat.mul_le_mul_right k hipos
          dsimp only [prodShift]; omega
        omega
  · rintro ⟨⟨i₁, u₁⟩, ⟨i₂, u₂⟩, ⟨i₃, u₃⟩, h1, h2, hne13, hEq⟩
    rw [boxProd_adj] at h1 h2
    dsimp only at h1 h2
    dsimp only [prodShiftLabeling] at hEq
    have hB1 := hB u₁; have hB2 := hB u₂; have hB3 := hB u₃
    rcases h1 with ⟨hi12, rfl⟩ | ⟨hu12, rfl⟩ <;> rcases h2 with ⟨hi23, rfl⟩ | ⟨hu23, rfl⟩
    · have hi13 : i₁ ≠ i₃ := fun h ↦ hne13 (Prod.ext h rfl)
      rcases lt_or_gt_of_ne hi13 with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt i₃.isLt; omega
      · have hstep := prodShift_step (k := k) hgt i₁.isLt; omega
    · have hlt_gt := lt_or_gt_of_ne hi12.ne
      rcases hlt_gt with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt i₂.isLt; omega
      · have hstep := prodShift_step (k := k) hgt i₁.isLt; omega
    · have hlt_gt := lt_or_gt_of_ne hi23.ne
      rcases hlt_gt with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt i₃.isLt; omega
      · have hstep := prodShift_step (k := k) hgt i₁.isLt; omega
    · have hne' : u₁ ≠ u₃ := fun h ↦ hne13 (Prod.ext rfl h)
      exact hns (hasLabelSandwich_iff.mpr ⟨u₁, u₂, u₃, hu12, hu23, hne', by omega⟩)
  · rintro ⟨⟨i₁, u₁⟩, ⟨i₂, u₂⟩, ⟨i₃, u₃⟩, h1, h2, hne13, hEq⟩
    rw [boxProd_adj] at h1 h2
    dsimp only at h1 h2
    dsimp only [prodShiftLabeling] at hEq
    have hB1 := hB u₁; have hB2 := hB u₂; have hB3 := hB u₃
    rcases h1 with ⟨hi12, rfl⟩ | ⟨hu12, rfl⟩ <;> rcases h2 with ⟨hi23, rfl⟩ | ⟨hu23, rfl⟩
    · have hi13 : i₁ ≠ i₃ := fun h ↦ hne13 (Prod.ext h rfl)
      have hshift : prodShift m k i₁.1 + prodShift m k i₃.1 = 2 * prodShift m k i₂.1 := by omega
      have ha12 : i₁.1 ≠ i₂.1 := fun h ↦ hi12.ne (Fin.ext h)
      have ha23 : i₂.1 ≠ i₃.1 := fun h ↦ hi23.ne (Fin.ext h)
      have ha13 : i₁.1 ≠ i₃.1 := fun h ↦ hi13 (Fin.ext h)
      rcases lt_or_gt_of_ne ha13 with hlt13 | hlt31
      · rcases lt_or_gt_of_ne ha12 with hlt12 | hgt12
        · rcases lt_or_gt_of_ne ha23 with hlt23 | hgt23
          · exact prodShift_threeAP_ne hk hlt12 hlt23 i₃.isLt hshift
          · have hs1 : prodShift m k i₁.1 < prodShift m k i₃.1 := by
              have := prodShift_step (k := k) hlt13 i₃.isLt; omega
            have hs2 : prodShift m k i₃.1 < prodShift m k i₂.1 := by
              have := prodShift_step (k := k) hgt23 i₂.isLt; omega
            omega
        · have hs1 : prodShift m k i₂.1 < prodShift m k i₁.1 := by
            have := prodShift_step (k := k) hgt12 i₁.isLt; omega
          have hs2 : prodShift m k i₁.1 < prodShift m k i₃.1 := by
            have := prodShift_step (k := k) hlt13 i₃.isLt; omega
          omega
      · rcases lt_or_gt_of_ne ha23.symm with hlt32 | hgt32
        · rcases lt_or_gt_of_ne ha12.symm with hlt21 | hgt21
          · exact prodShift_threeAP_ne hk hlt32 hlt21 i₁.isLt (by omega)
          · have hs1 : prodShift m k i₃.1 < prodShift m k i₁.1 := by
              have := prodShift_step (k := k) hlt31 i₁.isLt; omega
            have hs2 : prodShift m k i₁.1 < prodShift m k i₂.1 := by
              have := prodShift_step (k := k) hgt21 i₂.isLt; omega
            omega
        · have hs1 : prodShift m k i₂.1 < prodShift m k i₃.1 := by
            have := prodShift_step (k := k) hgt32 i₃.isLt; omega
          have hs2 : prodShift m k i₃.1 < prodShift m k i₁.1 := by
            have := prodShift_step (k := k) hlt31 i₁.isLt; omega
          omega
    · rcases lt_or_gt_of_ne hi12.ne with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt i₂.isLt; omega
      · have hstep := prodShift_step (k := k) hgt i₁.isLt; omega
    · rcases lt_or_gt_of_ne hi23.ne with hlt | hgt
      · have hstep := prodShift_step (k := k) hlt i₃.isLt; omega
      · have hstep := prodShift_step (k := k) hgt i₁.isLt; omega
    · have hne' : u₁ ≠ u₃ := fun h ↦ hne13 (Prod.ext rfl h)
      exact hnst (hasLabelStaircase_iff.mpr ⟨u₁, u₂, u₃, hu12, hu23, hne', by omega⟩)

/-- **Theorem 18**: For every `m : ℕ` and every simple graph `G` (finite or infinite),
`totalDiffChromaticNumber (completeGraph (Fin m) □ G) ≤
m * totalDiffChromaticNumber G + m * (m - 1) / 2`. -/
theorem totalDiffChromaticNumber_completeGraph_boxProd_le {V : Type*} (m : ℕ)
    (G : SimpleGraph V) :
    totalDiffChromaticNumber (completeGraph (Fin m) □ G) ≤
      (m : ℕ∞) * totalDiffChromaticNumber G + ((m * (m - 1) / 2 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hE : IsEmpty (Fin 0 × V) := ⟨fun p ↦ Fin.elim0 p.1⟩
    rw [totalDiffChromaticNumber_eq_zero_iff.mpr hE]
    simp
  · rcases isEmpty_or_nonempty V with hV | hV
    · have hE : IsEmpty (Fin m × V) := ⟨fun p ↦ isEmptyElim p.2⟩
      rw [totalDiffChromaticNumber_eq_zero_iff.mpr hE]
      simp
    · rcases eq_or_ne (totalDiffChromaticNumber G) ⊤ with htop | hne
      · simp [htop, hm.ne']
      · lift totalDiffChromaticNumber G to ℕ using hne with k hk
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exfalso
            exact not_isEmpty_of_nonempty V (totalDiffChromaticNumber_eq_zero_iff.mp hk.symm)
          · exact hpos
        obtain ⟨f, hf⟩ :=
          hasTotalDiffLabeling_iff_vertex.mp (totalDiffChromaticNumber_le_coe_iff.mp hk.ge)
        have hle : totalDiffChromaticNumber (completeGraph (Fin m) □ G) ≤
            ((m * k + m * (m - 1) / 2 : ℕ) : ℕ∞) :=
          totalDiffChromaticNumber_le_coe_iff.mpr
            (hasTotalDiffLabeling_iff_vertex.mpr
              ⟨_, isTotalDiffVertexLabeling_prodShiftLabeling hm hk_pos hf⟩)
        simpa [Nat.cast_add, Nat.cast_mul] using hle

/-- Complete-graph Cartesian product bound for arbitrary finite types `U`:
`totalDiffChromaticNumber ((⊤ : SimpleGraph U) □ G) ≤
Fintype.card U * totalDiffChromaticNumber G + Fintype.card U * (Fintype.card U - 1) / 2`. -/
theorem totalDiffChromaticNumber_top_boxProd_le {U V : Type*} [Fintype U] (G : SimpleGraph V) :
    totalDiffChromaticNumber ((⊤ : SimpleGraph U) □ G) ≤
      (Fintype.card U : ℕ∞) * totalDiffChromaticNumber G +
        ((Fintype.card U * (Fintype.card U - 1) / 2 : ℕ) : ℕ∞) := by
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let iso : (⊤ : SimpleGraph U) □ G ≃g completeGraph (Fin (Fintype.card U)) □ G :=
    { toEquiv := eU.prodCongr (Equiv.refl V)
      map_rel_iff' := by
        rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
        simp [boxProd_adj, eU.injective.eq_iff] }
  rw [totalDiffChromaticNumber_eq_of_iso iso]
  exact totalDiffChromaticNumber_completeGraph_boxProd_le (Fintype.card U) G

/-- Symmetric form `G □ K_m` of Theorem 18. -/
theorem totalDiffChromaticNumber_boxProd_completeGraph_le {V : Type*} (G : SimpleGraph V)
    (m : ℕ) :
    totalDiffChromaticNumber (G □ completeGraph (Fin m)) ≤
      (m : ℕ∞) * totalDiffChromaticNumber G + ((m * (m - 1) / 2 : ℕ) : ℕ∞) := by
  rw [totalDiffChromaticNumber_eq_of_iso (boxProdComm G (completeGraph (Fin m)))]
  exact totalDiffChromaticNumber_completeGraph_boxProd_le m G

end CompleteBoxProd

end Papers.arxiv_2107_11706

end
