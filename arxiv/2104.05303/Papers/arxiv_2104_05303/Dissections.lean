module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinchin Drema, Nipen Saikia, "Arithmetic
   Properties For $(r,s)$-Regular Partition Functions With Distinct Parts", arXiv:2104.05303 (v2),
   https://arxiv.org/abs/2104.05303. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05303.Defs

/-!
# Cui–Gu $p$-Dissection of $f_1$

Formalization in Lean with standard axioms of the Cui–Gu prime-power dissection of Euler's
product $f_1 = (X; X)_\infty$ for every prime $p \ge 5$, together with the associated modular
non-congruence of non-central exponents, for Rinchin Drema and Nipen Saikia, *"Arithmetic
Properties For $(r,s)$-Regular Partition Functions With Distinct Parts"*
(`arXiv:2104.05303v2`).

## Main declarations

* `Papers.arxiv_2104_05303.pStar`: the signed prime $p^* \in \{p, -p\}$ satisfying
  $p^* \equiv 1 \pmod{6}$ for primes $p \ge 5$, with evaluation and divisibility lemmas.
* `Papers.arxiv_2104_05303.cui_gu_exponent_not_modEq`: non-congruence
  $(3k^2 + k)/2 \not\equiv (p^2 - 1)/24 \pmod{p}$ for $|k| \le (p - 1)/2$ and
  $k \ne (p^* - 1)/6$.
* `Papers.arxiv_2104_05303.eulerProd_one_eq_cui_gu_dissection`: the Cui–Gu $p$-dissection of
  $f_1$ over any commutative ring $R$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Section 2):

* Section 2, Lemma 2.1 (`\eqref{u10}`, lines 233–249): `pStar`, `pStar_def`,
  `pStar_of_mod_six_eq_one`, `pStar_of_mod_six_eq_five`, `prime_mod_six_eq_one_or_five`,
  `six_dvd_pStar_sub_one`, `twentyFour_dvd_sq_sub_one`, `pStar_sub_one_div_six_mem_Icc`,
  `cui_gu_exponent_not_modEq`, `eulerProd_one_eq_cui_gu_dissection`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

/-! ### 1. The Cui–Gu $p$-Dissection of $f_1$ -/

section CuiGuDissection

/-- Signed prime $p^* \in \{p, -p\}$ such that $p^* \equiv 1 \pmod 6$ for primes $p \ge 5$. -/
def pStar (p : ℕ) : ℤ := if p % 6 = 1 then (p : ℤ) else -(p : ℤ)

/-- Definitional unfolding of `pStar`. -/
theorem pStar_def (p : ℕ) : pStar p = if p % 6 = 1 then (p : ℤ) else -(p : ℤ) := by
  unfold pStar; rfl

/-- Evaluation of `pStar p` when $p \equiv 1 \pmod 6$. -/
theorem pStar_of_mod_six_eq_one {p : ℕ} (h : p % 6 = 1) : pStar p = (p : ℤ) := by
  simp [pStar_def, h]

/-- Evaluation of `pStar p` when $p \equiv 5 \pmod 6$. -/
theorem pStar_of_mod_six_eq_five {p : ℕ} (h : p % 6 = 5) : pStar p = -(p : ℤ) := by
  simp [pStar_def, show p % 6 ≠ 1 by omega]

/-- Any prime $p \ge 5$ is congruent to either $1$ or $5$ modulo $6$. -/
theorem prime_mod_six_eq_one_or_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd ↦ by
    have := (hp.dvd_iff_eq (by decide)).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd ↦ by
    have := (hp.dvd_iff_eq (by decide)).mp hd
    omega
  omega

/-- For any prime $p \ge 5$, $6$ divides $p^* - 1$. -/
theorem six_dvd_pStar_sub_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (6 : ℤ) ∣ pStar p - 1 := by
  rcases prime_mod_six_eq_one_or_five hp hp5 with h1 | h5
  · rw [pStar_of_mod_six_eq_one h1]
    exact ⟨((p / 6 : ℕ) : ℤ), by omega⟩
  · rw [pStar_of_mod_six_eq_five h5]
    exact ⟨-((p / 6 : ℕ) : ℤ) - 1, by omega⟩

/-- For any prime $p \ge 5$, $24$ divides $p^2 - 1$ in $\mathbb{N}$. -/
theorem twentyFour_dvd_sq_sub_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    24 ∣ p ^ 2 - 1 := by
  have hmod := prime_mod_six_eq_one_or_five hp hp5
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have h8 : (8 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 2 * q + 1 := ⟨((p / 2 : ℕ) : ℤ), by omega⟩
    rw [hq, show (2 * q + 1) ^ 2 - 1 = 4 * (q * (q + 1)) by ring]
    obtain ⟨r, hr | hr⟩ := Int.even_or_odd' q
    · rw [hr]; exact ⟨r * (2 * r + 1), by ring⟩
    · rw [hr]; exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  have h3 : (3 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
    rw [show (p : ℤ) ^ 2 - 1 = ((p : ℤ) - 1) * ((p : ℤ) + 1) by ring]
    rcases hmod with h1 | h5
    · exact dvd_mul_of_dvd_left ⟨((2 * (p / 6) : ℕ) : ℤ), by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨((2 * (p / 6) + 2 : ℕ) : ℤ), by omega⟩ _
  have h24 : (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
    have hc : IsCoprime (8 : ℤ) 3 := by decide
    simpa [show (8 : ℤ) * 3 = 24 by norm_num] using hc.mul_dvd h8 h3
  exact Int.ofNat_dvd.mp (by simpa [Int.ofNat_sub hp1] using h24)

private lemma twentyFour_dvd_int_sq_sub_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
  have h := Int.ofNat_dvd.mpr (twentyFour_dvd_sq_sub_one hp hp5)
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  simpa [Int.ofNat_sub hp1] using h

private lemma cast_sq_sub_one_div_twentyFour {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = ((p : ℤ) ^ 2 - 1) / 24 := by
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hdvd := twentyFour_dvd_sq_sub_one hp hp5
  have hnat : 24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hint : (24 : ℤ) * (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
    have h' := congrArg (Nat.cast (R := ℤ)) hnat
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_pow] at h'
    simpa using h'
  have hint2 := Int.mul_ediv_cancel' (twentyFour_dvd_int_sq_sub_one hp hp5)
  linarith

/-- For any prime $p \ge 5$, $(p^* - 1) / 6$ belongs to $[-(p - 1)/2, (p - 1)/2]$. -/
theorem pStar_sub_one_div_six_mem_Icc {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (pStar p - 1) / 6 ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2) := by
  rw [Finset.mem_Icc]
  rcases prime_mod_six_eq_one_or_five hp hp5 with h1 | h5
  · rw [pStar_of_mod_six_eq_one h1]; omega
  · rw [pStar_of_mod_six_eq_five h5]; omega

private lemma two_dvd_three_sq_add (k : ℤ) : (2 : ℤ) ∣ 3 * k ^ 2 + k := by
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨6 * q ^ 2 + q, by ring⟩
  · exact ⟨6 * q ^ 2 + 7 * q + 2, by ring⟩

private lemma twentyFour_mul_pent_neg (k : ℤ) :
    24 * ((3 * k ^ 2 + k) / 2) = (6 * k + 1) ^ 2 - 1 := by
  have h := Int.mul_ediv_cancel' (two_dvd_three_sq_add k)
  linarith [show (6 * k + 1) ^ 2 - 1 = 12 * (3 * k ^ 2 + k) by ring]

private lemma six_mul_pStar_index_add_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    6 * ((pStar p - 1) / 6) + 1 = pStar p := by
  have h := Int.mul_ediv_cancel' (six_dvd_pStar_sub_one hp hp5)
  linarith

private lemma pStar_sq (p : ℕ) : pStar p ^ 2 = (p : ℤ) ^ 2 := by
  rw [pStar_def]; split_ifs <;> ring

private lemma dvd_six_mul_add_one_eq {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) {k : ℤ}
    (hk_lo : -(((p : ℤ) - 1) / 2) ≤ k) (hk_hi : k ≤ ((p : ℤ) - 1) / 2)
    (hdvd : (p : ℤ) ∣ 6 * k + 1) : k = (pStar p - 1) / 6 := by
  obtain ⟨c, hc⟩ := hdvd
  have hmod := prime_mod_six_eq_one_or_five hp hp5
  have hbound_lo : -(3 * (p : ℤ) - 4) ≤ 6 * k + 1 := by omega
  have hbound_hi : 6 * k + 1 ≤ 3 * (p : ℤ) - 2 := by omega
  have hc_lo : -3 < c := by nlinarith
  have hc_hi : c < 3 := by nlinarith
  have h6 : 6 * ((pStar p - 1) / 6) + 1 = pStar p := six_mul_pStar_index_add_one hp hp5
  have hc_cases : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc_cases with rfl | rfl | rfl | rfl | rfl
  · exfalso; omega
  · rcases hmod with h1 | h5
    · exfalso; omega
    · rw [pStar_of_mod_six_eq_five h5] at h6 ⊢; omega
  · exfalso; omega
  · rcases hmod with h1 | h5
    · rw [pStar_of_mod_six_eq_one h1] at h6 ⊢; omega
    · exfalso; omega
  · exfalso; omega

/-- Non-congruence of the Cui–Gu exponents: for any prime $p \ge 5$ and any integer $k$ with
$-(p-1)/2 \le k \le (p-1)/2$ and $k \neq (p^* - 1)/6$,
$(3k^2 + k)/2 \not\equiv (p^2 - 1)/24 \pmod p$. -/
theorem cui_gu_exponent_not_modEq {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) {k : ℤ}
    (hk_lo : -(((p : ℤ) - 1) / 2) ≤ k) (hk_hi : k ≤ ((p : ℤ) - 1) / 2)
    (hk_ne : k ≠ (pStar p - 1) / 6) :
    ¬ ((3 * k ^ 2 + k) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD (p : ℤ)]) := by
  intro hmod
  have h24 : 24 * ((3 * k ^ 2 + k) / 2) ≡ 24 * (((p : ℤ) ^ 2 - 1) / 24) [ZMOD (p : ℤ)] :=
    (Int.ModEq.refl 24).mul hmod
  rw [twentyFour_mul_pent_neg k, Int.mul_ediv_cancel' (twentyFour_dvd_int_sq_sub_one hp hp5)] at h24
  have hdvd_sq : (p : ℤ) ∣ (6 * k + 1) ^ 2 := by
    have hd : (p : ℤ) ∣ ((p : ℤ) ^ 2 - 1) - ((6 * k + 1) ^ 2 - 1) := Int.modEq_iff_dvd.mp h24
    have hsub : (p : ℤ) ∣ (p : ℤ) ^ 2 := ⟨p, by ring⟩
    have hdiff : (6 * k + 1) ^ 2 = (p : ℤ) ^ 2 - (((p : ℤ) ^ 2 - 1) - ((6 * k + 1) ^ 2 - 1)) := by
      ring
    rw [hdiff]
    exact dvd_sub hsub hd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ 6 * k + 1 := hp_int.dvd_of_dvd_pow hdvd_sq
  exact hk_ne (dvd_six_mul_add_one_eq hp hp5 hk_lo hk_hi hdvd)

private lemma cui_gu_exp_nonneg (k : ℤ) : 0 ≤ (3 * k ^ 2 + k) / 2 := by
  have h := two_dvd_three_sq_add k
  have h2 : 0 ≤ 3 * k ^ 2 + k := by
    rcases le_or_gt 0 k with hk | hk <;> nlinarith
  omega

private lemma cui_gu_theta_exp_pos {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) {k : ℤ}
    (hk_lo : -(((p : ℤ) - 1) / 2) ≤ k) (hk_hi : k ≤ ((p : ℤ) - 1) / 2) :
    0 < (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2 ∧
      0 < (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2 := by
  have hodd : p % 2 = 1 := (prime_mod_six_eq_one_or_five hp hp5).elim (fun h ↦ by omega)
    (fun h ↦ by omega)
  have h6k_lo : -(3 * (p : ℤ) - 4) ≤ 6 * k + 1 := by omega
  have h6k_hi : 6 * k + 1 ≤ 3 * (p : ℤ) - 2 := by omega
  constructor
  · have hpos : 4 * (p : ℤ) ≤ 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p := by nlinarith
    omega
  · have hpos : 2 * (p : ℤ) ≤ 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p := by nlinarith
    omega

private lemma cui_gu_jacobiTerm_eq (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) {k : ℤ}
    (hk_lo : -(((p : ℤ) - 1) / 2) ≤ k) (hk_hi : k ≤ ((p : ℤ) - 1) / 2) (m : ℤ) :
    ((-( (p : ℤ) * m + k)).negOnePow •
        (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal (-((p : ℤ) * m + k))) =
      k.negOnePow • ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
        QAnalogue.jacobiTerm
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) m) := by
  have hodd : p % 2 = 1 := (prime_mod_six_eq_one_or_five hp hp5).elim (fun h ↦ by omega)
    (fun h ↦ by omega)
  have hsign : (-( (p : ℤ) * m + k)).negOnePow = k.negOnePow * m.negOnePow := by
    rw [Int.negOnePow_neg, Int.negOnePow_add, mul_comm k.negOnePow]
    congr 1
    rw [Int.negOnePow_eq_iff]
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 2 * q + 1 := ⟨((p / 2 : ℕ) : ℤ), by omega⟩
    exact ⟨q * m, by rw [hq]; ring⟩
  have hpos := cui_gu_theta_exp_pos hp hp5 hk_lo hk_hi
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 2 * q + 1 := ⟨((p / 2 : ℕ) : ℤ), by omega⟩
  have h2a : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p :=
    ⟨6 * q ^ 2 + 6 * q + 6 * k * q + 3 * k + q + 2, by rw [hq]; ring⟩
  have h2b : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p :=
    ⟨6 * q ^ 2 + 6 * q - 6 * k * q - 3 * k - q + 1, by rw [hq]; ring⟩
  set A : ℕ := ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat
  set B : ℕ := ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat
  set C : ℕ := ((3 * k ^ 2 + k) / 2).toNat
  have hA : (A : ℤ) = (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2 := Int.toNat_of_nonneg hpos.1.le
  have hB : (B : ℤ) = (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2 := Int.toNat_of_nonneg hpos.2.le
  have hC : (C : ℤ) = (3 * k ^ 2 + k) / 2 := Int.toNat_of_nonneg (cui_gu_exp_nonneg k)
  have h2A : (2 : ℤ) * A = 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p := by
    rw [hA]; exact Int.mul_ediv_cancel' h2a
  have h2B : (2 : ℤ) * B = 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p := by
    rw [hB]; exact Int.mul_ediv_cancel' h2b
  have h2C : (2 : ℤ) * C = 3 * k ^ 2 + k := by
    rw [hC]; exact Int.mul_ediv_cancel' (two_dvd_three_sq_add k)
  rw [QAnalogue.jacobiTerm_neg_neg, hsign, Units.smul_def, Units.smul_def, zsmul_eq_mul,
    zsmul_eq_mul, Units.val_mul, Int.cast_mul, Int.coe_negOnePow, Int.coe_negOnePow]
  have hpent := two_mul_natCast_pentagonal_neg ((p : ℤ) * m + k)
  cases m with
  | ofNat j =>
    have ht1 : (2 : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))
    have ht2 : (2 : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
      rcases j with _ | t
      · simp
      · have h := Nat.mul_div_cancel'
          (even_iff_two_dvd.mp (Nat.mul_comm (t + 1) t ▸ Nat.even_mul_succ_self t))
        rw [Nat.add_sub_cancel]
        rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring]
        exact_mod_cast h
    have hexp_int : (pentagonal (-((p : ℤ) * Int.ofNat j + k)) : ℤ) =
        (C : ℤ) + (A : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) +
          (B : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ) := by
      have h4 : (4 : ℤ) * (pentagonal (-((p : ℤ) * Int.ofNat j + k))) =
          4 * ((C : ℤ) + (A : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) +
            (B : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ)) := by
        calc (4 : ℤ) * (pentagonal (-((p : ℤ) * Int.ofNat j + k)))
            = 2 * (2 * (pentagonal (-((p : ℤ) * Int.ofNat j + k)) : ℤ)) := by ring
          _ = 2 * (((p : ℤ) * (j : ℤ) + k) * (3 * ((p : ℤ) * (j : ℤ) + k) + 1)) := by
              rw [hpent]; simp only [Int.ofNat_eq_natCast]
          _ = 2 * (3 * k ^ 2 + k) +
                (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) * ((j : ℤ) * ((j : ℤ) + 1)) +
                (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) * ((j : ℤ) * ((j : ℤ) - 1)) := by ring
          _ = 2 * (2 * (C : ℤ)) + (2 * (A : ℤ)) * (2 * ((j * (j + 1) / 2 : ℕ) : ℤ)) +
                (2 * (B : ℤ)) * (2 * ((j * (j - 1) / 2 : ℕ) : ℤ)) := by
              rw [h2C, h2A, h2B, ht1, ht2]
          _ = 4 * ((C : ℤ) + (A : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) +
                (B : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ)) := by ring
      omega
    have hexp : pentagonal (-((p : ℤ) * Int.ofNat j + k)) =
        C + A * (j * (j + 1) / 2) + B * (j * (j - 1) / 2) :=
      Nat.cast_injective (R := ℤ) (by push_cast; exact hexp_int)
    rw [hexp]
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, ← pow_mul,
      ← pow_add]
    ring
  | negSucc j =>
    have ht1 : (2 : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))
    have ht2 : (2 : ℤ) * (((j + 1) * (j + 2) / 2 : ℕ) : ℤ) =
        ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (j + 1)))
    have hj : (Int.negSucc j : ℤ) = -((j : ℤ) + 1) := Int.negSucc_eq j
    have hexp_int : (pentagonal (-((p : ℤ) * Int.negSucc j + k)) : ℤ) =
        (C : ℤ) + (A : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) +
          (B : ℤ) * (((j + 1) * (j + 2) / 2 : ℕ) : ℤ) := by
      have h4 : (4 : ℤ) * (pentagonal (-((p : ℤ) * Int.negSucc j + k))) =
          4 * ((C : ℤ) + (A : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) +
            (B : ℤ) * (((j + 1) * (j + 2) / 2 : ℕ) : ℤ)) := by
        calc (4 : ℤ) * (pentagonal (-((p : ℤ) * Int.negSucc j + k)))
            = 2 * (2 * (pentagonal (-((p : ℤ) * Int.negSucc j + k)) : ℤ)) := by ring
          _ = 2 * (((p : ℤ) * Int.negSucc j + k) * (3 * ((p : ℤ) * Int.negSucc j + k) + 1)) := by
              rw [hpent]
          _ = 2 * (3 * k ^ 2 + k) +
                (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) * ((j : ℤ) * ((j : ℤ) + 1)) +
                (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) * (((j : ℤ) + 1) * ((j : ℤ) + 2)) := by
              rw [hj]; ring
          _ = 2 * (2 * (C : ℤ)) + (2 * (A : ℤ)) * (2 * ((j * (j + 1) / 2 : ℕ) : ℤ)) +
                (2 * (B : ℤ)) * (2 * (((j + 1) * (j + 2) / 2 : ℕ) : ℤ)) := by
              rw [h2C, h2A, h2B, ht1, ht2]
          _ = 4 * ((C : ℤ) + (A : ℤ) * ((j * (j + 1) / 2 : ℕ) : ℤ) +
                (B : ℤ) * (((j + 1) * (j + 2) / 2 : ℕ) : ℤ)) := by ring
      omega
    have hexp : pentagonal (-((p : ℤ) * Int.negSucc j + k)) =
        C + A * (j * (j + 1) / 2) + B * ((j + 1) * (j + 2) / 2) :=
      Nat.cast_injective (R := ℤ) (by push_cast; exact hexp_int)
    rw [hexp]
    simp only [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, ← pow_mul,
      ← pow_add]
    ring

private lemma eulerProd_one_eq_cui_gu_dissection_int {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    eulerProd ℤ 1 =
      (∑ k ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase ((pStar p - 1) / 6),
        k.negOnePow • ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
          ramanujanTheta
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))) +
      ((pStar p - 1) / 6).negOnePow •
        ((PowerSeries.X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 24) * eulerProd ℤ (p ^ 2)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  set h : ℤ := ((p : ℤ) - 1) / 2
  set K : Finset ℤ := Finset.Icc (-h) h
  have hp_odd : (p : ℤ) = 2 * h + 1 := by
    have hmod := prime_mod_six_eq_one_or_five hp hp5
    omega
  let e : ℤ × ↥K ≃ ℤ :=
    { toFun := fun ⟨m, k⟩ ↦ -(p * m + k.1)
      invFun := fun n ↦
        (((-n + h) / (p : ℤ)), ⟨(-n + h) % (p : ℤ) - h, Finset.mem_Icc.mpr (by
          have hmod_lo := Int.emod_nonneg (-n + h) (by omega : (p : ℤ) ≠ 0)
          have hmod_hi := Int.emod_lt_of_pos (-n + h) (by omega : 0 < (p : ℤ))
          omega)⟩)
      left_inv := fun ⟨m, ⟨k, hk⟩⟩ ↦ by
        rw [Finset.mem_Icc] at hk
        have heq : -(-((p : ℤ) * m + k)) + h = (p : ℤ) * m + (k + h) := by ring
        ext1
        · dsimp only
          rw [heq, Int.mul_add_ediv_left _ _ (by omega)]
          have hdiv0 : (k + h) / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
          omega
        · apply Subtype.ext
          dsimp only
          rw [heq, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod,
            Int.emod_eq_of_lt (by omega) (by omega)]
          ring
      right_inv := fun n ↦ by
        dsimp only
        have hdm := Int.mul_ediv_add_emod (-n + h) (p : ℤ)
        linarith }
  have hsum_all := (Equiv.prodComm ↥K ℤ).hasSum_iff.mpr
    ((e.hasSum_iff).mpr (hasSum_eulerProd_one ℤ))
  have hfiber : ∀ k : ↥K,
      HasSum (fun m : ℤ ↦ (-((p : ℤ) * m + k.1)).negOnePow •
          (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal (-((p : ℤ) * m + k.1)))
        (k.1.negOnePow • ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k.1 ^ 2 + k.1) / 2).toNat *
          ramanujanTheta
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k.1 + 1) * p) / 2).toNat)
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k.1 + 1) * p) / 2).toNat))) := by
    intro ⟨k, hk⟩
    have hk_bounds := Finset.mem_Icc.mp hk
    have hpos := cui_gu_theta_exp_pos hp hp5 hk_bounds.1 hk_bounds.2
    have ha0 : PowerSeries.constantCoeff
        (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat) = 0 := by
      have : ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat ≠ 0 := by omega
      simp [this]
    have hb0 : PowerSeries.constantCoeff
        (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) = 0 := by
      have : ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat ≠ 0 := by omega
      simp [this]
    have hinner := ((hasSum_ramanujanTheta ha0 hb0).mul_left
      ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat)).mul_left ((k.negOnePow : ℤ) : ℤ⟦X⟧)
    have hsmul : ((k.negOnePow : ℤ) : ℤ⟦X⟧) *
        ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
          ramanujanTheta
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat)) =
        k.negOnePow • ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
          ramanujanTheta
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
            (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat)) := by
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hsmul] at hinner
    refine hinner.congr_fun fun m ↦ ?_
    rw [← zsmul_eq_mul, ← Units.smul_def]
    dsimp only
    exact cui_gu_jacobiTerm_eq p hp hp5 hk_bounds.1 hk_bounds.2 m
  have hsumK := HasSum.prod_fiberwise hsum_all hfiber
  have heqK : eulerProd ℤ 1 =
      ∑ k ∈ K, k.negOnePow • ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
        ramanujanTheta
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat)) := by
    rw [← (hasSum_fintype _).unique hsumK]
    exact Finset.sum_coe_sort K fun k : ℤ ↦
      k.negOnePow • ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
        ramanujanTheta
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))
  set k₀ : ℤ := (pStar p - 1) / 6
  have hk₀_mem : k₀ ∈ K := pStar_sub_one_div_six_mem_Icc hp hp5
  rw [heqK, ← Finset.add_sum_erase K _ hk₀_mem, add_comm]
  congr 1
  have hk₀_exp : ((3 * k₀ ^ 2 + k₀) / 2).toNat = (p ^ 2 - 1) / 24 := by
    have h24 : 24 * ((3 * k₀ ^ 2 + k₀) / 2) = (p : ℤ) ^ 2 - 1 := by
      rw [twentyFour_mul_pent_neg k₀, six_mul_pStar_index_add_one hp hp5, pStar_sq p]
    have hcast := cast_sq_sub_one_div_twentyFour hp hp5
    have hint : ((3 * k₀ ^ 2 + k₀) / 2) = ((p : ℤ) ^ 2 - 1) / 24 := by omega
    rw [hint, ← hcast, Int.toNat_natCast]
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have heuler : eulerProd ℤ (p ^ 2) =
      ramanujanTheta (-(PowerSeries.X : ℤ⟦X⟧) ^ (p ^ 2))
        (-(PowerSeries.X : ℤ⟦X⟧) ^ (2 * p ^ 2)) := by
    calc eulerProd ℤ (p ^ 2)
        = PowerSeries.expand (p ^ 2) hp2_ne (eulerProd ℤ 1) := by
          rw [expand_eulerProd, Nat.mul_one]
      _ = PowerSeries.expand (p ^ 2) hp2_ne
            (ramanujanTheta (-PowerSeries.X : ℤ⟦X⟧) (-(PowerSeries.X : ℤ⟦X⟧) ^ 2)) := by
          rw [eulerProd_one_eq_ramanujanTheta]
      _ = ramanujanTheta (-(PowerSeries.X : ℤ⟦X⟧) ^ (p ^ 2))
            (-(PowerSeries.X : ℤ⟦X⟧) ^ (2 * p ^ 2)) := by
          rw [expand_ramanujanTheta hp2_ne (by simp) (by simp)]
          simp only [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul]
          rw [Nat.mul_comm (p ^ 2) 2]
  have htheta :
      ramanujanTheta
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k₀ + 1) * p) / 2).toNat)
          (-(PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k₀ + 1) * p) / 2).toNat) =
        eulerProd ℤ (p ^ 2) := by
    rw [heuler, six_mul_pStar_index_add_one hp hp5]
    rcases prime_mod_six_eq_one_or_five hp hp5 with h1 | h5
    · rw [pStar_of_mod_six_eq_one h1]
      have ha : ((3 * (p : ℤ) ^ 2 + (p : ℤ) * p) / 2).toNat = 2 * p ^ 2 := by
        have h' : (3 * (p : ℤ) ^ 2 + (p : ℤ) * p) / 2 = ((2 * p ^ 2 : ℕ) : ℤ) := by
          rw [show 3 * (p : ℤ) ^ 2 + (p : ℤ) * p = 2 * (2 * (p : ℤ) ^ 2) by ring,
            Int.mul_ediv_cancel_left _ (by norm_num)]
          push_cast; ring
        rw [h', Int.toNat_natCast]
      have hb : ((3 * (p : ℤ) ^ 2 - (p : ℤ) * p) / 2).toNat = p ^ 2 := by
        have h' : (3 * (p : ℤ) ^ 2 - (p : ℤ) * p) / 2 = ((p ^ 2 : ℕ) : ℤ) := by
          rw [show 3 * (p : ℤ) ^ 2 - (p : ℤ) * p = 2 * ((p : ℤ) ^ 2) by ring,
            Int.mul_ediv_cancel_left _ (by norm_num)]
          push_cast; ring
        rw [h', Int.toNat_natCast]
      rw [ha, hb, ramanujanTheta_comm]
    · rw [pStar_of_mod_six_eq_five h5]
      have ha : ((3 * (p : ℤ) ^ 2 + -(p : ℤ) * p) / 2).toNat = p ^ 2 := by
        have h' : (3 * (p : ℤ) ^ 2 + -(p : ℤ) * p) / 2 = ((p ^ 2 : ℕ) : ℤ) := by
          rw [show 3 * (p : ℤ) ^ 2 + -(p : ℤ) * p = 2 * ((p : ℤ) ^ 2) by ring,
            Int.mul_ediv_cancel_left _ (by norm_num)]
          push_cast; ring
        rw [h', Int.toNat_natCast]
      have hb : ((3 * (p : ℤ) ^ 2 - -(p : ℤ) * p) / 2).toNat = 2 * p ^ 2 := by
        have h' : (3 * (p : ℤ) ^ 2 - -(p : ℤ) * p) / 2 = ((2 * p ^ 2 : ℕ) : ℤ) := by
          rw [show 3 * (p : ℤ) ^ 2 - -(p : ℤ) * p = 2 * (2 * (p : ℤ) ^ 2) by ring,
            Int.mul_ediv_cancel_left _ (by norm_num)]
          push_cast; ring
        rw [h', Int.toNat_natCast]
      rw [ha, hb]
  rw [hk₀_exp, htheta]

/-- **Cui–Gu $p$-dissection of $f_1$**: for every prime $p \ge 5$ and every commutative ring $R$,
$f_1$ decomposes into $\sum_{k = -(p-1)/2,\ k \ne (p^*-1)/6}^{(p-1)/2} (-1)^k X^{(3k^2+k)/2}
f(-X^{(3p^2+(6k+1)p)/2}, -X^{(3p^2-(6k+1)p)/2}) + (-1)^{(p^*-1)/6} X^{(p^2-1)/24} f_{p^2}$. -/
theorem eulerProd_one_eq_cui_gu_dissection (R : Type*) [CommRing R]
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    eulerProd R 1 =
      (∑ k ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase ((pStar p - 1) / 6),
        k.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat *
          ramanujanTheta
            (-(PowerSeries.X : R⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
            (-(PowerSeries.X : R⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))) +
      ((pStar p - 1) / 6).negOnePow •
        ((PowerSeries.X : R⟦X⟧) ^ ((p ^ 2 - 1) / 24) * eulerProd R (p ^ 2)) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (eulerProd_one_eq_cui_gu_dissection_int hp hp5)
  simpa only [map_eulerProd, map_add, map_sum, map_mul, map_pow, map_neg, map_ramanujanTheta,
    PowerSeries.map_X, Units.smul_def, map_zsmul] using h

end CuiGuDissection

end Papers.arxiv_2104_05303
