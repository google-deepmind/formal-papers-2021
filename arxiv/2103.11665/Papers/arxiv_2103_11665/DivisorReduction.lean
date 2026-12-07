module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Set.Lattice.Indexed
public import Papers.arxiv_2103_11665.SquareField

/-!
# Reduction of Valid Divisor Pairs to Canonical Odd-Divisor Pairs

This module formalizes the full divisor-pair reduction in `namespace Papers.arxiv_2103_11665`
covering **both** `r ≡ 1 (mod 4)` and `r ≡ 3 (mod 4)` and **both** code-length families (`n` and
`n + 2`), eliminating duplicate lengths by reducing every valid pair `(a, b) ∈ validDivisorPairs r`
to `(u * (r + 1), v * (r - 1))` with odd divisors `u ∣ r - 1` and `v ∣ r + 1`.

## Main declarations

* `Papers.arxiv_2103_11665.validDivisorPairs`,
  `Papers.arxiv_2103_11665.mem_validDivisorPairs`: full parameter-pair set `I_q` for `q = r ^ 2`
  covering both `r % 4 = 1 ∧ a % 4 = 2` and `r % 4 = 3 ∧ b % 4 = 2`.
* `Papers.arxiv_2103_11665.constructedLengthsFamilyOne`,
  `Papers.arxiv_2103_11665.constructedLengthsFamilyTwo`,
  `Papers.arxiv_2103_11665.constructedLengths`: full length set `L_{(a, b)}` produced by both
  length-`n` and length-`(n + 2)` families in both `r % 4` congruences.
* `Papers.arxiv_2103_11665.canonicalDivisorPairs`,
  `Papers.arxiv_2103_11665.mem_canonicalDivisorPairs`: canonical subset
  `U × V = { (u(r + 1), v(r - 1)) | Odd u, u ∣ r - 1, Odd v, v ∣ r + 1 }`.
* `Papers.arxiv_2103_11665.constructedLengthsFamilyOne_subset_canonical`,
  `Papers.arxiv_2103_11665.constructedLengthsFamilyTwo_subset_canonical`,
  `Papers.arxiv_2103_11665.constructedLengths_subset_canonical`: canonical inclusion
  (Proposition 1) for both families and their union across both `r % 4 = 1` and `r % 4 = 3`.
* `Papers.arxiv_2103_11665.biUnion_constructedLengths_eq_oddDivisors`: reduction of the union over
  all valid divisor pairs to canonical odd-divisor pairs (Proposition 2).

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`, Sec. 3):
  * Proposition 1: `constructedLengths_subset_canonical` (together with family-wise refinements
    `constructedLengthsFamilyOne_subset_canonical` and
    `constructedLengthsFamilyTwo_subset_canonical`).
  * Proposition 2: `biUnion_constructedLengths_eq_oddDivisors` (together with family-wise union
    identities).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11665

/-! ### 1. Valid Divisor Pairs, Constructed Lengths, and Canonical Odd-Divisor Pairs -/

/-- Full set `I_q` of valid divisor pairs `(a, b)` for `q = r ^ 2`, covering both
`r % 4 = 1 ∧ a % 4 = 2` and `r % 4 = 3 ∧ b % 4 = 2`. -/
def validDivisorPairs (r : ℕ) : Set (ℕ × ℕ) :=
  { p | p.1 ∣ r ^ 2 - 1 ∧ p.2 ∣ r ^ 2 - 1 ∧ Even p.1 ∧ Even p.2 ∧
        ((r % 4 = 1 ∧ p.1 % 4 = 2) ∨ (r % 4 = 3 ∧ p.2 % 4 = 2)) ∧
        2 * p.1 ∣ p.2 * (r + 1) ∧ 2 * p.2 ∣ p.1 * (r - 1) }

/-- Explicit membership characterization for `validDivisorPairs`. -/
@[simp]
theorem mem_validDivisorPairs {r a b : ℕ} :
    (a, b) ∈ validDivisorPairs r ↔
      a ∣ r ^ 2 - 1 ∧ b ∣ r ^ 2 - 1 ∧ Even a ∧ Even b ∧
        ((r % 4 = 1 ∧ a % 4 = 2) ∨ (r % 4 = 3 ∧ b % 4 = 2)) ∧
        2 * a ∣ b * (r + 1) ∧ 2 * b ∣ a * (r - 1) := Iff.rfl

/-- Lengths `n = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b)` produced by the length-`n`
constructions for a given divisor pair `(a, b)`. -/
def constructedLengthsFamilyOne (r a b : ℕ) : Set ℕ :=
  { n | ∃ s t : ℕ, 1 ≤ s ∧ s ≤ a / Nat.gcd a b ∧ 1 ≤ t ∧ t ≤ b / Nat.gcd a b ∧
        ((r % 4 = 1 ∧ Even s) ∨ (r % 4 = 3 ∧ Odd (((r + 1) * b / (2 * a)) * s ^ 2))) ∧
        n = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) }

/-- Explicit membership characterization for `constructedLengthsFamilyOne`. -/
@[simp]
theorem mem_constructedLengthsFamilyOne {r a b n : ℕ} :
    n ∈ constructedLengthsFamilyOne r a b ↔
      ∃ s t : ℕ, 1 ≤ s ∧ s ≤ a / Nat.gcd a b ∧ 1 ≤ t ∧ t ≤ b / Nat.gcd a b ∧
        ((r % 4 = 1 ∧ Even s) ∨ (r % 4 = 3 ∧ Odd (((r + 1) * b / (2 * a)) * s ^ 2))) ∧
        n = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) := Iff.rfl

/-- Lengths `n + 2 = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2` produced by the
length-`(n + 2)` constructions for a given divisor pair `(a, b)`. -/
def constructedLengthsFamilyTwo (r a b : ℕ) : Set ℕ :=
  { n | ∃ s t : ℕ, 1 ≤ s ∧ s ≤ a / Nat.gcd a b ∧ 1 ≤ t ∧ t ≤ b / Nat.gcd a b ∧
        ((r % 4 = 1 ∧ Odd s) ∨ (r % 4 = 3 ∧ Even (((r + 1) * b / (2 * a)) * s ^ 2))) ∧
        n = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2 }

/-- Explicit membership characterization for `constructedLengthsFamilyTwo`. -/
@[simp]
theorem mem_constructedLengthsFamilyTwo {r a b n : ℕ} :
    n ∈ constructedLengthsFamilyTwo r a b ↔
      ∃ s t : ℕ, 1 ≤ s ∧ s ≤ a / Nat.gcd a b ∧ 1 ≤ t ∧ t ≤ b / Nat.gcd a b ∧
        ((r % 4 = 1 ∧ Odd s) ∨ (r % 4 = 3 ∧ Even (((r + 1) * b / (2 * a)) * s ^ 2))) ∧
        n = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2 := Iff.rfl

/-- Full set `L_{(a, b)}` of MDS self-dual code lengths produced by all four families for a given
divisor pair `(a, b)`. -/
def constructedLengths (r a b : ℕ) : Set ℕ :=
  constructedLengthsFamilyOne r a b ∪ constructedLengthsFamilyTwo r a b

/-- Explicit membership characterization for `constructedLengths`. -/
@[simp]
theorem mem_constructedLengths {r a b n : ℕ} :
    n ∈ constructedLengths r a b ↔
      n ∈ constructedLengthsFamilyOne r a b ∨ n ∈ constructedLengthsFamilyTwo r a b := Iff.rfl

/-- Canonical subset `U × V` consisting of pairs `(u * (r + 1), v * (r - 1))` where `u` is an odd
divisor of `r - 1` and `v` is an odd divisor of `r + 1`. -/
def canonicalDivisorPairs (r : ℕ) : Set (ℕ × ℕ) :=
  { p | ∃ u v : ℕ, Odd u ∧ u ∣ r - 1 ∧ Odd v ∧ v ∣ r + 1 ∧
        p = (u * (r + 1), v * (r - 1)) }

/-- Explicit membership characterization for `canonicalDivisorPairs`. -/
@[simp]
theorem mem_canonicalDivisorPairs {r a b : ℕ} :
    (a, b) ∈ canonicalDivisorPairs r ↔
      ∃ u v : ℕ, Odd u ∧ u ∣ r - 1 ∧ Odd v ∧ v ∣ r + 1 ∧
        (a, b) = (u * (r + 1), v * (r - 1)) := Iff.rfl

/-! ### 2. Arithmetic Decomposition and Canonical Reduction -/

private lemma coprime_half_sub_one_half_add_one {r : ℕ} (hr : Odd r) :
    Nat.Coprime ((r - 1) / 2) ((r + 1) / 2) := by
  rcases hr with ⟨k, rfl⟩
  have h1 : (2 * k + 1 - 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, h2]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)

private lemma gcd_eq_two_mul_u_v {r a b : ℕ} (hr : Odd r)
    (hg_dvd_sq : Nat.gcd a b ∣ r ^ 2 - 1) (ha_even : Even a) (hb_even : Even b)
    (hg_not4 : ¬ (4 ∣ Nat.gcd a b)) :
    let g := Nat.gcd a b
    let u := Nat.gcd g (r - 1) / 2
    let v := Nat.gcd g (r + 1) / 2
    g = 2 * u * v ∧ Odd u ∧ u ∣ (r - 1) / 2 ∧ Odd v ∧ v ∣ (r + 1) / 2 ∧
      Nat.gcd (u * (r + 1)) (v * (r - 1)) = 2 * u * v := by
  intro g u v
  have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
  have h2b : 2 ∣ b := even_iff_two_dvd.mp hb_even
  have h2g : 2 ∣ g := Nat.dvd_gcd h2a h2b
  have hg_half_odd : Odd (g / 2) := by
    rcases h2g with ⟨m, hm⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · exfalso; exact hg_not4 ⟨k, by omega⟩
    · have : g / 2 = m := by omega
      rwa [this]
  have h2_rm1 : 2 ∣ r - 1 := by rcases hr with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have h2_rp1 : 2 ∣ r + 1 := by rcases hr with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hu_eq : u = Nat.gcd (g / 2) ((r - 1) / 2) := by
    dsimp only [u]
    have hg2 : g = 2 * (g / 2) := (Nat.mul_div_cancel' h2g).symm
    have hr2 : r - 1 = 2 * ((r - 1) / 2) := (Nat.mul_div_cancel' h2_rm1).symm
    conv_lhs => rw [hg2, hr2, Nat.gcd_mul_left, Nat.mul_div_cancel_left _ two_pos]
  have hv_eq : v = Nat.gcd (g / 2) ((r + 1) / 2) := by
    dsimp only [v]
    have hg2 : g = 2 * (g / 2) := (Nat.mul_div_cancel' h2g).symm
    have hr2 : r + 1 = 2 * ((r + 1) / 2) := (Nat.mul_div_cancel' h2_rp1).symm
    conv_lhs => rw [hg2, hr2, Nat.gcd_mul_left, Nat.mul_div_cancel_left _ two_pos]
  have hu_dvd_g2 : u ∣ g / 2 := hu_eq ▸ Nat.gcd_dvd_left _ _
  have hu_dvd_rm : u ∣ (r - 1) / 2 := hu_eq ▸ Nat.gcd_dvd_right _ _
  have hv_dvd_g2 : v ∣ g / 2 := hv_eq ▸ Nat.gcd_dvd_left _ _
  have hv_dvd_rp : v ∣ (r + 1) / 2 := hv_eq ▸ Nat.gcd_dvd_right _ _
  have hu_odd : Odd u := Odd.of_dvd_nat hg_half_odd hu_dvd_g2
  have hv_odd : Odd v := Odd.of_dvd_nat hg_half_odd hv_dvd_g2
  have hcop_rm_rp : Nat.Coprime ((r - 1) / 2) ((r + 1) / 2) :=
    coprime_half_sub_one_half_add_one hr
  have hsq_eq : r ^ 2 - 1 = 2 * (2 * (((r - 1) / 2) * ((r + 1) / 2))) := by
    have h1 : 2 * ((r - 1) / 2) = r - 1 := Nat.mul_div_cancel' h2_rm1
    have h2 : 2 * ((r + 1) / 2) = r + 1 := Nat.mul_div_cancel' h2_rp1
    have h3 : r ^ 2 - 1 = (r - 1) * (r + 1) := by
      simpa [mul_comm] using Nat.sq_sub_sq r 1
    calc r ^ 2 - 1 = (2 * ((r - 1) / 2)) * (2 * ((r + 1) / 2)) := by rw [h1, h2, ← h3]
      _ = 2 * (2 * (((r - 1) / 2) * ((r + 1) / 2))) := by ring
  have hg2_dvd_two_mul : g / 2 ∣ 2 * (((r - 1) / 2) * ((r + 1) / 2)) := by
    have hmul : 2 * (g / 2) ∣ 2 * (2 * (((r - 1) / 2) * ((r + 1) / 2))) := by
      rwa [Nat.mul_div_cancel' h2g, ← hsq_eq]
    exact (Nat.mul_dvd_mul_iff_left two_pos).mp hmul
  have hcop_g2_2 : Nat.Coprime (g / 2) 2 := Nat.coprime_two_right.mpr hg_half_odd
  have hg2_dvd_prod : g / 2 ∣ ((r - 1) / 2) * ((r + 1) / 2) :=
    hcop_g2_2.dvd_of_dvd_mul_left hg2_dvd_two_mul
  have hg2_eq_uv : g / 2 = u * v := by
    rw [hu_eq, hv_eq]
    exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop_rm_rp).mpr hg2_dvd_prod).symm
  have hg_eq : g = 2 * u * v := by
    calc g = 2 * (g / 2) := (Nat.mul_div_cancel' h2g).symm
      _ = 2 * u * v := by rw [hg2_eq_uv]; ring
  have hgcd_can : Nat.gcd (u * (r + 1)) (v * (r - 1)) = 2 * u * v := by
    have hr_m : r - 1 = 2 * u * (((r - 1) / 2) / u) := by
      calc r - 1 = 2 * ((r - 1) / 2) := (Nat.mul_div_cancel' h2_rm1).symm
        _ = 2 * (u * (((r - 1) / 2) / u)) := by rw [Nat.mul_div_cancel' hu_dvd_rm]
        _ = 2 * u * (((r - 1) / 2) / u) := by ring
    have hr_p : r + 1 = 2 * v * (((r + 1) / 2) / v) := by
      calc r + 1 = 2 * ((r + 1) / 2) := (Nat.mul_div_cancel' h2_rp1).symm
        _ = 2 * (v * (((r + 1) / 2) / v)) := by rw [Nat.mul_div_cancel' hv_dvd_rp]
        _ = 2 * v * (((r + 1) / 2) / v) := by ring
    have h_urp : u * (r + 1) = (2 * u * v) * (((r + 1) / 2) / v) := by
      conv_lhs => rw [hr_p]
      ring
    have h_vrm : v * (r - 1) = (2 * u * v) * (((r - 1) / 2) / u) := by
      conv_lhs => rw [hr_m]
      ring
    have hcop_quot : Nat.Coprime (((r + 1) / 2) / v) (((r - 1) / 2) / u) := by
      have hd1 : ((r + 1) / 2) / v ∣ (r + 1) / 2 := Nat.div_dvd_of_dvd hv_dvd_rp
      have hd2 : ((r - 1) / 2) / u ∣ (r - 1) / 2 := Nat.div_dvd_of_dvd hu_dvd_rm
      exact (hcop_rm_rp.symm.coprime_dvd_left hd1).coprime_dvd_right hd2
    rw [h_urp, h_vrm, Nat.gcd_mul_left, hcop_quot.gcd_eq_one, mul_one]
  exact ⟨hg_eq, hu_odd, hu_dvd_rm, hv_odd, hv_dvd_rp, hgcd_can⟩

private lemma validDivisorPair_decomp {r a b : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (hab : (a, b) ∈ validDivisorPairs r) :
    let g := Nat.gcd a b
    let u := Nat.gcd g (r - 1) / 2
    let v := Nat.gcd g (r + 1) / 2
    let a' := a / g
    let b' := b / g
    (u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r ∧
      Odd u ∧ u ∣ r - 1 ∧ Odd v ∧ v ∣ r + 1 ∧
      Nat.gcd (u * (r + 1)) (v * (r - 1)) = 2 * u * v ∧
      0 < a ∧ 0 < b ∧
      ∃ ka kb : ℕ, 1 ≤ ka ∧ 1 ≤ kb ∧
        a' * ka = u * (r + 1) / (2 * u * v) ∧
        b' * kb = v * (r - 1) / (2 * u * v) ∧
        (r ^ 2 - 1) / a = ka * ((r ^ 2 - 1) / (u * (r + 1))) ∧
        (r ^ 2 - 1) / b = kb * ((r ^ 2 - 1) / (v * (r - 1))) ∧
        (r % 4 = 1 → Odd ka) ∧
        (r % 4 = 3 →
          Odd kb ∧
          (r + 1) * b / (2 * a) = v * b' * ka ∧
          (r + 1) * (v * (r - 1)) / (2 * (u * (r + 1))) = v * b' * kb) := by
  intro g u v a' b'
  rw [mem_validDivisorPairs] at hab
  rcases hab with ⟨ha, hb, ha_even, hb_even, hmod, h2a, h2b⟩
  have hsq_pos : 0 < r ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hsq_pos
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hsq_pos
  have hg_dvd_sq : g ∣ r ^ 2 - 1 := (Nat.gcd_dvd_left a b).trans ha
  have hg_not4 : ¬ (4 ∣ g) := by
    intro h4g
    rcases hmod with ⟨_, ha4⟩ | ⟨_, hb4⟩
    · have h4a : 4 ∣ a := h4g.trans (Nat.gcd_dvd_left a b)
      omega
    · have h4b : 4 ∣ b := h4g.trans (Nat.gcd_dvd_right a b)
      omega
  obtain ⟨hg_eq, hu_odd, hu_dvd_rm, hv_odd, hv_dvd_rp, hgcd_can⟩ :=
    gcd_eq_two_mul_u_v hr hg_dvd_sq ha_even hb_even hg_not4
  change g = 2 * u * v at hg_eq
  change Odd u at hu_odd
  change Odd v at hv_odd
  have h2_rm1 : 2 ∣ r - 1 := ⟨(r - 1) / 2, by omega⟩
  have h2_rp1 : 2 ∣ r + 1 := ⟨(r + 1) / 2, by omega⟩
  have h2u_rm : 2 * u ∣ r - 1 := by
    calc 2 * u ∣ 2 * ((r - 1) / 2) := Nat.mul_dvd_mul_left 2 hu_dvd_rm
      _ = r - 1 := Nat.mul_div_cancel' h2_rm1
  have h2v_rp : 2 * v ∣ r + 1 := by
    calc 2 * v ∣ 2 * ((r + 1) / 2) := Nat.mul_dvd_mul_left 2 hv_dvd_rp
      _ = r + 1 := Nat.mul_div_cancel' h2_rp1
  have hsq_eq : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq r 1
  have hcan_mem : (u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r := by
    rw [mem_validDivisorPairs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsq_eq]
      exact Nat.mul_dvd_mul_right ((dvd_mul_left u 2).trans h2u_rm) (r + 1)
    · rw [hsq_eq, mul_comm (r - 1) (r + 1)]
      exact Nat.mul_dvd_mul_right ((dvd_mul_left v 2).trans h2v_rp) (r - 1)
    · exact (even_iff_two_dvd.mpr h2_rp1).mul_left u
    · exact (even_iff_two_dvd.mpr h2_rm1).mul_left v
    · rcases hmod with ⟨hr4, _⟩ | ⟨hr4, _⟩
      · left
        refine ⟨hr4, ?_⟩
        have hrp4 : (r + 1) % 4 = 2 := by omega
        have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by rcases hu_odd with ⟨m, hm⟩; omega
        rw [Nat.mul_mod, hrp4]
        rcases hu4 with h4 | h4 <;> simp [h4]
      · right
        refine ⟨hr4, ?_⟩
        have hrm4 : (r - 1) % 4 = 2 := by omega
        have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by rcases hv_odd with ⟨m, hm⟩; omega
        rw [Nat.mul_mod, hrm4]
        rcases hv4 with h4 | h4 <;> simp [h4]
    · rw [← mul_assoc]
      exact Nat.mul_dvd_mul_right (h2u_rm.trans (dvd_mul_left (r - 1) v)) (r + 1)
    · rw [← mul_assoc]
      exact Nat.mul_dvd_mul_right (h2v_rp.trans (dvd_mul_left (r + 1) u)) (r - 1)
  have hu_rm : u ∣ r - 1 := hu_dvd_rm.trans (Nat.div_dvd_of_dvd h2_rm1)
  have hv_rp : v ∣ r + 1 := hv_dvd_rp.trans (Nat.div_dvd_of_dvd h2_rp1)
  have hu0 : 0 < u := by rcases hu_odd with ⟨m, hm⟩; omega
  have hv0 : 0 < v := by rcases hv_odd with ⟨m, hm⟩; omega
  have hg0 : 0 < g := by rw [hg_eq]; positivity
  have ha_eq : a = a' * (2 * u * v) := by
    dsimp only [a']
    rw [← hg_eq, Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
  have hb_eq : b = b' * (2 * u * v) := by
    dsimp only [b']
    rw [← hg_eq, Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
  have hcop_ab : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg0
  have hcop_rm_rp : Nat.Coprime ((r - 1) / 2) ((r + 1) / 2) :=
    coprime_half_sub_one_half_add_one hr
  have ha'_dvd_rp : a' ∣ (r + 1) / 2 := by
    have hd : (2 * u * v * 2) * a' ∣ (2 * u * v * 2) * (b' * ((r + 1) / 2)) := by
      have hL : (2 * u * v * 2) * a' = 2 * a := by rw [ha_eq]; ring
      have hR : (2 * u * v * 2) * (b' * ((r + 1) / 2)) = b * (r + 1) := by
        calc (2 * u * v * 2) * (b' * ((r + 1) / 2))
            = (b' * (2 * u * v)) * (2 * ((r + 1) / 2)) := by ring
          _ = b * (r + 1) := by rw [← hb_eq, Nat.mul_div_cancel' h2_rp1]
      rwa [hL, hR]
    exact hcop_ab.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hd)
  have hb'_dvd_rm : b' ∣ (r - 1) / 2 := by
    have hd : (2 * u * v * 2) * b' ∣ (2 * u * v * 2) * (a' * ((r - 1) / 2)) := by
      have hL : (2 * u * v * 2) * b' = 2 * b := by rw [hb_eq]; ring
      have hR : (2 * u * v * 2) * (a' * ((r - 1) / 2)) = a * (r - 1) := by
        calc (2 * u * v * 2) * (a' * ((r - 1) / 2))
            = (a' * (2 * u * v)) * (2 * ((r - 1) / 2)) := by ring
          _ = a * (r - 1) := by rw [← ha_eq, Nat.mul_div_cancel' h2_rm1]
      rwa [hL, hR]
    exact hcop_ab.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hd)
  have hsq_four : r ^ 2 - 1 = 4 * (((r - 1) / 2) * ((r + 1) / 2)) := by
    have h1 : 2 * ((r - 1) / 2) = r - 1 := Nat.mul_div_cancel' h2_rm1
    have h2 : 2 * ((r + 1) / 2) = r + 1 := Nat.mul_div_cancel' h2_rp1
    calc r ^ 2 - 1 = (2 * ((r - 1) / 2)) * (2 * ((r + 1) / 2)) := by rw [h1, h2, ← hsq_eq]
      _ = 4 * (((r - 1) / 2) * ((r + 1) / 2)) := by ring
  have h2a_sq : 2 * a ∣ r ^ 2 - 1 := by
    rcases hmod with ⟨_, ha4⟩ | ⟨hr4, hb4⟩
    · exact (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr ha ha4).1
    · exact (two_mul_a_dvd_sq_sub_one_of_mod_four_eq_three hr4 hb4 ha h2a).1
  have h2b_sq : 2 * b ∣ r ^ 2 - 1 := by
    rcases hmod with ⟨hr4, ha4⟩ | ⟨_, hb4⟩
    · exact (two_mul_b_dvd_sq_sub_one_of_mod_four_eq_one hr4 ha4 hb h2b).1
    · exact (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr hb hb4).1
  have ha'v_dvd_rp : a' * v ∣ (r + 1) / 2 := by
    have hd : (4 * u) * (a' * v) ∣ (4 * u) * ((((r - 1) / 2) / u) * ((r + 1) / 2)) := by
      have hL : (4 * u) * (a' * v) = 2 * a := by rw [ha_eq]; ring
      have hR : (4 * u) * ((((r - 1) / 2) / u) * ((r + 1) / 2)) = r ^ 2 - 1 := by
        calc (4 * u) * ((((r - 1) / 2) / u) * ((r + 1) / 2))
            = 4 * ((u * (((r - 1) / 2) / u)) * ((r + 1) / 2)) := by ring
          _ = r ^ 2 - 1 := by rw [Nat.mul_div_cancel' hu_dvd_rm, ← hsq_four]
      rwa [hL, hR]
    have hd' : a' * v ∣ (((r - 1) / 2) / u) * ((r + 1) / 2) :=
      (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd
    have hcop_av : Nat.Coprime (a' * v) (((r - 1) / 2) / u) := by
      have hc1 : Nat.Coprime a' ((r - 1) / 2) := hcop_rm_rp.symm.coprime_dvd_left ha'_dvd_rp
      have hc2 : Nat.Coprime v ((r - 1) / 2) := hcop_rm_rp.symm.coprime_dvd_left hv_dvd_rp
      exact (hc1.mul_left hc2).coprime_dvd_right (Nat.div_dvd_of_dvd hu_dvd_rm)
    exact hcop_av.dvd_of_dvd_mul_left hd'
  have hb'u_dvd_rm : b' * u ∣ (r - 1) / 2 := by
    have hd : (4 * v) * (b' * u) ∣ (4 * v) * ((((r + 1) / 2) / v) * ((r - 1) / 2)) := by
      have hL : (4 * v) * (b' * u) = 2 * b := by rw [hb_eq]; ring
      have hR : (4 * v) * ((((r + 1) / 2) / v) * ((r - 1) / 2)) = r ^ 2 - 1 := by
        calc (4 * v) * ((((r + 1) / 2) / v) * ((r - 1) / 2))
            = 4 * (((r - 1) / 2) * (v * (((r + 1) / 2) / v))) := by ring
          _ = r ^ 2 - 1 := by rw [Nat.mul_div_cancel' hv_dvd_rp, ← hsq_four]
      rwa [hL, hR]
    have hd' : b' * u ∣ (((r + 1) / 2) / v) * ((r - 1) / 2) :=
      (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd
    have hcop_bu : Nat.Coprime (b' * u) (((r + 1) / 2) / v) := by
      have hc1 : Nat.Coprime b' ((r + 1) / 2) := hcop_rm_rp.coprime_dvd_left hb'_dvd_rm
      have hc2 : Nat.Coprime u ((r + 1) / 2) := hcop_rm_rp.coprime_dvd_left hu_dvd_rm
      exact (hc1.mul_left hc2).coprime_dvd_right (Nat.div_dvd_of_dvd hv_dvd_rp)
    exact hcop_bu.dvd_of_dvd_mul_left hd'
  let ka := ((r + 1) / 2) / (a' * v)
  let kb := ((r - 1) / 2) / (b' * u)
  have hka_mul : a' * v * ka = (r + 1) / 2 := Nat.mul_div_cancel' ha'v_dvd_rp
  have hkb_mul : b' * u * kb = (r - 1) / 2 := Nat.mul_div_cancel' hb'u_dvd_rm
  have hka_pos : 1 ≤ ka := by
    rcases Nat.eq_zero_or_pos ka with h0 | hpos
    · exfalso
      have : (r + 1) / 2 = 0 := by rw [← hka_mul, h0, mul_zero]
      omega
    · exact hpos
  have hkb_pos : 1 ≤ kb := by
    rcases Nat.eq_zero_or_pos kb with h0 | hpos
    · exfalso
      have : (r - 1) / 2 = 0 := by rw [← hkb_mul, h0, mul_zero]
      omega
    · exact hpos
  have ha_ka : a * ka = u * (r + 1) := by
    calc a * ka = 2 * u * (a' * v * ka) := by rw [ha_eq]; ring
      _ = u * (2 * ((r + 1) / 2)) := by rw [hka_mul]; ring
      _ = u * (r + 1) := by rw [Nat.mul_div_cancel' h2_rp1]
  have hb_kb : b * kb = v * (r - 1) := by
    calc b * kb = 2 * v * (b' * u * kb) := by rw [hb_eq]; ring
      _ = v * (2 * ((r - 1) / 2)) := by rw [hkb_mul]; ring
      _ = v * (r - 1) := by rw [Nat.mul_div_cancel' h2_rm1]
  refine ⟨hcan_mem, hu_odd, hu_rm, hv_odd, hv_rp, hgcd_can, ha0, hb0, ka, kb,
    hka_pos, hkb_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * u * v)
    have hdiv : (2 * u * v) * (u * (r + 1) / (2 * u * v)) = u * (r + 1) := by
      rw [← ha_ka, ha_eq]
      exact Nat.mul_div_cancel' ⟨a' * ka, by ring⟩
    rw [hdiv, ← ha_ka, ha_eq]
    ring
  · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * u * v)
    have hdiv : (2 * u * v) * (v * (r - 1) / (2 * u * v)) = v * (r - 1) := by
      rw [← hb_kb, hb_eq]
      exact Nat.mul_div_cancel' ⟨b' * kb, by ring⟩
    rw [hdiv, ← hb_kb, hb_eq]
    ring
  · apply Nat.eq_of_mul_eq_mul_left ha0
    rw [Nat.mul_div_cancel' ha, ← mul_assoc, ha_ka, Nat.mul_div_cancel' hcan_mem.1]
  · apply Nat.eq_of_mul_eq_mul_left hb0
    rw [Nat.mul_div_cancel' hb, ← mul_assoc, hb_kb, Nat.mul_div_cancel' hcan_mem.2.1]
  · intro hr4
    have hrp_odd : Odd ((r + 1) / 2) := ⟨(r + 1) / 4, by omega⟩
    exact Odd.of_dvd_nat hrp_odd ⟨a' * v, by rw [← hka_mul]; ring⟩
  · intro hr4
    have hrm_odd : Odd ((r - 1) / 2) := ⟨(r - 1) / 4, by omega⟩
    have hkb_odd : Odd kb := Odd.of_dvd_nat hrm_odd ⟨b' * u, by rw [← hkb_mul]; ring⟩
    have hrp_eq : r + 1 = 2 * (a' * v * ka) := by rw [hka_mul, Nat.mul_div_cancel' h2_rp1]
    have hrm_eq : r - 1 = 2 * (b' * u * kb) := by rw [hkb_mul, Nat.mul_div_cancel' h2_rm1]
    have hratio_old : (r + 1) * b / (2 * a) = v * b' * ka := by
      have hnum : (r + 1) * b = (2 * a) * (v * b' * ka) := by
        rw [hrp_eq, ha_eq, hb_eq]
        ring
      rw [hnum, Nat.mul_div_cancel_left _ (by positivity)]
    have hratio_new : (r + 1) * (v * (r - 1)) / (2 * (u * (r + 1))) = v * b' * kb := by
      have hnum : (r + 1) * (v * (r - 1)) = (2 * (u * (r + 1))) * (v * b' * kb) := by
        rw [hrm_eq]
        ring
      rw [hnum, Nat.mul_div_cancel_left _ (by positivity)]
    exact ⟨hkb_odd, hratio_old, hratio_new⟩

/-! ### 3. Canonical Reduction for Both Families (Propositions 1 and 2) -/

/-- Canonical divisor-pair inclusion for the length-`n` family across both `r % 4 = 1` and
`r % 4 = 3`:
`constructedLengthsFamilyOne r a b ⊆ constructedLengthsFamilyOne r (u*(r+1)) (v*(r-1))`. -/
theorem constructedLengthsFamilyOne_subset_canonical {r a b : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (hab : (a, b) ∈ validDivisorPairs r) :
    let u := Nat.gcd (Nat.gcd a b) (r - 1) / 2
    let v := Nat.gcd (Nat.gcd a b) (r + 1) / 2
    (u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r ∧
      constructedLengthsFamilyOne r a b ⊆
        constructedLengthsFamilyOne r (u * (r + 1)) (v * (r - 1)) := by
  intro u v
  obtain ⟨hcan_mem, _, _, _, _, hgcd_can, _, _, ka, kb, hka_pos, hkb_pos,
    ha_bound, hb_bound, hdiv_a, hdiv_b, _, hr3_prop⟩ :=
    validDivisorPair_decomp hr hr1 hab
  refine ⟨hcan_mem, ?_⟩
  intro n hn
  rw [mem_constructedLengthsFamilyOne] at hn ⊢
  obtain ⟨s', t', hs1, hs', ht1, ht', hcond, rfl⟩ := hn
  refine ⟨s' * ka, t' * kb, Nat.mul_le_mul hs1 hka_pos, ?_, Nat.mul_le_mul ht1 hkb_pos, ?_, ?_, ?_⟩
  · rw [hgcd_can, ← ha_bound]
    exact Nat.mul_le_mul_right ka hs'
  · rw [hgcd_can, ← hb_bound]
    exact Nat.mul_le_mul_right kb ht'
  · rcases hcond with ⟨hr4, hs'_even⟩ | ⟨hr4, hodd'⟩
    · exact Or.inl ⟨hr4, hs'_even.mul_right ka⟩
    · right
      refine ⟨hr4, ?_⟩
      obtain ⟨hkb_odd, hratio_old, hratio_new⟩ := hr3_prop hr4
      rw [hratio_old] at hodd'
      rw [hratio_new]
      have hX : Odd (v * (b / Nat.gcd a b) * s' ^ 2) := by
        have hdecomp : v * (b / Nat.gcd a b) * ka * s' ^ 2 =
            (v * (b / Nat.gcd a b) * s' ^ 2) * ka := by ring
        rw [hdecomp] at hodd'
        exact (Nat.odd_mul.mp hodd').1
      have hka_odd : Odd ka := by
        have hdecomp : v * (b / Nat.gcd a b) * ka * s' ^ 2 =
            (v * (b / Nat.gcd a b) * s' ^ 2) * ka := by ring
        rw [hdecomp] at hodd'
        exact (Nat.odd_mul.mp hodd').2
      have hprod : v * (b / Nat.gcd a b) * kb * (s' * ka) ^ 2 =
          (v * (b / Nat.gcd a b) * s' ^ 2) * (kb * ka ^ 2) := by ring
      rw [hprod]
      exact hX.mul (hkb_odd.mul hka_odd.pow)
  · rw [hdiv_a, hdiv_b]
    ring

/-- Canonical divisor-pair inclusion for the length-`(n + 2)` family across both `r % 4 = 1` and
`r % 4 = 3`:
`constructedLengthsFamilyTwo r a b ⊆ constructedLengthsFamilyTwo r (u*(r+1)) (v*(r-1))`. -/
theorem constructedLengthsFamilyTwo_subset_canonical {r a b : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (hab : (a, b) ∈ validDivisorPairs r) :
    let u := Nat.gcd (Nat.gcd a b) (r - 1) / 2
    let v := Nat.gcd (Nat.gcd a b) (r + 1) / 2
    (u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r ∧
      constructedLengthsFamilyTwo r a b ⊆
        constructedLengthsFamilyTwo r (u * (r + 1)) (v * (r - 1)) := by
  intro u v
  obtain ⟨hcan_mem, _, _, _, _, hgcd_can, _, _, ka, kb, hka_pos, hkb_pos,
    ha_bound, hb_bound, hdiv_a, hdiv_b, hka_odd_of_1, hr3_prop⟩ :=
    validDivisorPair_decomp hr hr1 hab
  refine ⟨hcan_mem, ?_⟩
  intro n hn
  rw [mem_constructedLengthsFamilyTwo] at hn ⊢
  obtain ⟨s', t', hs1, hs', ht1, ht', hcond, rfl⟩ := hn
  refine ⟨s' * ka, t' * kb, Nat.mul_le_mul hs1 hka_pos, ?_, Nat.mul_le_mul ht1 hkb_pos, ?_, ?_, ?_⟩
  · rw [hgcd_can, ← ha_bound]
    exact Nat.mul_le_mul_right ka hs'
  · rw [hgcd_can, ← hb_bound]
    exact Nat.mul_le_mul_right kb ht'
  · rcases hcond with ⟨hr4, hs'_odd⟩ | ⟨hr4, heven'⟩
    · exact Or.inl ⟨hr4, hs'_odd.mul (hka_odd_of_1 hr4)⟩
    · right
      refine ⟨hr4, ?_⟩
      obtain ⟨hkb_odd, hratio_old, hratio_new⟩ := hr3_prop hr4
      rw [hratio_old] at heven'
      rw [hratio_new]
      have hprod : v * (b / Nat.gcd a b) * kb * (s' * ka) ^ 2 =
          (v * (b / Nat.gcd a b) * ka * s' ^ 2) * (kb * ka) := by ring
      rw [hprod]
      exact heven'.mul_right (kb * ka)
  · rw [hdiv_a, hdiv_b]
    ring

/-- Canonical divisor-pair inclusion across all four families for both `r % 4 = 1` and `r % 4 = 3`:
for every `(a, b) ∈ validDivisorPairs r`, setting `v = gcd(gcd(a, b), r + 1) / 2` and
`u = gcd(gcd(a, b), r - 1) / 2` gives `(u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r` and
`constructedLengths r a b ⊆ constructedLengths r (u * (r + 1)) (v * (r - 1))`. -/
theorem constructedLengths_subset_canonical {r a b : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (hab : (a, b) ∈ validDivisorPairs r) :
    let u := Nat.gcd (Nat.gcd a b) (r - 1) / 2
    let v := Nat.gcd (Nat.gcd a b) (r + 1) / 2
    (u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r ∧
      constructedLengths r a b ⊆ constructedLengths r (u * (r + 1)) (v * (r - 1)) := by
  intro u v
  obtain ⟨hcan_mem, hsub1⟩ := constructedLengthsFamilyOne_subset_canonical hr hr1 hab
  obtain ⟨_, hsub2⟩ := constructedLengthsFamilyTwo_subset_canonical hr hr1 hab
  exact ⟨hcan_mem, Set.union_subset_union hsub1 hsub2⟩

private lemma canonical_mem_validDivisorPairs {r u v : ℕ} (hr : Odd r)
    (hu_odd : Odd u) (hu_rm : u ∣ r - 1) (hv_odd : Odd v) (hv_rp : v ∣ r + 1) :
    (u * (r + 1), v * (r - 1)) ∈ validDivisorPairs r := by
  rw [mem_validDivisorPairs]
  have h2_rm1 : 2 ∣ r - 1 := by rcases hr with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have h2_rp1 : 2 ∣ r + 1 := by rcases hr with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcop_u2 : Nat.Coprime u 2 := Nat.coprime_two_right.mpr hu_odd
  have hcop_v2 : Nat.Coprime v 2 := Nat.coprime_two_right.mpr hv_odd
  have h2u_rm : 2 * u ∣ r - 1 := by
    rw [mul_comm]
    exact hcop_u2.mul_dvd_of_dvd_of_dvd hu_rm h2_rm1
  have h2v_rp : 2 * v ∣ r + 1 := by
    rw [mul_comm]
    exact hcop_v2.mul_dvd_of_dvd_of_dvd hv_rp h2_rp1
  have hsq_eq : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq r 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsq_eq]
    exact Nat.mul_dvd_mul_right hu_rm (r + 1)
  · rw [hsq_eq, mul_comm (r - 1) (r + 1)]
    exact Nat.mul_dvd_mul_right hv_rp (r - 1)
  · exact (even_iff_two_dvd.mpr h2_rp1).mul_left u
  · exact (even_iff_two_dvd.mpr h2_rm1).mul_left v
  · have hmod4 : r % 4 = 1 ∨ r % 4 = 3 := by rcases hr with ⟨k, hk⟩; omega
    rcases hmod4 with hr4 | hr4
    · left
      refine ⟨hr4, ?_⟩
      have hrp4 : (r + 1) % 4 = 2 := by omega
      have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by rcases hu_odd with ⟨m, hm⟩; omega
      rw [Nat.mul_mod, hrp4]
      rcases hu4 with h4 | h4 <;> simp [h4]
    · right
      refine ⟨hr4, ?_⟩
      have hrm4 : (r - 1) % 4 = 2 := by omega
      have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by rcases hv_odd with ⟨m, hm⟩; omega
      rw [Nat.mul_mod, hrm4]
      rcases hv4 with h4 | h4 <;> simp [h4]
  · rw [← mul_assoc]
    exact Nat.mul_dvd_mul_right (h2u_rm.trans (dvd_mul_left (r - 1) v)) (r + 1)
  · rw [← mul_assoc]
    exact Nat.mul_dvd_mul_right (h2v_rp.trans (dvd_mul_left (r + 1) u)) (r - 1)

private lemma biUnion_eq_oddDivisors_of_subset {r : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (L : ℕ → ℕ → Set ℕ)
    (hsub : ∀ {a b : ℕ}, (a, b) ∈ validDivisorPairs r →
      L a b ⊆ L (Nat.gcd (Nat.gcd a b) (r - 1) / 2 * (r + 1))
        (Nat.gcd (Nat.gcd a b) (r + 1) / 2 * (r - 1))) :
    (⋃ p ∈ validDivisorPairs r, L p.1 p.2) =
      (⋃ p ∈ canonicalDivisorPairs r, L p.1 p.2) := by
  ext n
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hn⟩
    obtain ⟨_, hu_odd, hu_rm, hv_odd, hv_rp, _⟩ := validDivisorPair_decomp hr hr1 hab
    let u := Nat.gcd (Nat.gcd a b) (r - 1) / 2
    let v := Nat.gcd (Nat.gcd a b) (r + 1) / 2
    exact ⟨(u * (r + 1), v * (r - 1)), ⟨u, v, hu_odd, hu_rm, hv_odd, hv_rp, rfl⟩,
      hsub hab hn⟩
  · rintro ⟨⟨a, b⟩, ⟨u, v, hu_odd, hu_rm, hv_odd, hv_rp, hpair⟩, hn⟩
    cases hpair
    exact ⟨(u * (r + 1), v * (r - 1)),
      canonical_mem_validDivisorPairs hr hu_odd hu_rm hv_odd hv_rp, hn⟩

/-- Reduction of the length-`n` union over all valid divisor pairs to canonical odd-divisor
pairs. -/
theorem biUnion_constructedLengthsFamilyOne_eq_oddDivisors {r : ℕ} (hr : Odd r) (hr1 : 1 < r) :
    (⋃ p ∈ validDivisorPairs r, constructedLengthsFamilyOne r p.1 p.2) =
      (⋃ p ∈ canonicalDivisorPairs r, constructedLengthsFamilyOne r p.1 p.2) :=
  biUnion_eq_oddDivisors_of_subset hr hr1 (constructedLengthsFamilyOne r)
    (fun hab => (constructedLengthsFamilyOne_subset_canonical hr hr1 hab).2)

/-- Reduction of the length-`(n + 2)` union over all valid divisor pairs to canonical odd-divisor
pairs. -/
theorem biUnion_constructedLengthsFamilyTwo_eq_oddDivisors {r : ℕ} (hr : Odd r) (hr1 : 1 < r) :
    (⋃ p ∈ validDivisorPairs r, constructedLengthsFamilyTwo r p.1 p.2) =
      (⋃ p ∈ canonicalDivisorPairs r, constructedLengthsFamilyTwo r p.1 p.2) :=
  biUnion_eq_oddDivisors_of_subset hr hr1 (constructedLengthsFamilyTwo r)
    (fun hab => (constructedLengthsFamilyTwo_subset_canonical hr hr1 hab).2)

/-- Reduction of the union of all constructed MDS self-dual code lengths over all valid divisor
pairs `(a, b) ∈ validDivisorPairs r` to canonical odd-divisor pairs `(u * (r + 1), v * (r - 1))`. -/
theorem biUnion_constructedLengths_eq_oddDivisors {r : ℕ} (hr : Odd r) (hr1 : 1 < r) :
    (⋃ p ∈ validDivisorPairs r, constructedLengths r p.1 p.2) =
      (⋃ p ∈ canonicalDivisorPairs r, constructedLengths r p.1 p.2) :=
  biUnion_eq_oddDivisors_of_subset hr hr1 (constructedLengths r)
    (fun hab => (constructedLengths_subset_canonical hr hr1 hab).2)

end Papers.arxiv_2103_11665
