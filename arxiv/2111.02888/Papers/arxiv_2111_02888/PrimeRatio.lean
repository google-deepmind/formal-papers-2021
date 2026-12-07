module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "Other special cases of a
   square problem", arXiv:2111.02888 (v2), https://arxiv.org/abs/2111.02888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02888.BoundaryRatio
import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Prime Side-to-Margin Ratio Impossibility (Lemma 3)

This module formalizes **Lemma 3** (`square_problem_02.tex:79–82, 258`) of Yasushi Ieno,
*Other special cases of a square problem* (`arXiv:2111.02888v2`):

If the side-length $z$ of a square with integer side-width is $n$ times the distance from
$P(x, y)$ to one side of the square where $n$ and $n^2 + 4$ are prime, no point has four integer
distances to the vertices:

- `lemma3_odd_margin`: proved unconditionally for the odd margins $x$ and $z - x$ for all such $n$.
- `lemma3_of_mod_four_eq_three`: proved unconditionally for all four margins whenever $n$ and
  $n^2 + 4$ are prime with $n \equiv 3 \pmod{4}$ (by elementary Fermat descent using the quadratic
  non-residue obstruction $-1 \notin (\mathbb{Z}/n\mathbb{Z})^{\times 2}$).
- `lemma3_three_at_sixty`: proved unconditionally for $n = 3$ at $z = 60$ (deduced directly from
  `lemma3_of_mod_four_eq_three`).
- `lemma3_five`: proved unconditionally for all four margins at $n = 5$ (where $5^2 + 4 = 29$ is
  prime) by elementary Fermat descent on $x^2 + y^2 = a^2$ and $x^2 + 16 y^2 = b^2$.
- `lemma3_conditional`: general conditional formulation under
  `PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis` (quoted in `[3]` from
  Yang Ji's
  unrefereed preprint `arXiv:2105.05250`, reducing after `lemma3_of_mod_four_eq_three` and
  `lemma3_five` to primes $n > 5$ with $n \equiv 1 \pmod{4}$ and $n^2 + 4$ prime).
- `two_triangle_counterexample_n_eq_five` and `exists_single_triangle_prime_ratio_example`:
  sharpness and non-vacuity witnesses showing $(391, 120, 600)$ solves the two-triangle
  subsystem at $n = 5$ and $(3, 4, 15)$ satisfies $z = 5 x$, $\gcd(x, y, z) = 1$, and
  $x^2 + y^2 = 5^2$.

## Main declarations

- `Papers.arxiv_2111_02888.lemma3_odd_margin`: Lemma 3 for the odd margin $x$ or $z - x$.
- `Papers.arxiv_2111_02888.lemma3_of_mod_four_eq_three`: unconditional Lemma 3 for all primes
  $n \equiv 3 \pmod{4}$ with $n^2 + 4$ prime.
- `Papers.arxiv_2111_02888.lemma3_three_at_sixty`: Lemma 3 for $n = 3$ ($y = 20$ or $y = 40$) at
  $z = 60$.
- `Papers.arxiv_2111_02888.lemma3_five`: unconditional Lemma 3 at $n = 5$.
- `Papers.arxiv_2111_02888.lemma3_conditional`: Lemma 3 under
  `PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis`.
- `Papers.arxiv_2111_02888.two_triangle_counterexample_n_eq_five`: formalization sharpness
  witness $(391, 120, 600)$ solving the two-triangle subsystem at $n = 5$.
- `Papers.arxiv_2111_02888.exists_single_triangle_prime_ratio_example`: non-vacuity witness
  $(3, 4, 15)$ with $n = 5$, $z = 5 x$, $\gcd(x, y, z) = 1$, and $x^2 + y^2 = 5^2$.

## Source correspondence

- `square_problem_02.tex`:
  - **Lemma 3** (`lines 79–82, 258`): `lemma3_odd_margin`, `lemma3_of_mod_four_eq_three`,
    `lemma3_three_at_sixty`, `lemma3_five`, `lemma3_conditional`.
  - Formalization sharpness and non-vacuity witnesses (not in source text):
    `two_triangle_counterexample_n_eq_five`, `exists_single_triangle_prime_ratio_example`.
-/

public section

namespace Papers.arxiv_2111_02888

open PaperLib.Diophantine

private lemma sq_emod_four_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_eight_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma isCoprime_two_pow_of_odd {a : ℤ} (ha : a % 2 = 1) (k : ℕ) :
    IsCoprime a ((2 : ℤ) ^ k) := by
  have h2 : IsCoprime a 2 := by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (by omega : (a - 1) % 2 = 0)
    exact ⟨1, -q, by linarith⟩
  exact h2.pow_right

private lemma eq_fifteen_of_dvd_fifteen_of_emod_eight {g : ℤ}
    (hg_pos : 0 < g) (hdvd : g ∣ 15) (h8 : g % 8 = 7) : g = 15 := by
  have hg_le : g ≤ 15 := Int.le_of_dvd (by decide) hdvd
  interval_cases g <;> simp_all

private lemma eq_one_of_dvd_fifteen_of_emod_eight {g : ℤ}
    (hg_pos : 0 < g) (hdvd : g ∣ 15) (h8 : g % 8 = 1) : g = 1 := by
  have hg_le : g ≤ 15 := Int.le_of_dvd (by decide) hdvd
  interval_cases g <;> simp_all

private lemma odd_of_prime_sq_add_four {n : ℕ} (hn : Nat.Prime n) (hnp : Nat.Prime (n ^ 2 + 4)) :
    n % 2 = 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exfalso
    have hk_pos : 0 < k := by have := hn.pos; omega
    have h4 : 4 ∣ (2 * k) ^ 2 + 4 := ⟨k ^ 2 + 1, by ring⟩
    rcases hnp.eq_one_or_self_of_dvd 4 h4 with h1 | hself <;> nlinarith
  · omega

/-- **Lemma 3 (unconditional odd-margin theorem)** (`square_problem_02.tex:79–82`): for any
primitive rational-distance square configuration $(x, y, z)$ with $x$ odd and any $n \in \mathbb{N}$
such that $n$ and $n^2 + 4$ are both prime, the side-length $z$ cannot equal $n x$ or $n(z - x)$. -/
theorem lemma3_odd_margin {x y z : ℤ} {n : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z) (hx : x % 2 = 1)
    (hn : Nat.Prime n) (hnp : Nat.Prime (n ^ 2 + 4)) :
    z ≠ (n : ℤ) * x ∧ z ≠ (n : ℤ) * (z - x) := by
  have hz_even : z % 2 = 0 := (even_z_and_odd_even_of_isPrimitive h).1
  have hn_odd : (n : ℤ) % 2 = 1 := by
    have := odd_of_prime_sq_add_four hn hnp
    omega
  constructor
  · intro hzx
    have : z % 2 = 1 := by rw [hzx, Int.mul_emod, hn_odd, hx]; decide
    omega
  · intro hzzx
    have hzx_odd : (z - x) % 2 = 1 := by omega
    have : z % 2 = 1 := by rw [hzzx, Int.mul_emod, hn_odd, hzx_odd]; decide
    omega

/-! ### Shared Fermat descent helpers -/

private lemma not_prime_dvd_sq_add_sq_of_mod_four_eq_three {p : ℕ}
    (hp : Nat.Prime p) (hp4 : p % 4 = 3) {a b : ℤ} (hcop : Int.gcd a b = 1) :
    ¬ ((p : ℤ) ∣ a ^ 2 + b ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hzero : ((a : ZMod p)) ^ 2 + ((b : ZMod p)) ^ 2 = 0 := by
    have h1 : (((a ^ 2 + b ^ 2 : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    simpa using h1
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro hb0
    have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    have ha2 : ((a : ZMod p)) ^ 2 = 0 := by simpa [hb0] using hzero
    have ha0 : (a : ZMod p) = 0 := sq_eq_zero_iff.mp ha2
    have hpa : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hpgcd : p ∣ Int.gcd a b := Int.dvd_gcd hpa hpb
    rw [hcop] at hpgcd
    exact hp.not_dvd_one hpgcd
  have hsq_eq : ((a : ZMod p) / (b : ZMod p)) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb_ne)]
    linear_combination hzero
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(a : ZMod p) / (b : ZMod p),
    by rw [← sq]; exact hsq_eq.symm⟩ hp4

private lemma gcd_factor_eq_of_coprime_sq_mul {A₀ B₀ p s : ℤ}
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hp : 0 < p) (hps : Int.gcd p s = 1)
    (hpoly : p ^ 2 * A₀ = s ^ 2 * B₀) :
    ∃ g : ℤ, 0 < g ∧ g ∣ A₀ ∧ g ∣ B₀ ∧ A₀ = g * s ^ 2 ∧ B₀ = g * p ^ 2 := by
  let gd : ℕ := Int.gcd A₀ B₀
  have hgd_pos : 0 < gd := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hA₀.ne')
  let g : ℤ := (gd : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hgd_pos
  obtain ⟨A, hA⟩ := Int.gcd_dvd_left A₀ B₀
  obtain ⟨B, hB⟩ := Int.gcd_dvd_right A₀ B₀
  have hA_pos : 0 < A := pos_of_mul_pos_right (hA ▸ hA₀) hg_pos.le
  have hB_pos : 0 < B := pos_of_mul_pos_right (hB ▸ hB₀) hg_pos.le
  have hAB_cop : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 := Int.gcd_mul_left g A B
    rw [← hA, ← hB, Int.natAbs_natCast] at h1
    exact Nat.eq_of_mul_eq_mul_left hgd_pos (by linarith)
  have hps_cop2 : IsCoprime (p ^ 2) (s ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hps).pow
  have hpB : p ^ 2 * A = s ^ 2 * B := by
    apply mul_left_cancel₀ hg_pos.ne'
    calc g * (p ^ 2 * A) = p ^ 2 * (g * A) := by ring
      _ = p ^ 2 * A₀ := by rw [← hA]
      _ = s ^ 2 * B₀ := hpoly
      _ = s ^ 2 * (g * B) := by rw [← hB]
      _ = g * (s ^ 2 * B) := by ring
  obtain ⟨hp2B, hAs2⟩ :=
    eq_and_eq_of_mul_eq_mul_of_isCoprime (by positivity) hB_pos hps_cop2 hAB_cop.symm hpB
  exact ⟨g, hg_pos, ⟨A, hA⟩, ⟨B, hB⟩, by rw [hAs2]; exact hA, by rw [hp2B]; exact hB⟩

/-! ### Unconditional Lemma 3 for $n \equiv 3 \pmod{4}$ -/

private lemma descent_step_odd_prime_ratio {n : ℕ}
    (hn_odd : n % 2 = 1) (hnp : Nat.Prime (n ^ 2 + 4))
    {u v₀ b c : ℤ} (hu_pos : 0 < u) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hu_odd : u % 2 = 1) (hv₀_even : v₀ % 2 = 0) (hc_odd : c % 2 = 1)
    (hcop_uv₀ : Int.gcd u v₀ = 1) (hcop_nu : Int.gcd (n : ℤ) u = 1)
    (hcop_bc : Int.gcd b c = 1)
    (heq1 : u ^ 2 - ((n : ℤ) * v₀) ^ 2 = b ^ 2 + c ^ 2)
    (heq2 : 2 * u * v₀ = b * c) :
    ∃ u₁ v₁ b₁ c₁ : ℤ, 0 < u₁ ∧ u₁ < u ∧ 0 < v₁ ∧ 0 < b₁ ∧ 0 < c₁ ∧
      Int.gcd u₁ v₁ = 1 ∧ Int.gcd b₁ c₁ = 1 ∧
      u₁ ^ 2 - v₁ ^ 2 = b₁ ^ 2 + c₁ ^ 2 ∧ 2 * u₁ * v₁ = (n : ℤ) * b₁ * c₁ := by
  have hcop_u2v : Int.gcd u (2 * v₀) = 1 := by
    have hu2 : IsCoprime u 2 := ⟨1, -(u / 2), by omega⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp
      (hu2.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hcop_uv₀))
  obtain ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos,
      _, _, hps_cop, hqr_cop, _, hrs_cop,
      hu_eq, h2v_eq, hb_eq, hc_eq⟩ :=
    exists_four_factor_of_mul_eq_mul hu_pos hb_pos hc_pos
      hcop_u2v hcop_bc (by linarith)
  have hp_odd : p % 2 = 1 := (odd_and_odd_of_mul_odd (hu_eq ▸ hu_odd)).1
  have hq_odd : q % 2 = 1 := (odd_and_odd_of_mul_odd (hu_eq ▸ hu_odd)).2
  have hs_odd : s % 2 = 1 := (odd_and_odd_of_mul_odd (hc_eq ▸ hc_odd)).2
  have hr_mod4 : r % 4 = 0 := by
    have hv4 : (r * s) % 4 = 0 := by
      have : 2 * v₀ = r * s := h2v_eq
      omega
    have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases hs4 with hs4 | hs4 <;>
    · rw [Int.mul_emod, hs4] at hv4; omega
  obtain ⟨r₀, hr₀_eq⟩ : (2 : ℤ) ∣ r := Int.dvd_of_emod_eq_zero (by omega)
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_even : r₀ % 2 = 0 := by omega
  have hv₀_eq : v₀ = r₀ * s := by rw [hr₀_eq] at h2v_eq; linarith
  have hb_eq' : b = 2 * p * r₀ := by rw [hb_eq, hr₀_eq]; ring
  have hqr₀_cop : Int.gcd q r₀ = 1 := by
    have h1 : IsCoprime q (2 * r₀) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (hr₀_eq ▸ hqr_cop)
    exact Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_right
  have hpoly : p ^ 2 * (q ^ 2 - 4 * r₀ ^ 2) = s ^ 2 * (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) := by
    calc p ^ 2 * (q ^ 2 - 4 * r₀ ^ 2)
        = (p * q) ^ 2 - (2 * p * r₀) ^ 2 := by ring
      _ = u ^ 2 - b ^ 2 := by rw [← hu_eq, ← hb_eq']
      _ = ((n : ℤ) * v₀) ^ 2 + c ^ 2 := by linarith [heq1]
      _ = ((n : ℤ) * (r₀ * s)) ^ 2 + (q * s) ^ 2 := by rw [hv₀_eq, hc_eq]
      _ = s ^ 2 * (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) := by ring
  have hB_pos : 0 < q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2 := by positivity
  have hA_pos : 0 < q ^ 2 - 4 * r₀ ^ 2 := by
    have : 0 < p ^ 2 * (q ^ 2 - 4 * r₀ ^ 2) := by rw [hpoly]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨g, hg_pos, hgA, hgB, hA_eq, hB_eq⟩ :=
    gcd_factor_eq_of_coprime_sq_mul hA_pos hB_pos hp_pos hps_cop hpoly
  have hg_dvd : g ∣ (n : ℤ) ^ 2 + 4 := by
    obtain ⟨uq, ur, huqr⟩ : IsCoprime (q ^ 2) (r₀ ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hqr₀_cop).pow
    have h1 : g ∣ (n : ℤ) ^ 2 * (q ^ 2 - 4 * r₀ ^ 2) + 4 * (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) :=
      dvd_add (dvd_mul_of_dvd_right hgA _) (dvd_mul_of_dvd_right hgB _)
    have h2 : g ∣ (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) - (q ^ 2 - 4 * r₀ ^ 2) :=
      dvd_sub hgB hgA
    have h3 : g ∣ ((n : ℤ) ^ 2 + 4) * (uq * q ^ 2 + ur * r₀ ^ 2) := by
      have hid : ((n : ℤ) ^ 2 + 4) * (uq * q ^ 2 + ur * r₀ ^ 2) =
          uq * ((n : ℤ) ^ 2 * (q ^ 2 - 4 * r₀ ^ 2) + 4 * (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2)) +
          ur * ((q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) - (q ^ 2 - 4 * r₀ ^ 2)) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right h1 uq) (dvd_mul_of_dvd_right h2 ur)
    rwa [huqr, mul_one] at h3
  have hgd_dvd : g.natAbs ∣ n ^ 2 + 4 := by
    have : ((g.natAbs : ℕ) : ℤ) ∣ ((n ^ 2 + 4 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hg_pos.le]
      push_cast
      exact hg_dvd
    exact Int.natCast_dvd_natCast.mp this
  have hg_eq_one : g = 1 := by
    rcases hnp.eq_one_or_self_of_dvd g.natAbs hgd_dvd with h1 | hself
    · omega
    · exfalso
      have hg_val : g = (n : ℤ) ^ 2 + 4 := by
        have : (g.natAbs : ℤ) = (n : ℤ) ^ 2 + 4 := by exact_mod_cast hself
        omega
      have hn_odd_z : (n : ℤ) % 2 = 1 := by omega
      have hn2_8 : (n : ℤ) ^ 2 % 8 = 1 := sq_emod_eight_of_odd hn_odd_z
      have hq2_8 : q ^ 2 % 8 = 1 := sq_emod_eight_of_odd hq_odd
      have hs2_8 : s ^ 2 % 8 = 1 := sq_emod_eight_of_odd hs_odd
      have hr0_8 : (4 * r₀ ^ 2) % 8 = 0 := by
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hr₀_even
        have : 4 * (2 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
        rw [this, Int.mul_emod_right]
      have hlhs : (q ^ 2 - 4 * r₀ ^ 2) % 8 = 1 := by omega
      have hrhs : (g * s ^ 2) % 8 = 5 := by
        rw [hg_val, Int.mul_emod, hs2_8]
        omega
      rw [hA_eq] at hlhs
      omega
  rw [hg_eq_one, one_mul] at hA_eq hB_eq
  have hn_pos : 0 < (n : ℤ) := by
    have : 0 < n := by omega
    exact Int.natCast_pos.mpr this
  have hprim1 : PythagoreanTriple.IsPosPrimitive q ((n : ℤ) * r₀) p := by
    refine ⟨?_, hq_pos, by positivity, hp_pos, ?_⟩
    · calc q * q + (n : ℤ) * r₀ * ((n : ℤ) * r₀)
          = q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2 := by ring
        _ = p ^ 2 := hB_eq
        _ = p * p := sq p
    · have hqn : IsCoprime q (n : ℤ) := by
        have hnu : IsCoprime (n : ℤ) (p * q) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (hu_eq ▸ hcop_nu)
        exact hnu.of_mul_right_right.symm
      exact Int.isCoprime_iff_gcd_eq_one.mp
        (hqn.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hqr₀_cop))
  have hprim2 : PythagoreanTriple.IsPosPrimitive s (2 * r₀) q := by
    refine ⟨?_, hs_pos, by positivity, hq_pos, ?_⟩
    · calc s * s + 2 * r₀ * (2 * r₀)
          = s ^ 2 + 4 * r₀ ^ 2 := by ring
        _ = q ^ 2 := by linarith [hA_eq]
        _ = q * q := sq q
    · rw [← hr₀_eq, Int.gcd_comm]
      exact hrs_cop
  obtain ⟨u₁, v₁, hv₁_pos, hvu₁, huv₁_cop, _, hq_uv₁, hnr₀_uv₁, hp_uv₁⟩ :=
    hprim1.exists_euclid_of_odd_left hq_odd
  obtain ⟨b₁, c₁, hc₁_pos, hcb₁, hbc₁_cop, _, _, h2r₀_bc₁, hq_bc₁⟩ :=
    hprim2.exists_euclid_of_odd_left hs_odd
  have hu₁_pos : 0 < u₁ := by linarith
  have hb₁_pos : 0 < b₁ := by linarith
  have hu₁_lt_u : u₁ < u := by
    have h1 : u₁ ≤ u₁ ^ 2 := Int.le_self_sq u₁
    have h2 : 0 < v₁ ^ 2 := by positivity
    have h3 : u₁ < p := by linarith
    have h4 : p ≤ u := by
      rw [hu_eq]
      exact le_mul_of_one_le_right hp_pos.le hq_pos
    exact lt_of_lt_of_le h3 h4
  refine ⟨u₁, v₁, b₁, c₁, hu₁_pos, hu₁_lt_u, hv₁_pos, hb₁_pos, hc₁_pos,
    huv₁_cop, hbc₁_cop, by linarith, ?_⟩
  have hr₀_bc₁ : r₀ = b₁ * c₁ := by linarith
  linear_combination -hnr₀_uv₁ + (n : ℤ) * hr₀_bc₁

private lemma not_exists_prime_ratio_descent_eq {n : ℕ}
    (hn : Nat.Prime n) (hn4 : n % 4 = 3) (hnp : Nat.Prime (n ^ 2 + 4)) :
    ¬ ∃ m : ℕ, ∃ v b c : ℤ, 0 < m ∧ 0 < v ∧ 0 < b ∧ 0 < c ∧
      Int.gcd (m : ℤ) v = 1 ∧ Int.gcd b c = 1 ∧
      (m : ℤ) ^ 2 - v ^ 2 = b ^ 2 + c ^ 2 ∧ 2 * (m : ℤ) * v = (n : ℤ) * b * c := by
  classical
  have hn_odd : n % 2 = 1 := by omega
  have hn_pos : 0 < (n : ℤ) := Int.natCast_pos.mpr hn.pos
  intro hex
  let m : ℕ := Nat.find hex
  obtain ⟨v, b, c, hm_pos, hv_pos, hb_pos, hc_pos, hcop_uv, hcop_bc, heq1, heq2⟩ :=
    Nat.find_spec hex
  have hmin : ∀ k : ℕ, (∃ v' b' c' : ℤ, 0 < k ∧ 0 < v' ∧ 0 < b' ∧ 0 < c' ∧
      Int.gcd (k : ℤ) v' = 1 ∧ Int.gcd b' c' = 1 ∧
      (k : ℤ) ^ 2 - v' ^ 2 = b' ^ 2 + c' ^ 2 ∧ 2 * (k : ℤ) * v' = (n : ℤ) * b' * c') → m ≤ k :=
    fun k hk ↦ Nat.find_min' hex hk
  let u : ℤ := (m : ℤ)
  have hu_pos : 0 < u := Int.natCast_pos.mpr hm_pos
  have hbc_not_both_even : ¬ (b % 2 = 0 ∧ c % 2 = 0) := by
    rintro ⟨hb2, hc2⟩
    have h2 : 2 ∣ Int.gcd b c :=
      Int.dvd_gcd (Int.dvd_of_emod_eq_zero hb2) (Int.dvd_of_emod_eq_zero hc2)
    rw [hcop_bc] at h2; revert h2; decide
  have hbc_not_both_odd : ¬ (b % 2 = 1 ∧ c % 2 = 1) := by
    rintro ⟨hb2, hc2⟩
    have hn_z : (n : ℤ) % 2 = 1 := by omega
    have h1 : ((n : ℤ) * b * c) % 2 = 1 := by
      rw [mul_assoc, Int.mul_emod, hn_z, Int.mul_emod b c, hb2, hc2]
      decide
    have h2 : ((n : ℤ) * b * c) % 2 = 0 := by
      have : (n : ℤ) * b * c = 2 * (u * v) := by linarith
      rw [this, Int.mul_emod_right]
    omega
  have hwlog_bc : ∃ b₀ c₀ : ℤ, 0 < b₀ ∧ 0 < c₀ ∧ b₀ % 2 = 0 ∧ c₀ % 2 = 1 ∧
      Int.gcd b₀ c₀ = 1 ∧ u ^ 2 - v ^ 2 = b₀ ^ 2 + c₀ ^ 2 ∧ 2 * u * v = (n : ℤ) * b₀ * c₀ := by
    rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · exact ⟨b, c, hb_pos, hc_pos, hb2, by omega, hcop_bc, heq1, heq2⟩
    · exact ⟨c, b, hc_pos, hb_pos, by omega, hb2, by rwa [Int.gcd_comm],
        by linarith, by linarith⟩
  obtain ⟨b₀, c₀, hb₀_pos, hc₀_pos, hb₀_even, hc₀_odd, hcop_b₀c₀, heq1', heq2'⟩ := hwlog_bc
  have hbc_mod4 : (b₀ ^ 2 + c₀ ^ 2) % 4 = 1 := by
    have hc4 := sq_emod_four_of_odd hc₀_odd
    obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb₀_even
    have hb4 : (2 * k) ^ 2 % 4 = 0 := by
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this, Int.mul_emod_right]
    omega
  have huv_not_both_even : ¬ (u % 2 = 0 ∧ v % 2 = 0) := by
    rintro ⟨hu2, hv2⟩
    have h2 : 2 ∣ Int.gcd u v :=
      Int.dvd_gcd (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
    rw [hcop_uv] at h2; revert h2; decide
  have hu_odd : u % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
    · exfalso
      have hv2 : v % 2 = 1 := by omega
      have hv4 := sq_emod_four_of_odd hv2
      obtain ⟨k, hku⟩ := Int.dvd_of_emod_eq_zero hu2
      have hu4 : u ^ 2 % 4 = 0 := by
        rw [hku]
        have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        rw [this, Int.mul_emod_right]
      omega
    · exact hu2
  have hv_even : v % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exact hv2
    · exfalso
      have hu4 := sq_emod_four_of_odd hu_odd
      have hv4 := sq_emod_four_of_odd hv2
      omega
  have hn_dvd_uv : (n : ℤ) ∣ u * v := by
    obtain ⟨b₁, rfl⟩ := Int.dvd_of_emod_eq_zero hb₀_even
    refine ⟨b₁ * c₀, ?_⟩
    linarith
  have hn_dvd_u_or_v : (n : ℤ) ∣ u ∨ (n : ℤ) ∣ v := by
    have hp_z : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hn
    exact hp_z.dvd_or_dvd hn_dvd_uv
  rcases hn_dvd_u_or_v with ⟨u₀, hu_eq_nu₀⟩ | ⟨v₀, hv_eq_nv₀⟩
  · have hu₀_pos : 0 < u₀ := pos_of_mul_pos_right (hu_eq_nu₀ ▸ hu_pos) hn_pos.le
    have hu₀_odd : u₀ % 2 = 1 := by
      have hmul_odd : ((n : ℤ) * u₀) % 2 = 1 := hu_eq_nu₀ ▸ hu_odd
      exact (odd_and_odd_of_mul_odd hmul_odd).2
    have hcop_u₀v : Int.gcd u₀ v = 1 := by
      have h1 : Int.gcd ((n : ℤ) * u₀) v = 1 := by
        change Int.gcd u v = 1 at hcop_uv
        rwa [hu_eq_nu₀] at hcop_uv
      exact Int.isCoprime_iff_gcd_eq_one.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr h1).of_mul_left_right
    have hcop_u₀2v : Int.gcd u₀ (2 * v) = 1 := by
      have hu2 : IsCoprime u₀ 2 := isCoprime_two_pow_of_odd hu₀_odd 1
      exact Int.isCoprime_iff_gcd_eq_one.mp
        (hu2.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hcop_u₀v))
    have heq2'' : u₀ * (2 * v) = b₀ * c₀ := by
      apply mul_left_cancel₀ hn_pos.ne'
      calc (n : ℤ) * (u₀ * (2 * v)) = 2 * ((n : ℤ) * u₀) * v := by ring
        _ = 2 * u * v := by rw [← hu_eq_nu₀]
        _ = (n : ℤ) * b₀ * c₀ := heq2'
        _ = (n : ℤ) * (b₀ * c₀) := by ring
    obtain ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos,
        _, _, hps_cop, hqr_cop, _, hrs_cop,
        hu₀_eq, h2v_eq, hb₀_eq, hc₀_eq⟩ :=
      exists_four_factor_of_mul_eq_mul hu₀_pos hb₀_pos hc₀_pos hcop_u₀2v hcop_b₀c₀ heq2''
    have hp_odd : p % 2 = 1 := (odd_and_odd_of_mul_odd (hu₀_eq ▸ hu₀_odd)).1
    have hq_odd : q % 2 = 1 := (odd_and_odd_of_mul_odd (hu₀_eq ▸ hu₀_odd)).2
    have hs_odd : s % 2 = 1 := (odd_and_odd_of_mul_odd (hc₀_eq ▸ hc₀_odd)).2
    have hr_mod4 : r % 4 = 0 := by
      have hv4 : (r * s) % 4 = 0 := by
        have : 2 * v = r * s := h2v_eq
        omega
      have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
      rcases hs4 with hs4 | hs4 <;>
      · rw [Int.mul_emod, hs4] at hv4; omega
    obtain ⟨r₀, hr₀_eq⟩ : (2 : ℤ) ∣ r := Int.dvd_of_emod_eq_zero (by omega)
    have hr₀_pos : 0 < r₀ := by linarith
    have hr₀_even : r₀ % 2 = 0 := by omega
    have hv_eq : v = r₀ * s := by rw [hr₀_eq] at h2v_eq; linarith
    have hb₀_eq' : b₀ = 2 * p * r₀ := by rw [hb₀_eq, hr₀_eq]; ring
    have hqr₀_cop : Int.gcd q r₀ = 1 := by
      have h1 : IsCoprime q (2 * r₀) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (hr₀_eq ▸ hqr_cop)
      exact Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_right
    have hpoly : p ^ 2 * ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2) = s ^ 2 * (q ^ 2 + r₀ ^ 2) := by
      calc p ^ 2 * ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2)
          = ((n : ℤ) * (p * q)) ^ 2 - (2 * p * r₀) ^ 2 := by ring
        _ = ((n : ℤ) * u₀) ^ 2 - b₀ ^ 2 := by rw [← hu₀_eq, ← hb₀_eq']
        _ = u ^ 2 - b₀ ^ 2 := by rw [← hu_eq_nu₀]
        _ = v ^ 2 + c₀ ^ 2 := by linarith [heq1']
        _ = (r₀ * s) ^ 2 + (q * s) ^ 2 := by rw [hv_eq, hc₀_eq]
        _ = s ^ 2 * (q ^ 2 + r₀ ^ 2) := by ring
    have hB_pos : 0 < q ^ 2 + r₀ ^ 2 := by positivity
    have hA_pos : 0 < (n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2 := by
      have : 0 < p ^ 2 * ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2) := by rw [hpoly]; positivity
      exact pos_of_mul_pos_right this (by positivity)
    obtain ⟨g, hg_pos, hgA, hgB, hA_eq, hB_eq⟩ :=
      gcd_factor_eq_of_coprime_sq_mul hA_pos hB_pos hp_pos hps_cop hpoly
    have hg_dvd : g ∣ (n : ℤ) ^ 2 + 4 := by
      obtain ⟨uq, ur, huqr⟩ : IsCoprime (q ^ 2) (r₀ ^ 2) :=
        (Int.isCoprime_iff_gcd_eq_one.mpr hqr₀_cop).pow
      have h1 : g ∣ ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2) + 4 * (q ^ 2 + r₀ ^ 2) :=
        dvd_add hgA (dvd_mul_of_dvd_right hgB _)
      have h2 : g ∣ (n : ℤ) ^ 2 * (q ^ 2 + r₀ ^ 2) - ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2) :=
        dvd_sub (dvd_mul_of_dvd_right hgB _) hgA
      have h3 : g ∣ ((n : ℤ) ^ 2 + 4) * (uq * q ^ 2 + ur * r₀ ^ 2) := by
        have hid : ((n : ℤ) ^ 2 + 4) * (uq * q ^ 2 + ur * r₀ ^ 2) =
            uq * (((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2) + 4 * (q ^ 2 + r₀ ^ 2)) +
            ur * ((n : ℤ) ^ 2 * (q ^ 2 + r₀ ^ 2) - ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2)) := by
          ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_right h1 uq) (dvd_mul_of_dvd_right h2 ur)
      rwa [huqr, mul_one] at h3
    have hgd_dvd : g.natAbs ∣ n ^ 2 + 4 := by
      have : ((g.natAbs : ℕ) : ℤ) ∣ ((n ^ 2 + 4 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hg_pos.le]
        push_cast
        exact hg_dvd
      exact Int.natCast_dvd_natCast.mp this
    have hg_eq_one : g = 1 := by
      rcases hnp.eq_one_or_self_of_dvd g.natAbs hgd_dvd with h1 | hself
      · omega
      · exfalso
        have hg_val : g = (n : ℤ) ^ 2 + 4 := by
          have : (g.natAbs : ℤ) = (n : ℤ) ^ 2 + 4 := by exact_mod_cast hself
          omega
        have hn_odd_z : (n : ℤ) % 2 = 1 := by omega
        have hn2_8 : (n : ℤ) ^ 2 % 8 = 1 := sq_emod_eight_of_odd hn_odd_z
        have hq2_8 : q ^ 2 % 8 = 1 := sq_emod_eight_of_odd hq_odd
        have hs2_8 : s ^ 2 % 8 = 1 := sq_emod_eight_of_odd hs_odd
        have hr0_8 : (4 * r₀ ^ 2) % 8 = 0 := by
          obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hr₀_even
          have : 4 * (2 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
          rw [this, Int.mul_emod_right]
        have hlhs : ((n : ℤ) ^ 2 * q ^ 2 - 4 * r₀ ^ 2) % 8 = 1 := by
          have : ((n : ℤ) ^ 2 * q ^ 2) % 8 = 1 := by
            rw [Int.mul_emod, hn2_8, hq2_8]; decide
          omega
        have hrhs : (g * s ^ 2) % 8 = 5 := by
          rw [hg_val, Int.mul_emod, hs2_8]
          omega
        rw [hA_eq] at hlhs
        omega
    rw [hg_eq_one, one_mul] at hA_eq hB_eq
    have hprim2 : PythagoreanTriple.IsPosPrimitive s (2 * r₀) ((n : ℤ) * q) := by
      refine ⟨?_, hs_pos, by positivity, by positivity, ?_⟩
      · calc s * s + 2 * r₀ * (2 * r₀)
            = s ^ 2 + 4 * r₀ ^ 2 := by ring
          _ = ((n : ℤ) * q) ^ 2 := by linarith [hA_eq]
          _ = ((n : ℤ) * q) * ((n : ℤ) * q) := sq _
      · rw [← hr₀_eq, Int.gcd_comm]
        exact hrs_cop
    obtain ⟨b₁, c₁, _, _, hbc₁_cop, _, _, _, hnq_bc₁⟩ :=
      hprim2.exists_euclid_of_odd_left hs_odd
    exact not_prime_dvd_sq_add_sq_of_mod_four_eq_three hn hn4 hbc₁_cop ⟨q, hnq_bc₁.symm⟩
  · have hv₀_pos : 0 < v₀ := pos_of_mul_pos_right (hv_eq_nv₀ ▸ hv_pos) hn_pos.le
    have hv₀_even : v₀ % 2 = 0 := by
      have h2 : (2 : ℤ) ∣ (n : ℤ) * v₀ := Int.dvd_of_emod_eq_zero (hv_eq_nv₀ ▸ hv_even)
      have hn_z_odd : (n : ℤ) % 2 = 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) (n : ℤ) := (isCoprime_two_pow_of_odd hn_z_odd 1).symm
      exact Int.emod_eq_zero_of_dvd (hcop2.dvd_of_dvd_mul_left h2)
    have hcop_uv₀ : Int.gcd u v₀ = 1 := by
      have h1 : Int.gcd u ((n : ℤ) * v₀) = 1 := by
        change Int.gcd u v = 1 at hcop_uv
        rwa [hv_eq_nv₀] at hcop_uv
      exact Int.isCoprime_iff_gcd_eq_one.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr h1).of_mul_right_right
    have hcop_nu : Int.gcd (n : ℤ) u = 1 := by
      have h1 : Int.gcd u ((n : ℤ) * v₀) = 1 := by
        change Int.gcd u v = 1 at hcop_uv
        rwa [hv_eq_nv₀] at hcop_uv
      exact Int.isCoprime_iff_gcd_eq_one.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr h1).symm.of_mul_left_left
    have heq2'' : 2 * u * v₀ = b₀ * c₀ := by
      apply mul_left_cancel₀ hn_pos.ne'
      calc (n : ℤ) * (2 * u * v₀) = 2 * u * ((n : ℤ) * v₀) := by ring
        _ = 2 * u * v := by rw [← hv_eq_nv₀]
        _ = (n : ℤ) * b₀ * c₀ := heq2'
        _ = (n : ℤ) * (b₀ * c₀) := by ring
    obtain ⟨u₁, v₁, b₁, c₁, hu₁_pos, hu₁_lt_u, hv₁_pos, hb₁_pos, hc₁_pos,
        huv₁_cop, hbc₁_cop, heq1_1, heq2_1⟩ :=
      descent_step_odd_prime_ratio hn_odd hnp
        hu_pos hb₀_pos hc₀_pos hu_odd hv₀_even hc₀_odd
        hcop_uv₀ hcop_nu hcop_b₀c₀ (hv_eq_nv₀ ▸ heq1') heq2''
    have hle := hmin u₁.natAbs ⟨v₁, b₁, c₁, Int.natAbs_pos.mpr hu₁_pos.ne',
      hv₁_pos, hb₁_pos, hc₁_pos,
      by rwa [Int.natAbs_of_nonneg hu₁_pos.le], hbc₁_cop,
      by rw [Int.natAbs_of_nonneg hu₁_pos.le]; exact heq1_1,
      by rw [Int.natAbs_of_nonneg hu₁_pos.le]; exact heq2_1⟩
    have : (u₁.natAbs : ℤ) = u₁ := Int.natAbs_of_nonneg hu₁_pos.le
    omega

/-- **Lemma 3 (unconditional $n \equiv 3 \pmod{4}$ theorem)** (`square_problem_02.tex:79–82`):
for any natural number $n \equiv 3 \pmod{4}$ such that both $n$ and $n^2 + 4$ are prime, no
rational-distance square configuration has side-length $z$ equal to $n$ times a margin. -/
theorem lemma3_of_mod_four_eq_three {n : ℕ}
    (hn : Nat.Prime n) (hn4 : n % 4 = 3) (hnp : Nat.Prime (n ^ 2 + 4)) :
    RationalDistanceSquareSideRatioConjecture n := by
  rw [rationalDistanceSquareSideRatioConjecture_iff]
  have hn_pos : 0 < (n : ℤ) := Int.natCast_pos.mpr hn.pos
  have hn_odd : (n : ℤ) % 2 = 1 := by omega
  have h_even_y : ∀ {x y z : ℤ}, IsPrimitiveRationalDistanceSquare x y z →
      x % 2 = 1 → z = (n : ℤ) * y → False := by
    intro x y z hprim hx_odd hzy
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨hx_pos, hx_lt, hy_pos, hy_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
    have hzx_pos : 0 < z - x := by linarith
    have hz_even : z % 2 = 0 := (even_z_and_odd_even_of_isPrimitive hprim).1
    have hzx_odd : (z - x) % 2 = 1 := by omega
    have hgcd_xy : Int.gcd x y = 1 := by
      have hdvd_z : (Int.gcd x y : ℤ) ∣ z := by
        rw [hzy]
        exact dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) (n : ℤ)
      have h1 : Int.gcd (Int.gcd x y : ℤ) z = Int.gcd x y := by
        simpa [Int.gcd_eq_natAbs] using Nat.gcd_eq_left (Int.natCast_dvd.mp hdvd_z)
      have h2 := hprim.gcd_eq_one
      omega
    obtain ⟨r1, hr1⟩ := hsq.isSquare_origin
    obtain ⟨r2, hr2⟩ := hsq.isSquare_bottomRight
    let b₀ := |r1|
    let c₀ := |r2|
    have hb₀_sq : x * x + y * y = b₀ * b₀ := by
      calc x * x + y * y = x ^ 2 + y ^ 2 := by ring
        _ = r1 * r1 := hr1
        _ = b₀ * b₀ := (abs_mul_abs_self r1).symm
    have hc₀_sq : (z - x) * (z - x) + y * y = c₀ * c₀ := by
      calc (z - x) * (z - x) + y * y = (z - x) ^ 2 + y ^ 2 := by ring
        _ = r2 * r2 := hr2
        _ = c₀ * c₀ := (abs_mul_abs_self r2).symm
    have hb₀_pos : 0 < b₀ := by
      have : 0 < x ^ 2 + y ^ 2 := by positivity
      have hr1_ne : r1 ≠ 0 := by rintro rfl; linarith
      exact abs_pos.mpr hr1_ne
    have hc₀_pos : 0 < c₀ := by
      have : 0 < (z - x) ^ 2 + y ^ 2 := by positivity
      have hr2_ne : r2 ≠ 0 := by rintro rfl; linarith
      exact abs_pos.mpr hr2_ne
    have hgcd_zxy : Int.gcd (z - x) y = 1 := by
      obtain ⟨u, v, huv⟩ : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hgcd_xy
      exact Int.isCoprime_iff_gcd_eq_one.mp
        ⟨-u, v + (n : ℤ) * u, by linear_combination huv - u * hzy⟩
    have hprim1 : PythagoreanTriple.IsPosPrimitive x y b₀ :=
      ⟨hb₀_sq, hx_pos, hy_pos, hb₀_pos, hgcd_xy⟩
    have hprim2 : PythagoreanTriple.IsPosPrimitive (z - x) y c₀ :=
      ⟨hc₀_sq, hzx_pos, hy_pos, hc₀_pos, hgcd_zxy⟩
    obtain ⟨u₁, v₁, hv₁_pos, hvu₁, huv₁_cop, _, hx_eq, hy_eq1, _⟩ :=
      hprim1.exists_euclid_of_odd_left hx_odd
    obtain ⟨u₂, v₂, hv₂_pos, hvu₂, huv₂_cop, _, hzx_eq, hy_eq2, _⟩ :=
      hprim2.exists_euclid_of_odd_left hzx_odd
    have hu₁_pos : 0 < u₁ := by linarith
    have hu₂_pos : 0 < u₂ := by linarith
    obtain ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos,
        _, _, had_cop, hbc_cop, _, _,
        hu₁_eq, hv₁_eq, hu₂_eq, hv₂_eq⟩ :=
      exists_four_factor_of_mul_eq_mul hu₁_pos hu₂_pos hv₂_pos
        huv₁_cop huv₂_cop (by linarith)
    have hsum : (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2) = 2 * (n : ℤ) * a * b * c * d := by
      calc (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2)
          = (a * b) ^ 2 - (c * d) ^ 2 + ((a * c) ^ 2 - (b * d) ^ 2) := by ring
        _ = (u₁ ^ 2 - v₁ ^ 2) + (u₂ ^ 2 - v₂ ^ 2) := by
            rw [← hu₁_eq, ← hv₁_eq, ← hu₂_eq, ← hv₂_eq]
        _ = x + (z - x) := by rw [← hx_eq, ← hzx_eq]
        _ = z := by ring
        _ = (n : ℤ) * y := hzy
        _ = (n : ℤ) * (2 * u₁ * v₁) := by rw [hy_eq1]
        _ = (n : ℤ) * (2 * (a * b) * (c * d)) := by rw [hu₁_eq, hv₁_eq]
        _ = 2 * (n : ℤ) * a * b * c * d := by ring
    have ha2d2_pos : 0 < a ^ 2 - d ^ 2 := by
      have : 0 < (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2) := by rw [hsum]; positivity
      exact pos_of_mul_pos_left this (by positivity)
    have had_both_odd : a % 2 = 1 ∧ d % 2 = 1 := by
      by_contra hnot
      have had_not_both_even : ¬ (a % 2 = 0 ∧ d % 2 = 0) := by
        rintro ⟨ha2, hd2⟩
        have h2 : 2 ∣ Int.gcd a d :=
          Int.dvd_gcd (Int.dvd_of_emod_eq_zero ha2) (Int.dvd_of_emod_eq_zero hd2)
        rw [had_cop] at h2; revert h2; decide
      have had_one_even : (a * d) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2 <;>
        · rw [Int.mul_emod, ha2, hd2]; omega
      have hbc_odd : b % 2 = 1 ∧ c % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
        · have hd2 : d % 2 = 1 := by omega
          have hu₁_even : u₁ % 2 = 0 := by rw [hu₁_eq, Int.mul_emod, ha2, zero_mul, Int.zero_emod]
          have hv₁_odd : v₁ % 2 = 1 := by omega
          have hu₂_even : u₂ % 2 = 0 := by rw [hu₂_eq, Int.mul_emod, ha2, zero_mul, Int.zero_emod]
          have hv₂_odd : v₂ % 2 = 1 := by omega
          exact ⟨(odd_and_odd_of_mul_odd (hv₂_eq ▸ hv₂_odd)).1,
                 (odd_and_odd_of_mul_odd (hv₁_eq ▸ hv₁_odd)).1⟩
        · have hd2 : d % 2 = 0 := by omega
          have hv₁_even : v₁ % 2 = 0 := by rw [hv₁_eq, Int.mul_emod, hd2, mul_zero, Int.zero_emod]
          have hu₁_odd : u₁ % 2 = 1 := by omega
          have hv₂_even : v₂ % 2 = 0 := by rw [hv₂_eq, Int.mul_emod, hd2, mul_zero, Int.zero_emod]
          have hu₂_odd : u₂ % 2 = 1 := by omega
          exact ⟨(odd_and_odd_of_mul_odd (hu₁_eq ▸ hu₁_odd)).2,
                 (odd_and_odd_of_mul_odd (hu₂_eq ▸ hu₂_odd)).2⟩
      have hb4 := sq_emod_four_of_odd hbc_odd.1
      have hc4 := sq_emod_four_of_odd hbc_odd.2
      have had_odd : (a ^ 2 - d ^ 2) % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2
        · omega
        · have hd4' := sq_emod_four_of_odd hd2
          obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero ha2
          have hk2 : (2 * k) ^ 2 % 2 = 0 := by
            have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
            rw [this, Int.mul_emod_right]
          omega
        · have ha4' := sq_emod_four_of_odd ha2
          obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hd2
          have hk2 : (2 * k) ^ 2 % 2 = 0 := by
            have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
            rw [this, Int.mul_emod_right]
          omega
        · omega
      have hlhs4 : ((a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2)) % 4 = 2 := by
        have h1 : (a ^ 2 - d ^ 2) % 4 = 1 ∨ (a ^ 2 - d ^ 2) % 4 = 3 := by omega
        have h2 : (b ^ 2 + c ^ 2) % 4 = 2 := by omega
        rcases h1 with h1 | h1 <;>
        · rw [Int.mul_emod, h1, h2]; decide
      have hrhs4 : (2 * (n : ℤ) * a * b * c * d) % 4 = 0 := by
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero had_one_even
        have : 2 * (n : ℤ) * a * b * c * d = 4 * ((n : ℤ) * k * b * c) := by
          calc 2 * (n : ℤ) * a * b * c * d = 2 * (n : ℤ) * (a * d) * b * c := by ring
            _ = 2 * (n : ℤ) * (2 * k) * b * c := by rw [hk]
            _ = 4 * ((n : ℤ) * k * b * c) := by ring
        rw [this, Int.mul_emod_right]
      rw [hsum] at hlhs4
      omega
    rcases had_both_odd with ⟨ha_odd, hd_odd⟩
    obtain ⟨u, hu_eq⟩ : (2 : ℤ) ∣ a + d := Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨v, hv_eq⟩ : (2 : ℤ) ∣ a - d := Int.dvd_of_emod_eq_zero (by omega)
    have ha_uv : a = u + v := by linarith
    have hd_uv : d = u - v := by linarith
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by
      have h4uv : 0 < (4 * u) * v := by
        have : (4 * u) * v = a ^ 2 - d ^ 2 := by rw [ha_uv, hd_uv]; ring
        rw [this]; exact ha2d2_pos
      exact pos_of_mul_pos_right h4uv (by positivity)
    have huv_cop : Int.gcd u v = 1 := by
      obtain ⟨x1, y1, hxy1⟩ : IsCoprime a d := Int.isCoprime_iff_gcd_eq_one.mpr had_cop
      exact Int.isCoprime_iff_gcd_eq_one.mp
        ⟨x1 + y1, x1 - y1, by linear_combination hxy1 - x1 * ha_uv - y1 * hd_uv⟩
    have hmul_uv : (2 * u * v) * (b ^ 2 + c ^ 2) = (u ^ 2 - v ^ 2) * ((n : ℤ) * b * c) := by
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
      calc 2 * ((2 * u * v) * (b ^ 2 + c ^ 2))
          = (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2) := by rw [ha_uv, hd_uv]; ring
        _ = 2 * (n : ℤ) * a * b * c * d := hsum
        _ = 2 * ((u ^ 2 - v ^ 2) * ((n : ℤ) * b * c)) := by rw [ha_uv, hd_uv]; ring
    have hcop_uv_left : IsCoprime (2 * u * v) (u ^ 2 - v ^ 2) := by
      have huv_isCop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv_cop
      have h2_odd : (u ^ 2 - v ^ 2) % 2 = 1 := by
        have : u ^ 2 - v ^ 2 = a * d := by rw [ha_uv, hd_uv]; ring
        rw [this, Int.mul_emod, ha_odd, hd_odd]; decide
      have h2_cop : IsCoprime (2 : ℤ) (u ^ 2 - v ^ 2) :=
        IsCoprime.symm ⟨1, -((u ^ 2 - v ^ 2) / 2), by omega⟩
      have hu_cop : IsCoprime u (u ^ 2 - v ^ 2) := by
        obtain ⟨x1, y1, hxy1⟩ := huv_isCop.pow (m := 2) (n := 2)
        exact ⟨x1 * u + y1 * u, -y1, by linear_combination hxy1⟩
      have hv_cop : IsCoprime v (u ^ 2 - v ^ 2) := by
        obtain ⟨x1, y1, hxy1⟩ := huv_isCop.pow (m := 2) (n := 2)
        exact ⟨(x1 + y1) * v, x1, by linear_combination hxy1⟩
      exact (h2_cop.mul_left hu_cop).mul_left hv_cop
    have hcop_bc_right : IsCoprime ((n : ℤ) * b * c) (b ^ 2 + c ^ 2) := by
      have hbc_isCop : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc_cop
      have hb_cop : IsCoprime b (b ^ 2 + c ^ 2) := by
        obtain ⟨x1, y1, hxy1⟩ := hbc_isCop.pow (m := 2) (n := 2)
        exact ⟨x1 * b - y1 * b, y1, by linear_combination hxy1⟩
      have hc_cop : IsCoprime c (b ^ 2 + c ^ 2) := by
        obtain ⟨x1, y1, hxy1⟩ := hbc_isCop.pow (m := 2) (n := 2)
        exact ⟨y1 * c - x1 * c, x1, by linear_combination hxy1⟩
      have hn_not_dvd : ¬ ((n : ℤ) ∣ b ^ 2 + c ^ 2) :=
        not_prime_dvd_sq_add_sq_of_mod_four_eq_three hn hn4 hbc_cop
      have hn_cop : IsCoprime (n : ℤ) (b ^ 2 + c ^ 2) :=
        (Nat.prime_iff_prime_int.mp hn).coprime_iff_not_dvd.mpr hn_not_dvd
      exact (hn_cop.mul_left hb_cop).mul_left hc_cop
    obtain ⟨h2uv_eq, hu2v2_eq⟩ :=
      eq_and_eq_of_mul_eq_mul_of_isCoprime (by positivity) (by positivity)
        hcop_uv_left hcop_bc_right hmul_uv
    exact not_exists_prime_ratio_descent_eq hn hn4 hnp ⟨u.natAbs, v, b, c,
      Int.natAbs_pos.mpr hu_pos.ne', hv_pos, hb_pos, hc_pos,
      by rwa [Int.natAbs_of_nonneg hu_pos.le], hbc_cop,
      by rw [Int.natAbs_of_nonneg hu_pos.le]; exact hu2v2_eq,
      by rw [Int.natAbs_of_nonneg hu_pos.le]; exact h2uv_eq⟩
  intro x y z hratio hsq
  obtain ⟨g, x₀, y₀, z₀, hg_pos, hx_eq, hy_eq, hz_eq, hprim⟩ := hsq.exists_primitive
  have hcancel : ∀ {A B : ℤ}, g * A = g * B → A = B := fun h ↦ mul_left_cancel₀ hg_pos.ne' h
  have hratio₀ : z₀ = (n : ℤ) * x₀ ∨ z₀ = (n : ℤ) * (z₀ - x₀) ∨
      z₀ = (n : ℤ) * y₀ ∨ z₀ = (n : ℤ) * (z₀ - y₀) := by
    rcases hratio with h | h | h | h
    · exact Or.inl (hcancel (by linear_combination -hz_eq + h + (n : ℤ) * hx_eq))
    · exact Or.inr (Or.inl (hcancel (by linear_combination -hz_eq + h + (n : ℤ) * (hz_eq - hx_eq))))
    · exact Or.inr (Or.inr (Or.inl (hcancel (by linear_combination -hz_eq + h + (n : ℤ) * hy_eq))))
    · exact Or.inr (Or.inr (Or.inr (hcancel
        (by linear_combination -hz_eq + h + (n : ℤ) * (hz_eq - hy_eq)))))
  have h_all : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c → a % 2 = 1 →
      (c = (n : ℤ) * a ∨ c = (n : ℤ) * (c - a) ∨ c = (n : ℤ) * b ∨ c = (n : ℤ) * (c - b)) →
      False := by
    intro a b c hprim' ha_odd hr
    obtain ⟨hca, hcza⟩ := lemma3_odd_margin hprim' ha_odd hn hnp
    rcases hr with h | h | h | h
    · exact hca h
    · exact hcza h
    · exact h_even_y hprim' ha_odd h
    · exact h_even_y hprim'.reflect_y ha_odd h
  rcases (even_z_and_odd_even_of_isPrimitive hprim).2 with ⟨hx_odd, _⟩ | ⟨_, hy_odd⟩
  · exact h_all hprim hx_odd hratio₀
  · apply h_all hprim.swap_xy hy_odd
    rcases hratio₀ with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Lemma 3 (unconditional $n = 3$ theorem for $z = 60$)** (`square_problem_02.tex:79–82, 258`):
for $z = 60$, no rational-distance square configuration $(x, y, 60)$ satisfies $y = 20$ or
$y = 40$ (where $60 = 3 \cdot 20$ with $3$ and $3^2 + 4 = 13$ both prime). -/
theorem lemma3_three_at_sixty {x y : ℤ}
    (hy : y = 20 ∨ y = 40) : ¬ IsRationalDistanceSquare x y 60 := by
  have h3 := lemma3_of_mod_four_eq_three (n := 3) (by decide) (by decide) (by decide)
  rw [rationalDistanceSquareSideRatioConjecture_iff] at h3
  apply h3 x y 60
  rcases hy with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))

/-! ### Unconditional Lemma 3 for $n = 5$ -/

private lemma not_exists_five_ratio_descent :
    ¬ ∃ m : ℕ, ∃ y a b : ℤ, 0 < m ∧ 0 < y ∧ m % 2 = 1 ∧ Int.gcd (m : ℤ) y = 1 ∧
      (m : ℤ) ^ 2 + y ^ 2 = a ^ 2 ∧ (m : ℤ) ^ 2 + 16 * y ^ 2 = b ^ 2 := by
  classical
  intro hex
  let m : ℕ := Nat.find hex
  obtain ⟨y, a0, b0, hm_pos, hy_pos, hm_odd, hcop_xy, ha_sq, hb_sq⟩ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, (∃ y' a' b' : ℤ, 0 < k ∧ 0 < y' ∧ k % 2 = 1 ∧ Int.gcd (k : ℤ) y' = 1 ∧
      (k : ℤ) ^ 2 + y' ^ 2 = a' ^ 2 ∧ (k : ℤ) ^ 2 + 16 * y' ^ 2 = b' ^ 2) → m ≤ k :=
    fun k hk ↦ Nat.find_min' hex hk
  let x : ℤ := (m : ℤ)
  have hx_pos : 0 < x := Int.natCast_pos.mpr hm_pos
  have hx_odd : x % 2 = 1 := by omega
  let a : ℤ := |a0|
  let b : ℤ := |b0|
  have ha_eq : x * x + y * y = a * a := by
    calc x * x + y * y = x ^ 2 + y ^ 2 := by ring
      _ = a0 ^ 2 := ha_sq
      _ = a0 * a0 := sq a0
      _ = a * a := (abs_mul_abs_self a0).symm
  have hb_eq : x * x + (4 * y) * (4 * y) = b * b := by
    calc x * x + (4 * y) * (4 * y) = x ^ 2 + 16 * y ^ 2 := by ring
      _ = b0 ^ 2 := hb_sq
      _ = b0 * b0 := sq b0
      _ = b * b := (abs_mul_abs_self b0).symm
  have ha_pos : 0 < a := by
    have : 0 < x ^ 2 + y ^ 2 := by positivity
    have : a0 ≠ 0 := by rintro rfl; linarith
    exact abs_pos.mpr this
  have hb_pos : 0 < b := by
    have : 0 < x ^ 2 + 16 * y ^ 2 := by positivity
    have : b0 ≠ 0 := by rintro rfl; linarith
    exact abs_pos.mpr this
  have hcop_x4y : Int.gcd x (4 * y) = 1 := by
    have hx4 : IsCoprime x 4 := isCoprime_two_pow_of_odd hx_odd 2
    exact Int.isCoprime_iff_gcd_eq_one.mp
      (hx4.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hcop_xy))
  have hprim1 : PythagoreanTriple.IsPosPrimitive x y a :=
    ⟨ha_eq, hx_pos, hy_pos, ha_pos, hcop_xy⟩
  have hprim2 : PythagoreanTriple.IsPosPrimitive x (4 * y) b :=
    ⟨hb_eq, hx_pos, by positivity, hb_pos, hcop_x4y⟩
  obtain ⟨u₁, v₁, hv₁_pos, hvu₁, huv₁_cop, _, hx_eq1, hy_eq1, _⟩ :=
    hprim1.exists_euclid_of_odd_left hx_odd
  obtain ⟨u₂, v₂, hv₂_pos, hvu₂, huv₂_cop, _, hx_eq2, hy_eq2, _⟩ :=
    hprim2.exists_euclid_of_odd_left hx_odd
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by linarith
  have hu₂v₂_prod : u₂ * v₂ = 4 * u₁ * v₁ := by linarith
  have hu₁_lt_x : u₁ < x := by
    by_cases huv_small : u₁ = 2 ∧ v₁ = 1
    · rcases huv_small with ⟨rfl, rfl⟩
      have hx3 : x = 3 := by linarith
      have hy4 : y = 4 := by linarith
      have hb265 : b * b = 265 := by
        calc b * b = x * x + (4 * y) * (4 * y) := hb_eq.symm
          _ = 265 := by rw [hx3, hy4]; ring
      have hb16 : b ≤ 16 ∨ 17 ≤ b := by omega
      rcases hb16 with hle | hge
      · have : b * b ≤ 16 * 16 := mul_self_le_mul_self hb_pos.le hle
        omega
      · have : 17 * 17 ≤ b * b := mul_self_le_mul_self (by decide) hge
        omega
    · have hu_gt2 : 3 ≤ u₁ := by omega
      have h_sub : u₁ < u₁ ^ 2 - v₁ ^ 2 := by
        have hv1_lt : v₁ * v₁ ≤ (u₁ - 1) * (u₁ - 1) :=
          mul_self_le_mul_self hv₁_pos.le (by omega)
        have h3u : 3 * u₁ ≤ u₁ * u₁ :=
          mul_le_mul_of_nonneg_right hu_gt2 hu₁_pos.le
        have hsq_u : u₁ ^ 2 = u₁ * u₁ := sq u₁
        have hsq_v : v₁ ^ 2 = v₁ * v₁ := sq v₁
        have hsq_u1 : (u₁ - 1) * (u₁ - 1) = u₁ * u₁ - 2 * u₁ + 1 := by ring
        linarith
      linarith
  have hu₂_not_both_even : ¬ (u₂ % 2 = 0 ∧ v₂ % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have hd : 2 ∣ Int.gcd u₂ v₂ :=
      Int.dvd_gcd (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
    rw [huv₂_cop] at hd; revert hd; decide
  have hu₂_par_cases : (u₂ % 2 = 1 ∧ v₂ % 2 = 0) ∨ (u₂ % 2 = 0 ∧ v₂ % 2 = 1) := by omega
  rcases hu₂_par_cases with ⟨hu₂_odd, hv₂_even⟩ | ⟨hu₂_even, hv₂_odd⟩
  · have hu₂_cop4 : IsCoprime u₂ 4 := isCoprime_two_pow_of_odd hu₂_odd 2
    have h4v₂ : (4 : ℤ) ∣ v₂ := hu₂_cop4.symm.dvd_of_dvd_mul_left ⟨u₁ * v₁, by linarith⟩
    obtain ⟨v₂', rfl⟩ := h4v₂
    have hv₂'_pos : 0 < v₂' := by linarith
    have hu₂v₂'_cop : Int.gcd u₂ v₂' = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr huv₂_cop).of_mul_right_right
    have hprod' : u₂ * v₂' = u₁ * v₁ := by linarith
    obtain ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos,
        _, _, hps_cop, hqr_cop, _, _,
        hu₂_eq, hv₂'_eq, hu₁_eq, hv₁_eq⟩ :=
      exists_four_factor_of_mul_eq_mul hu₂_pos hu₁_pos hv₁_pos hu₂v₂'_cop huv₁_cop hprod'
    have hp_odd : p % 2 = 1 := (odd_and_odd_of_mul_odd (hu₂_eq ▸ hu₂_odd)).1
    have hq_odd : q % 2 = 1 := (odd_and_odd_of_mul_odd (hu₂_eq ▸ hu₂_odd)).2
    have hpoly : p ^ 2 * (q ^ 2 - r ^ 2) = s ^ 2 * (16 * r ^ 2 - q ^ 2) := by
      have hx_eq' : u₁ ^ 2 - v₁ ^ 2 = u₂ ^ 2 - 16 * v₂' ^ 2 := by
        calc u₁ ^ 2 - v₁ ^ 2 = x := hx_eq1.symm
          _ = u₂ ^ 2 - (4 * v₂') ^ 2 := hx_eq2
          _ = u₂ ^ 2 - 16 * v₂' ^ 2 := by ring
      calc p ^ 2 * (q ^ 2 - r ^ 2)
          = (p * q) ^ 2 - (p * r) ^ 2 := by ring
        _ = u₂ ^ 2 - u₁ ^ 2 := by rw [← hu₂_eq, ← hu₁_eq]
        _ = 16 * v₂' ^ 2 - v₁ ^ 2 := by linarith
        _ = 16 * (r * s) ^ 2 - (q * s) ^ 2 := by rw [hv₂'_eq, hv₁_eq]
        _ = s ^ 2 * (16 * r ^ 2 - q ^ 2) := by ring
    have hA₀_pos : 0 < q ^ 2 - r ^ 2 := by
      by_contra hle
      have h1 : q * q ≤ r * r := by
        have : q ^ 2 ≤ r ^ 2 := by omega
        linarith [sq q, sq r]
      have h2 : 0 < 16 * (r * r) - q * q := by linarith [mul_self_pos.mpr hr_pos.ne']
      have hpoly' : (p * p) * (q * q - r * r) = (s * s) * (16 * (r * r) - q * q) := by
        calc (p * p) * (q * q - r * r) = p ^ 2 * (q ^ 2 - r ^ 2) := by ring
          _ = s ^ 2 * (16 * r ^ 2 - q ^ 2) := hpoly
          _ = (s * s) * (16 * (r * r) - q * q) := by ring
      have h_le0 : (p * p) * (q * q - r * r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg p) (by omega)
      have h_gt0 : 0 < (s * s) * (16 * (r * r) - q * q) :=
        mul_pos (mul_self_pos.mpr hs_pos.ne') h2
      omega
    have hB₀_pos : 0 < 16 * r ^ 2 - q ^ 2 := by
      have : 0 < p ^ 2 * (q ^ 2 - r ^ 2) := by positivity
      exact pos_of_mul_pos_right (hpoly ▸ this) (by positivity)
    obtain ⟨g, hg_pos, hgA, hgB, hA_eq, hB_eq⟩ :=
      gcd_factor_eq_of_coprime_sq_mul hA₀_pos hB₀_pos hp_pos hps_cop hpoly
    obtain ⟨uq, ur, huqr⟩ : IsCoprime (q ^ 2) (r ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hqr_cop).pow
    have hg_dvd_15 : g ∣ 15 := by
      have hg_15r : g ∣ 15 * r ^ 2 := by convert dvd_add hgA hgB using 1; ring
      have hg_15q : g ∣ 15 * q ^ 2 := by
        convert dvd_add (dvd_mul_of_dvd_right hgA 16) hgB using 1; ring
      have : g ∣ 15 * (uq * q ^ 2 + ur * r ^ 2) := by
        convert dvd_add (dvd_mul_of_dvd_right hg_15q uq) (dvd_mul_of_dvd_right hg_15r ur) using 1
        ring
      rwa [huqr, mul_one] at this
    have hg_eq_15 : g = 15 := by
      have h16r_eq : 16 * r ^ 2 = q ^ 2 + g * p ^ 2 := by linarith
      have h16r8 : (16 * r ^ 2) % 8 = 0 := by
        have : 16 * r ^ 2 = 8 * (2 * r ^ 2) := by ring
        rw [this, Int.mul_emod_right]
      have hq8 := sq_emod_eight_of_odd hq_odd
      have hp8 := sq_emod_eight_of_odd hp_odd
      have hg8 : g % 8 = 7 := by
        have : (q ^ 2 + g * p ^ 2) % 8 = 0 := h16r_eq ▸ h16r8
        rw [Int.add_emod, hq8, Int.mul_emod, hp8, mul_one] at this
        omega
      exact eq_fifteen_of_dvd_fifteen_of_emod_eight hg_pos hg_dvd_15 hg8
    rw [hg_eq_15] at hA_eq hB_eq
    have hr_sq : p ^ 2 + s ^ 2 = r ^ 2 := by linarith
    have hq_sq : p ^ 2 + 16 * s ^ 2 = q ^ 2 := by linarith
    have hp_lt_x : p < x := by
      have hpr : p ≤ p * r := le_mul_of_one_le_right hp_pos.le hr_pos
      linarith
    have hle := hmin p.natAbs ⟨s, r, q, Int.natAbs_pos.mpr hp_pos.ne', hs_pos,
      by omega, by rwa [Int.natAbs_of_nonneg hp_pos.le],
      by rw [Int.natAbs_of_nonneg hp_pos.le]; exact hr_sq,
      by rw [Int.natAbs_of_nonneg hp_pos.le]; exact hq_sq⟩
    have : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp_pos.le
    omega
  · have hv₂_cop4 : IsCoprime 4 v₂ := (isCoprime_two_pow_of_odd hv₂_odd 2).symm
    have h4u₂ : (4 : ℤ) ∣ u₂ := hv₂_cop4.dvd_of_dvd_mul_right ⟨u₁ * v₁, by linarith⟩
    obtain ⟨u₂', rfl⟩ := h4u₂
    have hu₂'_pos : 0 < u₂' := by linarith
    have hu₂'v₂_cop : Int.gcd u₂' v₂ = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr huv₂_cop).of_mul_left_right
    have hprod' : u₂' * v₂ = u₁ * v₁ := by linarith
    obtain ⟨a₁, b₁, c₁, d₁, ha₁_pos, hb₁_pos, hc₁_pos, hd₁_pos,
        _, _, had_cop, hbc_cop, _, _,
        hu₂'_eq, hv₂_eq, hu₁_eq, hv₁_eq⟩ :=
      exists_four_factor_of_mul_eq_mul hu₂'_pos hu₁_pos hv₁_pos hu₂'v₂_cop huv₁_cop hprod'
    have hc₁_odd : c₁ % 2 = 1 := (odd_and_odd_of_mul_odd (hv₂_eq ▸ hv₂_odd)).1
    have hd₁_odd : d₁ % 2 = 1 := (odd_and_odd_of_mul_odd (hv₂_eq ▸ hv₂_odd)).2
    have hcb_cop : Int.gcd c₁ b₁ = 1 := by rwa [Int.gcd_comm]
    have hpoly : c₁ ^ 2 * (a₁ ^ 2 + d₁ ^ 2) = b₁ ^ 2 * (16 * a₁ ^ 2 + d₁ ^ 2) := by
      have hx_eq' : u₁ ^ 2 - v₁ ^ 2 = 16 * u₂' ^ 2 - v₂ ^ 2 := by
        calc u₁ ^ 2 - v₁ ^ 2 = x := hx_eq1.symm
          _ = (4 * u₂') ^ 2 - v₂ ^ 2 := hx_eq2
          _ = 16 * u₂' ^ 2 - v₂ ^ 2 := by ring
      calc c₁ ^ 2 * (a₁ ^ 2 + d₁ ^ 2)
          = (a₁ * c₁) ^ 2 + (c₁ * d₁) ^ 2 := by ring
        _ = u₁ ^ 2 + v₂ ^ 2 := by rw [← hu₁_eq, ← hv₂_eq]
        _ = 16 * u₂' ^ 2 + v₁ ^ 2 := by linarith
        _ = 16 * (a₁ * b₁) ^ 2 + (b₁ * d₁) ^ 2 := by rw [hu₂'_eq, hv₁_eq]
        _ = b₁ ^ 2 * (16 * a₁ ^ 2 + d₁ ^ 2) := by ring
    have hA₀_pos : 0 < a₁ ^ 2 + d₁ ^ 2 := by positivity
    have hB₀_pos : 0 < 16 * a₁ ^ 2 + d₁ ^ 2 := by positivity
    obtain ⟨g, hg_pos, hgA, hgB, hA_eq, hB_eq⟩ :=
      gcd_factor_eq_of_coprime_sq_mul hA₀_pos hB₀_pos hc₁_pos hcb_cop hpoly
    obtain ⟨ua, ud, haud⟩ : IsCoprime (a₁ ^ 2) (d₁ ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr had_cop).pow
    have hg_dvd_15 : g ∣ 15 := by
      have hg_15a : g ∣ 15 * a₁ ^ 2 := by convert dvd_sub hgB hgA using 1; ring
      have hg_15d : g ∣ 15 * d₁ ^ 2 := by
        convert dvd_sub (dvd_mul_of_dvd_right hgA 16) hgB using 1; ring
      have : g ∣ 15 * (ua * a₁ ^ 2 + ud * d₁ ^ 2) := by
        convert dvd_add (dvd_mul_of_dvd_right hg_15a ua) (dvd_mul_of_dvd_right hg_15d ud) using 1
        ring
      rwa [haud, mul_one] at this
    have hg_eq_1 : g = 1 := by
      have h16a8 : (16 * a₁ ^ 2 + d₁ ^ 2) % 8 = 1 := by
        have hd8 := sq_emod_eight_of_odd hd₁_odd
        have : 16 * a₁ ^ 2 + d₁ ^ 2 = 8 * (2 * a₁ ^ 2) + d₁ ^ 2 := by ring
        omega
      have hc8 := sq_emod_eight_of_odd hc₁_odd
      have hg8 : g % 8 = 1 := by
        have : (g * c₁ ^ 2) % 8 = 1 := hB_eq ▸ h16a8
        rw [Int.mul_emod, hc8, mul_one] at this
        omega
      exact eq_one_of_dvd_fifteen_of_emod_eight hg_pos hg_dvd_15 hg8
    rw [hg_eq_1, one_mul] at hA_eq hB_eq
    have hb₁_sq : b₁ ^ 2 = d₁ ^ 2 + a₁ ^ 2 := by linarith
    have hc₁_sq : c₁ ^ 2 = d₁ ^ 2 + 16 * a₁ ^ 2 := by linarith
    have hx_quartic : x = (4 * a₁ ^ 2 - d₁ ^ 2) * (4 * a₁ ^ 2 + d₁ ^ 2) := by
      have hsub1 : (4 * u₂') ^ 2 - v₂ ^ 2 = 16 * (a₁ * b₁) ^ 2 - (c₁ * d₁) ^ 2 := by
        rw [hu₂'_eq, hv₂_eq]; ring
      have hsub2 : 16 * (a₁ * b₁) ^ 2 - (c₁ * d₁) ^ 2 =
          16 * a₁ ^ 2 * b₁ ^ 2 - c₁ ^ 2 * d₁ ^ 2 := by ring
      rw [hx_eq2, hsub1, hsub2, hb₁_sq, hc₁_sq]
      ring
    have hd₁_lt_x : d₁ < x := by
      have h4ad_pos : 0 < 4 * a₁ ^ 2 + d₁ ^ 2 := by positivity
      have h4ad_sub_pos : 0 < 4 * a₁ ^ 2 - d₁ ^ 2 := by
        have : 0 < (4 * a₁ ^ 2 - d₁ ^ 2) * (4 * a₁ ^ 2 + d₁ ^ 2) := hx_quartic ▸ hx_pos
        exact pos_of_mul_pos_left this h4ad_pos.le
      have h1_mul : 1 * (4 * a₁ ^ 2 + d₁ ^ 2) ≤ (4 * a₁ ^ 2 - d₁ ^ 2) * (4 * a₁ ^ 2 + d₁ ^ 2) :=
        mul_le_mul_of_nonneg_right h4ad_sub_pos h4ad_pos.le
      have h_d1_sq : d₁ ≤ d₁ ^ 2 := Int.le_self_sq d₁
      have h_a1_sq : 1 ≤ a₁ ^ 2 := by
        have : 1 ≤ a₁ * a₁ := mul_self_pos.mpr ha₁_pos.ne'
        linarith [sq a₁]
      linarith
    have hda_cop : Int.gcd d₁ a₁ = 1 := by rwa [Int.gcd_comm]
    have hle := hmin d₁.natAbs ⟨a₁, b₁, c₁, Int.natAbs_pos.mpr hd₁_pos.ne', ha₁_pos,
      by omega, by rwa [Int.natAbs_of_nonneg hd₁_pos.le],
      by rw [Int.natAbs_of_nonneg hd₁_pos.le]; linarith,
      by rw [Int.natAbs_of_nonneg hd₁_pos.le]; linarith⟩
    have : (d₁.natAbs : ℤ) = d₁ := Int.natAbs_of_nonneg hd₁_pos.le
    omega

/-- **Lemma 3 (unconditional $n = 5$ theorem)** (`square_problem_02.tex:79–82`): for $n = 5$
(where $5$ and $5^2 + 4 = 29$ are both prime), no rational-distance square configuration has
side-length $z$ equal to $5$ times a margin. -/
theorem lemma3_five : RationalDistanceSquareSideRatioConjecture 5 := by
  rw [rationalDistanceSquareSideRatioConjecture_iff]
  have h_even_y : ∀ {x y z : ℤ}, IsPrimitiveRationalDistanceSquare x y z →
      x % 2 = 1 → z = 5 * y → False := by
    intro x y z hprim hx_odd hzy
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨hx_pos, hx_lt, hy_pos, hy_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
    have hgcd_xy : Int.gcd x y = 1 := by
      have hdvd_z : (Int.gcd x y : ℤ) ∣ z := by
        rw [hzy]
        exact dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) 5
      have h1 : Int.gcd (Int.gcd x y : ℤ) z = Int.gcd x y := by
        simpa [Int.gcd_eq_natAbs] using Nat.gcd_eq_left (Int.natCast_dvd.mp hdvd_z)
      have h2 := hprim.gcd_eq_one
      omega
    obtain ⟨a, ha⟩ := hsq.isSquare_origin
    obtain ⟨b, hb⟩ := hsq.isSquare_topLeft
    have ha_sq : x ^ 2 + y ^ 2 = a ^ 2 := by linarith [sq a]
    have hb_sq : x ^ 2 + 16 * y ^ 2 = b ^ 2 := by
      have : x ^ 2 + (z - y) ^ 2 = b ^ 2 := by linarith [sq b]
      have hzy4 : z - y = 4 * y := by linarith
      rw [hzy4] at this
      linarith
    exact not_exists_five_ratio_descent ⟨x.natAbs, y, a, b, Int.natAbs_pos.mpr hx_pos.ne',
      hy_pos, by omega,
      by rwa [Int.natAbs_of_nonneg hx_pos.le],
      by rw [Int.natAbs_of_nonneg hx_pos.le]; exact ha_sq,
      by rw [Int.natAbs_of_nonneg hx_pos.le]; exact hb_sq⟩
  intro x y z hratio hsq
  obtain ⟨g, x₀, y₀, z₀, hg_pos, hx_eq, hy_eq, hz_eq, hprim⟩ := hsq.exists_primitive
  have hcancel : ∀ {A B : ℤ}, g * A = g * B → A = B := fun h ↦ mul_left_cancel₀ hg_pos.ne' h
  have hratio₀ : z₀ = 5 * x₀ ∨ z₀ = 5 * (z₀ - x₀) ∨ z₀ = 5 * y₀ ∨ z₀ = 5 * (z₀ - y₀) := by
    rcases hratio with h | h | h | h
    · exact Or.inl (hcancel (by linear_combination -hz_eq + h + 5 * hx_eq))
    · exact Or.inr (Or.inl (hcancel (by linear_combination -hz_eq + h + 5 * (hz_eq - hx_eq))))
    · exact Or.inr (Or.inr (Or.inl (hcancel (by linear_combination -hz_eq + h + 5 * hy_eq))))
    · exact Or.inr (Or.inr (Or.inr (hcancel (by linear_combination -hz_eq + h +
      5 * (hz_eq - hy_eq)))))
  have h_all : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c → a % 2 = 1 →
      (c = 5 * a ∨ c = 5 * (c - a) ∨ c = 5 * b ∨ c = 5 * (c - b)) → False := by
    intro a b c hprim' ha_odd hr
    obtain ⟨hca, hcza⟩ := lemma3_odd_margin hprim' ha_odd (n := 5) (by decide) (by decide)
    rcases hr with h | h | h | h
    · exact hca h
    · exact hcza h
    · exact h_even_y hprim' ha_odd h
    · exact h_even_y hprim'.reflect_y ha_odd h
  rcases (even_z_and_odd_even_of_isPrimitive hprim).2 with ⟨hx_odd, _⟩ | ⟨_, hy_odd⟩
  · exact h_all hprim hx_odd hratio₀
  · apply h_all hprim.swap_xy hy_odd
    rcases hratio₀ with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Lemma 3 (general conditional formulation)** (`square_problem_02.tex:79–82`): under
`PaperLib.Diophantine.RationalDistanceSquarePrimeSideRatioHypothesis` (quoted in `[3]` from Yang
Ji's
unrefereed preprint `arXiv:2105.05250`, reducing after `lemma3_of_mod_four_eq_three` and
`lemma3_five` to primes $n > 5$ with $n \equiv 1 \pmod{4}$ and $n^2 + 4$ prime), no
rational-distance square configuration has side-length $z$ equal to $n$ times a margin. -/
theorem lemma3_conditional {x y z : ℤ} {n : ℕ}
    (hn : Nat.Prime n) (hnp : Nat.Prime (n ^ 2 + 4))
    (hconj : RationalDistanceSquarePrimeSideRatioHypothesis)
    (hratio : z = (n : ℤ) * x ∨ z = (n : ℤ) * (z - x) ∨ z = (n : ℤ) * y ∨ z = (n : ℤ) * (z - y)) :
    ¬ IsRationalDistanceSquare x y z := by
  have hn_odd := odd_of_prime_sq_add_four hn hnp
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with hn1 | hn3
  · rcases eq_or_ne n 5 with rfl | hn5
    · have h5 := lemma3_five
      rw [rationalDistanceSquareSideRatioConjecture_iff] at h5
      exact h5 x y z hratio
    · rw [rationalDistanceSquarePrimeSideRatioHypothesis_iff] at hconj
      have hn_conj := hconj n hn hnp
      rw [rationalDistanceSquareSideRatioConjecture_iff] at hn_conj
      exact hn_conj x y z hratio
  · have hn_thm := lemma3_of_mod_four_eq_three hn hn3 hnp
    rw [rationalDistanceSquareSideRatioConjecture_iff] at hn_thm
    exact hn_thm x y z hratio

/-- **Formalization sharpness witness at $n = 5 \equiv 1 \pmod{4}$** (not in
`square_problem_02.tex`): although $5$ and $5^2 + 4 = 29$ are both prime, the two-triangle
subsystem $x^2 + y^2 = a^2$, $(z - x)^2 + y^2 = d^2$ with $z = 5 y$, $\gcd(x, y, z) = 1$,
$x$ odd, $4 \mid y$, and $12 \mid z$ admits the primitive interior solution
$(x, y, z) = (391, 120, 600)$ with $391^2 + 120^2 = 409^2$ and $(600 - 391)^2 + 120^2 = 241^2$,
showing that `lemma3_five` genuinely relies on the remaining corner triangles (such as
$x^2 + (z - y)^2 = b^2$). -/
theorem two_triangle_counterexample_n_eq_five :
    Nat.Prime 5 ∧ Nat.Prime (5 ^ 2 + 4) ∧
      ∃ x y z : ℤ, 0 < x ∧ x < z ∧ 0 < y ∧ y < z ∧
        Int.gcd (Int.gcd x y) z = 1 ∧ x % 2 = 1 ∧ (4 : ℤ) ∣ y ∧ (12 : ℤ) ∣ z ∧
        z = 5 * y ∧ IsSquare (x ^ 2 + y ^ 2) ∧ IsSquare ((z - x) ^ 2 + y ^ 2) := by
  refine ⟨by decide, by decide, 391, 120, 600,
    by decide, by decide, by decide, by decide,
    by decide, by decide, ⟨30, by decide⟩, ⟨50, by decide⟩,
    by decide, ⟨409, by decide⟩, ⟨241, by decide⟩⟩

/-- **Non-vacuity witness for single-triangle side-to-margin ratio**: $(x, y, z) = (3, 4, 15)$
satisfies $0 < x < z$, $0 < y < z$, $\gcd(x, y, z) = 1$, $z = 5 x$ (with $5$ and $5^2 + 4 = 29$
both prime), and $x^2 + y^2 = 5^2$. -/
theorem exists_single_triangle_prime_ratio_example :
    ∃ x y z : ℤ, ∃ n : ℕ, Nat.Prime n ∧ Nat.Prime (n ^ 2 + 4) ∧
      0 < x ∧ x < z ∧ 0 < y ∧ y < z ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      z = (n : ℤ) * x ∧ IsSquare (x ^ 2 + y ^ 2) := by
  exact ⟨3, 4, 15, 5, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ⟨5, by decide⟩⟩

end Papers.arxiv_2111_02888

end
