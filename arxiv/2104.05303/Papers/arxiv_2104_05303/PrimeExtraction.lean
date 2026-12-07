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

public import Papers.arxiv_2104_05303.Dissections
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Prime-Dissection Extraction for Binary Euler Products $f_u f_v$

Formalization in Lean with standard axioms of the quadratic index-uniqueness lemma and exact
prime-dissection extraction theorems for products $f_u f_v$ when $\left(\frac{-uv}{p}\right) = -1$
for a prime $p \ge 5$, together with iterative arithmetic-progression congruence steps modulo $m$,
for Rinchin Drema and Nipen Saikia, *"Arithmetic Properties For $(r,s)$-Regular Partition Functions
With Distinct Parts"* (`arXiv:2104.05303v2`).

## Main declarations

* `Papers.arxiv_2104_05303.not_dvd_of_legendreSym_neg_mul`: non-divisibility $p \nmid u$ and
  $p \nmid v$ from $\left(\frac{-uv}{p}\right) = -1$.
* `Papers.arxiv_2104_05303.cui_gu_pair_eq_of_modEq`: uniqueness of the central Cui–Gu index
  pair $k = m = (p^* - 1)/6$ satisfying
  $u \cdot \frac{3k^2+k}{2} + v \cdot \frac{3m^2+m}{2} \equiv (u + v) \frac{p^2-1}{24} \pmod{p}$
  under $\left(\frac{-uv}{p}\right) = -1$.
* `Papers.arxiv_2104_05303.coeff_prime_mul_add_eulerProd_mul` and
  `Papers.arxiv_2104_05303.dissect_prime_eulerProd_mul`: exact extraction of
  $f_{up} f_{vp}$ from $f_u f_v$ along the progression $p n + (u + v)(p^2 - 1)/24$, together with
  vanishing along $p(pn + j) + (u + v)(p^2 - 1)/24$ for $1 \le j \le p - 1$.
* `Papers.arxiv_2104_05303.dissect_prime_eulerProd_mul_step` and
  `Papers.arxiv_2104_05303.dissect_prime_sq_eulerProd_mul_step`: inductive congruence steps on
  `PowerSeries.dissect A B S` modulo $m$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Sections 4–6):

* Section 4, Proof of Theorem 1.2 (`\eqref{i13}`–`\eqref{yu1}`, lines 323–346), Section 5,
  Proof of Theorem 1.4 (`\eqref{s27}`–`\eqref{jk1}`, lines 387–401), and Section 6, Proof of
  Theorem 1.6 (`\eqref{s34}`–`\eqref{s35}`, lines 435–444):
  `not_dvd_of_legendreSym_neg_mul`, `cui_gu_pair_eq_of_modEq`,
  `coeff_prime_mul_add_eulerProd_mul`, `dissect_prime_eulerProd_mul`,
  `dissect_prime_sq_eulerProd_mul`, `coeff_prime_mul_add_eulerProd_mul_eq_zero`,
  `dissect_prime_sq_mul_add_eulerProd_mul_eq_zero`, `dissect_prime_eulerProd_mul_mod`,
  `dissect_prime_eulerProd_mul_mod_two`, `dissect_prime_eulerProd_mul_step`,
  `dissect_prime_sq_eulerProd_mul_step`, `coeff_prime_sq_mul_add_mod_eq_zero_of_dissect`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

section PrimeExtraction

/-- If $\left(\frac{-uv}{p}\right) = -1$ for a prime $p$, then $p \nmid u$ and $p \nmid v$. -/
theorem not_dvd_of_legendreSym_neg_mul {p u v : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (-(u * v : ℤ)) = -1) : ¬ p ∣ u ∧ ¬ p ∣ v := by
  constructor
  · intro hpu
    have hu0 : (u : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff u p).mpr hpu
    have h0 : ((-(u * v : ℤ) : ℤ) : ZMod p) = 0 := by push_cast; rw [hu0, zero_mul, neg_zero]
    have hleg0 : legendreSym p (-(u * v : ℤ)) = 0 := (legendreSym.eq_zero_iff p _).mpr h0
    omega
  · intro hpv
    have hv0 : (v : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff v p).mpr hpv
    have h0 : ((-(u * v : ℤ) : ℤ) : ZMod p) = 0 := by push_cast; rw [hv0, mul_zero, neg_zero]
    have hleg0 : legendreSym p (-(u * v : ℤ)) = 0 := (legendreSym.eq_zero_iff p _).mpr h0
    omega

private lemma two_dvd_three_sq_add' (k : ℤ) : (2 : ℤ) ∣ 3 * k ^ 2 + k := by
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨6 * q ^ 2 + q, by ring⟩
  · exact ⟨6 * q ^ 2 + 7 * q + 2, by ring⟩

private lemma twentyFour_mul_pent_neg' (k : ℤ) :
    24 * ((3 * k ^ 2 + k) / 2) = (6 * k + 1) ^ 2 - 1 := by
  have h := Int.mul_ediv_cancel' (two_dvd_three_sq_add' k)
  linarith [show (6 * k + 1) ^ 2 - 1 = 12 * (3 * k ^ 2 + k) by ring]

private lemma twentyFour_dvd_int_sq_sub_one' {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
  have h := Int.ofNat_dvd.mpr (twentyFour_dvd_sq_sub_one hp hp5)
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  simpa [Int.ofNat_sub hp1] using h

private lemma cast_sq_sub_one_div_twentyFour' {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = ((p : ℤ) ^ 2 - 1) / 24 := by
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hdvd := twentyFour_dvd_sq_sub_one hp hp5
  have hnat : 24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hint : (24 : ℤ) * (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
    have h' := congrArg (Nat.cast (R := ℤ)) hnat
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_pow] at h'
    simpa using h'
  have hint2 := Int.mul_ediv_cancel' (twentyFour_dvd_int_sq_sub_one' hp hp5)
  linarith

private lemma eq_pStar_index_of_dvd_six_mul_add_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hdvd : (p : ℤ) ∣ 6 * k + 1) : k = (pStar p - 1) / 6 := by
  by_contra hne
  rw [Finset.mem_Icc] at hk
  refine cui_gu_exponent_not_modEq hp hp5 hk.1 hk.2 hne ?_
  have h24 : (p : ℤ) ∣ 24 * (((p : ℤ) ^ 2 - 1) / 24 - (3 * k ^ 2 + k) / 2) := by
    have h1 : 24 * (((p : ℤ) ^ 2 - 1) / 24 - (3 * k ^ 2 + k) / 2) =
        (p : ℤ) ^ 2 - (6 * k + 1) ^ 2 := by
      rw [mul_sub, Int.mul_ediv_cancel' (twentyFour_dvd_int_sq_sub_one' hp hp5),
        twentyFour_mul_pent_neg']
      ring
    rw [h1]
    exact dvd_sub ⟨(p : ℤ), by ring⟩ (dvd_pow hdvd two_ne_zero)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd h24 with h24_dvd | hdiff
  · have hdvd_nat : p ∣ 24 := Int.ofNat_dvd.mp h24_dvd
    have hnot : ¬ p ∣ 24 := fun h ↦ by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide] at h
      rcases hp.dvd_mul.mp h with h2 | h3
      · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2)) (by omega)
      · exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
    exact absurd hdvd_nat hnot
  · exact Int.modEq_iff_dvd.mpr hdiff

/-- Quadratic index-uniqueness lemma: if $p \ge 5$ is prime and $\left(\frac{-uv}{p}\right) = -1$,
then the only pair $(k, m) \in [-(p-1)/2, (p-1)/2]^2$ satisfying
$u \frac{3k^2+k}{2} + v \frac{3m^2+m}{2} \equiv (u+v)\frac{p^2-1}{24} \pmod{p}$ is
$k = m = (p^* - 1)/6$. -/
theorem cui_gu_pair_eq_of_modEq {p u v : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1) {k m : ℤ}
    (hk : k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hm : m ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hmod : (u : ℤ) * ((3 * k ^ 2 + k) / 2) + (v : ℤ) * ((3 * m ^ 2 + m) / 2) ≡
      ((u : ℤ) + v) * (((p : ℤ) ^ 2 - 1) / 24) [ZMOD (p : ℤ)]) :
    k = (pStar p - 1) / 6 ∧ m = (pStar p - 1) / 6 := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨hpu, hpv⟩ := not_dvd_of_legendreSym_neg_mul hleg
  have h24 : 24 * ((u : ℤ) * ((3 * k ^ 2 + k) / 2) + (v : ℤ) * ((3 * m ^ 2 + m) / 2)) ≡
      24 * (((u : ℤ) + v) * (((p : ℤ) ^ 2 - 1) / 24)) [ZMOD (p : ℤ)] :=
    (Int.ModEq.refl 24).mul hmod
  have h24_lhs : 24 * ((u : ℤ) * ((3 * k ^ 2 + k) / 2) + (v : ℤ) * ((3 * m ^ 2 + m) / 2)) =
      (u : ℤ) * (6 * k + 1) ^ 2 + (v : ℤ) * (6 * m + 1) ^ 2 - ((u : ℤ) + v) := by
    calc 24 * ((u : ℤ) * ((3 * k ^ 2 + k) / 2) + (v : ℤ) * ((3 * m ^ 2 + m) / 2))
        = (u : ℤ) * (24 * ((3 * k ^ 2 + k) / 2)) + (v : ℤ) * (24 * ((3 * m ^ 2 + m) / 2)) := by
          ring
      _ = (u : ℤ) * ((6 * k + 1) ^ 2 - 1) + (v : ℤ) * ((6 * m + 1) ^ 2 - 1) := by
          rw [twentyFour_mul_pent_neg' k, twentyFour_mul_pent_neg' m]
      _ = (u : ℤ) * (6 * k + 1) ^ 2 + (v : ℤ) * (6 * m + 1) ^ 2 - ((u : ℤ) + v) := by ring
  have h24_rhs : 24 * (((u : ℤ) + v) * (((p : ℤ) ^ 2 - 1) / 24)) =
      ((u : ℤ) + v) * (p : ℤ) ^ 2 - ((u : ℤ) + v) := by
    calc 24 * (((u : ℤ) + v) * (((p : ℤ) ^ 2 - 1) / 24))
        = ((u : ℤ) + v) * (24 * (((p : ℤ) ^ 2 - 1) / 24)) := by ring
      _ = ((u : ℤ) + v) * ((p : ℤ) ^ 2 - 1) := by
          rw [Int.mul_ediv_cancel' (twentyFour_dvd_int_sq_sub_one' hp hp5)]
      _ = ((u : ℤ) + v) * (p : ℤ) ^ 2 - ((u : ℤ) + v) := by ring
  rw [h24_lhs, h24_rhs] at h24
  have hadd := h24.add_right ((u : ℤ) + v)
  simp only [sub_add_cancel] at hadd
  have hdvd_sum : (p : ℤ) ∣ (u : ℤ) * (6 * k + 1) ^ 2 + (v : ℤ) * (6 * m + 1) ^ 2 := by
    have hd := Int.modEq_iff_dvd.mp hadd
    have hp2 : (p : ℤ) ∣ ((u : ℤ) + v) * (p : ℤ) ^ 2 :=
      dvd_mul_of_dvd_right ⟨(p : ℤ), by ring⟩ _
    have hdiff := dvd_sub hp2 hd
    simpa only [sub_sub_cancel] using hdiff
  have hdvd_quad : (p : ℤ) ∣ ((u : ℤ) * (6 * k + 1)) ^ 2 -
      (-(u * v : ℤ)) * (6 * m + 1) ^ 2 := by
    have hmul : ((u : ℤ) * (6 * k + 1)) ^ 2 - (-(u * v : ℤ)) * (6 * m + 1) ^ 2 =
        (u : ℤ) * ((u : ℤ) * (6 * k + 1) ^ 2 + (v : ℤ) * (6 * m + 1) ^ 2) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd_sum _
  obtain ⟨huk, hm_dvd⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hdvd_quad
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hk_dvd : (p : ℤ) ∣ 6 * k + 1 := by
    rcases hp_int.dvd_or_dvd huk with hpu_z | hk_dvd
    · exact absurd (Int.ofNat_dvd.mp hpu_z) hpu
    · exact hk_dvd
  exact ⟨eq_pStar_index_of_dvd_six_mul_add_one hp hp5 hk hk_dvd,
    eq_pStar_index_of_dvd_six_mul_add_one hp hp5 hm hm_dvd⟩

private lemma cui_gu_exp_nonneg' (k : ℤ) : 0 ≤ (3 * k ^ 2 + k) / 2 := by
  have h := two_dvd_three_sq_add' k
  have h2 : 0 ≤ 3 * k ^ 2 + k := by
    rcases le_or_gt 0 k with hk | hk <;> nlinarith
  omega

private lemma expand_congr_idx {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m = n) (f : R⟦X⟧) : PowerSeries.expand m hm f = PowerSeries.expand n hn f := by
  subst hmn; rfl

private lemma cui_gu_theta_factor_expand (R : Type*) [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) {k : ℤ} (hk : k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)) :
    ∃ G : R⟦X⟧,
      ramanujanTheta
          (-(PowerSeries.X : R⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
          (-(PowerSeries.X : R⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) =
        PowerSeries.expand p hp.ne_zero G := by
  rw [Finset.mem_Icc] at hk
  have hodd : p % 2 = 1 := (prime_mod_six_eq_one_or_five hp hp5).elim (fun h ↦ by omega)
    (fun h ↦ by omega)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 2 * q + 1 := ⟨((p / 2 : ℕ) : ℤ), by omega⟩
  have h2a : (2 : ℤ) ∣ 3 * (p : ℤ) + 6 * k + 1 := ⟨3 * q + 3 * k + 2, by rw [hq]; ring⟩
  have h2b : (2 : ℤ) ∣ 3 * (p : ℤ) - 6 * k - 1 := ⟨3 * q - 3 * k + 1, by rw [hq]; ring⟩
  have hpos_a : 0 < (3 * (p : ℤ) + 6 * k + 1) / 2 := by omega
  have hpos_b : 0 < (3 * (p : ℤ) - 6 * k - 1) / 2 := by omega
  set a' : ℕ := ((3 * (p : ℤ) + 6 * k + 1) / 2).toNat
  set b' : ℕ := ((3 * (p : ℤ) - 6 * k - 1) / 2).toNat
  have ha'_ne : a' ≠ 0 := by omega
  have hb'_ne : b' ≠ 0 := by omega
  have ha_eq : ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat = p * a' := by
    have hmul : 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p = (p : ℤ) * (3 * (p : ℤ) + 6 * k + 1) := by
      ring
    have hdiv : (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2 =
        (p : ℤ) * ((3 * (p : ℤ) + 6 * k + 1) / 2) := by
      rw [hmul, Int.mul_ediv_assoc _ h2a]
    have ha'_cast : (a' : ℤ) = (3 * (p : ℤ) + 6 * k + 1) / 2 := Int.toNat_of_nonneg hpos_a.le
    have hcast : ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2) = ((p * a' : ℕ) : ℤ) := by
      rw [hdiv, Nat.cast_mul, ha'_cast]
    omega
  have hb_eq : ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat = p * b' := by
    have hmul : 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p = (p : ℤ) * (3 * (p : ℤ) - 6 * k - 1) := by
      ring
    have hdiv : (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2 =
        (p : ℤ) * ((3 * (p : ℤ) - 6 * k - 1) / 2) := by
      rw [hmul, Int.mul_ediv_assoc _ h2b]
    have hb'_cast : (b' : ℤ) = (3 * (p : ℤ) - 6 * k - 1) / 2 := Int.toNat_of_nonneg hpos_b.le
    have hcast : ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2) = ((p * b' : ℕ) : ℤ) := by
      rw [hdiv, Nat.cast_mul, hb'_cast]
    omega
  refine ⟨ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ a') (-(PowerSeries.X : R⟦X⟧) ^ b'), ?_⟩
  rw [expand_ramanujanTheta hp.ne_zero (by simp [ha'_ne]) (by simp [hb'_ne]), ha_eq, hb_eq]
  simp only [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul]

private lemma eulerProd_cui_gu_decomp (R : Type*) [CommRing R] {p u : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hu : u ≠ 0) :
    ∃ (G : ℤ → R⟦X⟧),
      eulerProd R u =
        (∑ k ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase ((pStar p - 1) / 6),
          k.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (u * ((3 * k ^ 2 + k) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (G k))) +
        ((pStar p - 1) / 6).negOnePow •
          ((PowerSeries.X : R⟦X⟧) ^ (u * ((p ^ 2 - 1) / 24)) *
            PowerSeries.expand p hp.ne_zero (eulerProd R (u * p))) := by
  set K : Finset ℤ := Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)
  have hG : ∀ k : ℤ, ∃ Gk : R⟦X⟧, k ∈ K →
      ramanujanTheta
          (-(PowerSeries.X : R⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
          (-(PowerSeries.X : R⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) =
        PowerSeries.expand p hp.ne_zero Gk := fun k ↦ by
    by_cases hk : k ∈ K
    · obtain ⟨Gk, hGk⟩ := cui_gu_theta_factor_expand R hp hp5 hk
      exact ⟨Gk, fun _ ↦ hGk⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose G₀ hG₀ using hG
  have hexp_comm : ∀ f : R⟦X⟧,
      PowerSeries.expand u hu (PowerSeries.expand p hp.ne_zero f) =
        PowerSeries.expand p hp.ne_zero (PowerSeries.expand u hu f) := fun f ↦ by
    rw [← PowerSeries.expand_mul (p := u) (hp := hu) p hp.ne_zero f,
      ← PowerSeries.expand_mul (p := p) (hp := hp.ne_zero) u hu f]
    exact expand_congr_idx (mul_ne_zero hu hp.ne_zero) (mul_ne_zero hp.ne_zero hu)
      (Nat.mul_comm u p) f
  refine ⟨fun k ↦ PowerSeries.expand u hu (G₀ k), ?_⟩
  have h1 := congrArg (PowerSeries.expand u hu) (eulerProd_one_eq_cui_gu_dissection R hp hp5)
  rw [expand_eulerProd, Nat.mul_one] at h1
  rw [h1, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k ∈ K := Finset.mem_of_mem_erase hk
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_mul, map_pow, PowerSeries.expand_X,
      ← pow_mul, hG₀ k hkK, hexp_comm, ← zsmul_eq_mul, ← Units.smul_def]
  · rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_mul, map_pow, PowerSeries.expand_X,
      ← pow_mul, expand_eulerProd, show u * p ^ 2 = p * (u * p) by ring,
      ← expand_eulerProd R hp.ne_zero (u * p), ← zsmul_eq_mul, ← Units.smul_def]

private lemma coeff_add_X_pow_mul_expand_eq_zero (R : Type*) [CommRing R]
    {p u v : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1)
    {k m : ℤ}
    (hk : k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hm : m ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hne : k ≠ (pStar p - 1) / 6 ∨ m ≠ (pStar p - 1) / 6)
    (H : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (p * n + (u + v) * ((p ^ 2 - 1) / 24))
        ((PowerSeries.X : R⟦X⟧) ^
            (u * ((3 * k ^ 2 + k) / 2).toNat + v * ((3 * m ^ 2 + m) / 2).toNat) *
          PowerSeries.expand p (Fact.out : Nat.Prime p).ne_zero H) = 0 := by
  have hp : Nat.Prime p := Fact.out
  set d : ℕ := p * n + (u + v) * ((p ^ 2 - 1) / 24)
  set e : ℕ := u * ((3 * k ^ 2 + k) / 2).toNat + v * ((3 * m ^ 2 + m) / 2).toNat
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · refine PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero H fun hdvd ↦ ?_
    obtain ⟨q, hq⟩ := hdvd
    have hmod : (u : ℤ) * ((3 * k ^ 2 + k) / 2) + (v : ℤ) * ((3 * m ^ 2 + m) / 2) ≡
        ((u : ℤ) + v) * (((p : ℤ) ^ 2 - 1) / 24) [ZMOD (p : ℤ)] := by
      have hcast_e : (e : ℤ) =
          (u : ℤ) * ((3 * k ^ 2 + k) / 2) + (v : ℤ) * ((3 * m ^ 2 + m) / 2) := by
        simp only [e, Nat.cast_add, Nat.cast_mul,
          Int.toNat_of_nonneg (cui_gu_exp_nonneg' k),
          Int.toNat_of_nonneg (cui_gu_exp_nonneg' m)]
      have hcast_d : (d : ℤ) = (p : ℤ) * n + ((u : ℤ) + v) * (((p : ℤ) ^ 2 - 1) / 24) := by
        simp only [d, Nat.cast_add, Nat.cast_mul, cast_sq_sub_one_div_twentyFour' hp hp5]
      have hd_eq : (d : ℤ) - (e : ℤ) = (p : ℤ) * q := by
        have h' := congrArg (Nat.cast (R := ℤ)) hq
        rw [Nat.cast_sub hle, Nat.cast_mul] at h'
        exact h'
      rw [← hcast_e, Int.modEq_iff_dvd]
      exact ⟨(q : ℤ) - n, by linarith⟩
    obtain ⟨hk0, hm0⟩ := cui_gu_pair_eq_of_modEq hp5 hleg hk hm hmod
    rcases hne with h | h
    · exact h hk0
    · exact h hm0
  · rfl

private lemma coeff_smul_X_pow_mul_expand_eq_zero (R : Type*) [CommRing R]
    {p u v : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1)
    {k m : ℤ}
    (hk : k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hm : m ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hne : k ≠ (pStar p - 1) / 6 ∨ m ≠ (pStar p - 1) / 6)
    (c : ℤ) (H : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (p * n + (u + v) * ((p ^ 2 - 1) / 24))
        (c • ((PowerSeries.X : R⟦X⟧) ^
            (u * ((3 * k ^ 2 + k) / 2).toNat + v * ((3 * m ^ 2 + m) / 2).toNat) *
          PowerSeries.expand p (Fact.out : Nat.Prime p).ne_zero H)) = 0 := by
  rw [map_zsmul, coeff_add_X_pow_mul_expand_eq_zero R hp5 hleg hk hm hne H n, smul_zero]

/-- Exact prime-dissection coefficient extraction for `eulerProd R u * eulerProd R v`:
if $p \ge 5$ is prime and $\left(\frac{-uv}{p}\right) = -1$, then
$[X^{pn + (u + v)(p^2 - 1)/24}](f_u f_v) = [X^n](f_{up} f_{vp})$. -/
theorem coeff_prime_mul_add_eulerProd_mul (R : Type*) [CommRing R] {p u v : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(u * v : ℤ)) = -1) (n : ℕ) :
    PowerSeries.coeff (p * n + (u + v) * ((p ^ 2 - 1) / 24))
        (eulerProd R u * eulerProd R v) =
      PowerSeries.coeff n (eulerProd R (u * p) * eulerProd R (v * p)) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨hpu, hpv⟩ := not_dvd_of_legendreSym_neg_mul hleg
  have hu : u ≠ 0 := fun h ↦ hpu (h ▸ dvd_zero p)
  have hv : v ≠ 0 := fun h ↦ hpv (h ▸ dvd_zero p)
  obtain ⟨Gu, hGu⟩ := eulerProd_cui_gu_decomp R hp hp5 hu
  obtain ⟨Gv, hGv⟩ := eulerProd_cui_gu_decomp R hp hp5 hv
  set K : Finset ℤ := Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)
  set k₀ : ℤ := (pStar p - 1) / 6
  set c : ℕ := (p ^ 2 - 1) / 24
  have hk₀_mem : k₀ ∈ K := pStar_sub_one_div_six_mem_Icc hp hp5
  have hk₀_exp : ((3 * k₀ ^ 2 + k₀) / 2).toNat = c := by
    have h24 : 24 * ((3 * k₀ ^ 2 + k₀) / 2) = (p : ℤ) ^ 2 - 1 := by
      have h6 : 6 * k₀ + 1 = pStar p := by
        have := Int.mul_ediv_cancel' (six_dvd_pStar_sub_one hp hp5)
        linarith
      have hpstar2 : pStar p ^ 2 = (p : ℤ) ^ 2 := by rw [pStar_def]; split_ifs <;> ring
      rw [twentyFour_mul_pent_neg' k₀, h6, hpstar2]
    have hcast := cast_sq_sub_one_div_twentyFour' hp hp5
    have hint : ((3 * k₀ ^ 2 + k₀) / 2) = ((p : ℤ) ^ 2 - 1) / 24 := by omega
    rw [hint, ← hcast, Int.toNat_natCast]
  set Su : R⟦X⟧ := ∑ k ∈ K.erase k₀,
    k.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (u * ((3 * k ^ 2 + k) / 2).toNat) *
      PowerSeries.expand p hp.ne_zero (Gu k))
  set Sv : R⟦X⟧ := ∑ m ∈ K.erase k₀,
    m.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (v * ((3 * m ^ 2 + m) / 2).toNat) *
      PowerSeries.expand p hp.ne_zero (Gv m))
  set Cu : R⟦X⟧ := k₀.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (u * c) *
    PowerSeries.expand p hp.ne_zero (eulerProd R (u * p)))
  set Cv : R⟦X⟧ := k₀.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (v * c) *
    PowerSeries.expand p hp.ne_zero (eulerProd R (v * p)))
  have hprod : eulerProd R u * eulerProd R v = Su * Sv + Su * Cv + Cu * Sv + Cu * Cv := by
    rw [hGu, hGv]; ring
  have hSuSv : PowerSeries.coeff (p * n + (u + v) * c) (Su * Sv) = 0 := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hkK := Finset.mem_of_mem_erase hk
    have hmK := Finset.mem_of_mem_erase hm
    have hne : k ≠ k₀ ∨ m ≠ k₀ := Or.inl (Finset.ne_of_mem_erase hk)
    have hterm :
        (k.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (u * ((3 * k ^ 2 + k) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (Gu k))) *
          (m.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (v * ((3 * m ^ 2 + m) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (Gv m))) =
        ((k.negOnePow : ℤ) * (m.negOnePow : ℤ)) •
          ((PowerSeries.X : R⟦X⟧) ^
              (u * ((3 * k ^ 2 + k) / 2).toNat + v * ((3 * m ^ 2 + m) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (Gu k * Gv m)) := by
      simp only [Units.smul_def, zsmul_eq_mul, Int.cast_mul, map_mul, pow_add]
      ring
    rw [hterm]
    exact coeff_smul_X_pow_mul_expand_eq_zero R hp5 hleg hkK hmK hne _ _ n
  have hSuCv : PowerSeries.coeff (p * n + (u + v) * c) (Su * Cv) = 0 := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkK := Finset.mem_of_mem_erase hk
    have hne : k ≠ k₀ ∨ k₀ ≠ k₀ := Or.inl (Finset.ne_of_mem_erase hk)
    have hterm :
        (k.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (u * ((3 * k ^ 2 + k) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (Gu k))) * Cv =
        ((k.negOnePow : ℤ) * (k₀.negOnePow : ℤ)) •
          ((PowerSeries.X : R⟦X⟧) ^
              (u * ((3 * k ^ 2 + k) / 2).toNat + v * ((3 * k₀ ^ 2 + k₀) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (Gu k * eulerProd R (v * p))) := by
      simp only [Cv, hk₀_exp, Units.smul_def, zsmul_eq_mul, Int.cast_mul, map_mul, pow_add]
      ring
    rw [hterm]
    exact coeff_smul_X_pow_mul_expand_eq_zero R hp5 hleg hkK hk₀_mem hne _ _ n
  have hCuSv : PowerSeries.coeff (p * n + (u + v) * c) (Cu * Sv) = 0 := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmK := Finset.mem_of_mem_erase hm
    have hne : k₀ ≠ k₀ ∨ m ≠ k₀ := Or.inr (Finset.ne_of_mem_erase hm)
    have hterm :
        Cu * (m.negOnePow • ((PowerSeries.X : R⟦X⟧) ^ (v * ((3 * m ^ 2 + m) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (Gv m))) =
        ((k₀.negOnePow : ℤ) * (m.negOnePow : ℤ)) •
          ((PowerSeries.X : R⟦X⟧) ^
              (u * ((3 * k₀ ^ 2 + k₀) / 2).toNat + v * ((3 * m ^ 2 + m) / 2).toNat) *
            PowerSeries.expand p hp.ne_zero (eulerProd R (u * p) * Gv m)) := by
      simp only [Cu, hk₀_exp, Units.smul_def, zsmul_eq_mul, Int.cast_mul, map_mul, pow_add]
      ring
    rw [hterm]
    exact coeff_smul_X_pow_mul_expand_eq_zero R hp5 hleg hk₀_mem hmK hne _ _ n
  have hCuCv : Cu * Cv = (PowerSeries.X : R⟦X⟧) ^ ((u + v) * c) *
      PowerSeries.expand p hp.ne_zero (eulerProd R (u * p) * eulerProd R (v * p)) := by
    have hsign : (k₀.negOnePow : ℤ) * (k₀.negOnePow : ℤ) = 1 := by
      have : k₀.negOnePow * k₀.negOnePow = 1 := by
        rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
      exact congrArg (Units.val : ℤˣ → ℤ) this
    calc Cu * Cv
        = (((k₀.negOnePow : ℤ) * (k₀.negOnePow : ℤ) : ℤ) : R⟦X⟧) *
            ((PowerSeries.X : R⟦X⟧) ^ (u * c) * (PowerSeries.X : R⟦X⟧) ^ (v * c)) *
            (PowerSeries.expand p hp.ne_zero (eulerProd R (u * p)) *
              PowerSeries.expand p hp.ne_zero (eulerProd R (v * p))) := by
          simp only [Cu, Cv, Units.smul_def, zsmul_eq_mul, Int.cast_mul]; ring
      _ = (PowerSeries.X : R⟦X⟧) ^ ((u + v) * c) *
            PowerSeries.expand p hp.ne_zero (eulerProd R (u * p) * eulerProd R (v * p)) := by
          rw [hsign, Int.cast_one, one_mul, ← pow_add, ← Nat.add_mul, ← map_mul]
  rw [hprod, map_add, map_add, map_add, hSuSv, hSuCv, hCuSv, zero_add, zero_add, zero_add, hCuCv,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul]

/-- Exact prime-dissection formula for `eulerProd R u * eulerProd R v`:
if $p \ge 5$ is prime and $\left(\frac{-uv}{p}\right) = -1$, then
$\mathrm{dissect}_{p, (u + v)(p^2 - 1)/24}(f_u f_v) = f_{up} f_{vp}$. -/
theorem dissect_prime_eulerProd_mul (R : Type*) [CommRing R] {p u v : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(u * v : ℤ)) = -1) :
    PowerSeries.dissect p ((u + v) * ((p ^ 2 - 1) / 24)) (eulerProd R u * eulerProd R v) =
      eulerProd R (u * p) * eulerProd R (v * p) := by
  ext n
  rw [PowerSeries.coeff_dissect]
  exact coeff_prime_mul_add_eulerProd_mul R hp5 hleg n

/-- Two-step prime-dissection formula recovering $f_u f_v$ from $f_u f_v$:
$\mathrm{dissect}_{p^2, (u + v)(p^2 - 1)/24}(f_u f_v) = f_u f_v$. -/
theorem dissect_prime_sq_eulerProd_mul (R : Type*) [CommRing R] {p u v : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(u * v : ℤ)) = -1) :
    PowerSeries.dissect (p ^ 2) ((u + v) * ((p ^ 2 - 1) / 24)) (eulerProd R u * eulerProd R v) =
      eulerProd R u * eulerProd R v := by
  have hp : Nat.Prime p := Fact.out
  ext n
  rw [PowerSeries.coeff_dissect, show p ^ 2 * n + (u + v) * ((p ^ 2 - 1) / 24) =
      p * (p * n) + (u + v) * ((p ^ 2 - 1) / 24) by ring,
    coeff_prime_mul_add_eulerProd_mul R hp5 hleg,
    Nat.mul_comm u p, Nat.mul_comm v p,
    ← expand_eulerProd R hp.ne_zero u, ← expand_eulerProd R hp.ne_zero v,
    ← map_mul, PowerSeries.coeff_expand_mul]

/-- Exact vanishing of non-zero residue coefficients after prime extraction:
for $1 \le j \le p - 1$,
$[X^{p(pn + j) + (u + v)(p^2 - 1)/24}](f_u f_v) = 0$. -/
theorem coeff_prime_mul_add_eulerProd_mul_eq_zero (R : Type*) [CommRing R] {p u v : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(u * v : ℤ)) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    PowerSeries.coeff (p * (p * n + j) + (u + v) * ((p ^ 2 - 1) / 24))
        (eulerProd R u * eulerProd R v) = 0 := by
  have hp : Nat.Prime p := Fact.out
  rw [coeff_prime_mul_add_eulerProd_mul R hp5 hleg (p * n + j),
    Nat.mul_comm u p, Nat.mul_comm v p,
    ← expand_eulerProd R hp.ne_zero u, ← expand_eulerProd R hp.ne_zero v, ← map_mul]
  refine PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ fun hdvd ↦ ?_
  have hmod : (p * n + j) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

/-- Dissection form of `coeff_prime_mul_add_eulerProd_mul_eq_zero`: for $1 \le j \le p - 1$,
$\mathrm{dissect}_{p^2, p j + (u + v)(p^2 - 1)/24}(f_u f_v) = 0$. -/
theorem dissect_prime_sq_mul_add_eulerProd_mul_eq_zero (R : Type*) [CommRing R] {p u v : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(u * v : ℤ)) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) :
    PowerSeries.dissect (p ^ 2) (p * j + (u + v) * ((p ^ 2 - 1) / 24))
        (eulerProd R u * eulerProd R v) = 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, map_zero, show p ^ 2 * n + (p * j + (u + v) * ((p ^ 2 - 1) / 24)) =
      p * (p * n + j) + (u + v) * ((p ^ 2 - 1) / 24) by ring]
  exact coeff_prime_mul_add_eulerProd_mul_eq_zero R hp5 hleg hj1 hjp n

/-- Composition identity for arithmetic-progression dissections:
`dissect k r (dissect A B f) = dissect (A * k) (B + A * r) f`. -/
theorem dissect_dissect {R : Type*} [Semiring R] (k r A B : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect k r (PowerSeries.dissect A B f) =
      PowerSeries.dissect (A * k) (B + A * r) f := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  rw [show A * (k * n + r) + B = A * k * n + (B + A * r) by ring]

/-- Congruence modulo $m$ under prime extraction: if $f \equiv f_u f_v \pmod{m}$, then
$\mathrm{dissect}_{p, (u + v)(p^2 - 1)/24}(f) \equiv f_{up} f_{vp} \pmod{m}$. -/
theorem dissect_prime_eulerProd_mul_mod {m p u v : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1) {f : ℤ⟦X⟧}
    (hf : SeriesModEq m f (eulerProd ℤ u * eulerProd ℤ v)) :
    SeriesModEq m (PowerSeries.dissect p ((u + v) * ((p ^ 2 - 1) / 24)) f)
      (eulerProd ℤ (u * p) * eulerProd ℤ (v * p)) := by
  have h := hf.dissect p ((u + v) * ((p ^ 2 - 1) / 24))
  rwa [dissect_prime_eulerProd_mul ℤ hp5 hleg] at h

/-- Modulo-$2$ specialization of `dissect_prime_eulerProd_mul_mod`. -/
theorem dissect_prime_eulerProd_mul_mod_two {p u v : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1) {f : ℤ⟦X⟧}
    (hf : SeriesModEq 2 f (eulerProd ℤ u * eulerProd ℤ v)) :
    SeriesModEq 2 (PowerSeries.dissect p ((u + v) * ((p ^ 2 - 1) / 24)) f)
      (eulerProd ℤ (u * p) * eulerProd ℤ (v * p)) :=
  dissect_prime_eulerProd_mul_mod hp5 hleg hf

/-- Half-step inductive prime-extraction congruence on an arbitrary dissection
`PowerSeries.dissect A B S`. -/
theorem dissect_prime_eulerProd_mul_step {m p u v A B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1) {S : ℤ⟦X⟧}
    (hS : SeriesModEq m (PowerSeries.dissect A B S) (eulerProd ℤ u * eulerProd ℤ v)) :
    SeriesModEq m (PowerSeries.dissect (A * p) (B + A * ((u + v) * ((p ^ 2 - 1) / 24))) S)
      (eulerProd ℤ (u * p) * eulerProd ℤ (v * p)) := by
  rw [← dissect_dissect]
  exact dissect_prime_eulerProd_mul_mod hp5 hleg hS

/-- Full $p^2$-step inductive prime-extraction congruence preserving `eulerProd ℤ u * eulerProd ℤ v`
modulo $m$. -/
theorem dissect_prime_sq_eulerProd_mul_step {m p u v A B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-(u * v : ℤ)) = -1) {S : ℤ⟦X⟧}
    (hS : SeriesModEq m (PowerSeries.dissect A B S) (eulerProd ℤ u * eulerProd ℤ v)) :
    SeriesModEq m (PowerSeries.dissect (A * p ^ 2) (B + A * ((u + v) * ((p ^ 2 - 1) / 24))) S)
      (eulerProd ℤ u * eulerProd ℤ v) := by
  rw [← dissect_dissect]
  have h := hS.dissect (p ^ 2) ((u + v) * ((p ^ 2 - 1) / 24))
  rwa [dissect_prime_sq_eulerProd_mul ℤ hp5 hleg] at h

/-- Vanishing modulo $m$ along arithmetic progressions $A p (p n + j) + B + A (u + v)(p^2 - 1)/24$
for $1 \le j \le p - 1$ whenever `PowerSeries.dissect A B S` is congruent to $f_u f_v$ modulo $m$.
-/
theorem coeff_prime_sq_mul_add_mod_eq_zero_of_dissect {m p u v A B j : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(u * v : ℤ)) = -1)
    (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) {S : ℤ⟦X⟧}
    (hS : SeriesModEq m (PowerSeries.dissect A B S) (eulerProd ℤ u * eulerProd ℤ v)) (n : ℕ) :
    PowerSeries.coeff (A * p * (p * n + j) + (B + A * ((u + v) * ((p ^ 2 - 1) / 24)))) S ≡
      0 [ZMOD (m : ℤ)] := by
  have h := hS.coeff (p * (p * n + j) + (u + v) * ((p ^ 2 - 1) / 24))
  rw [PowerSeries.coeff_dissect, coeff_prime_mul_add_eulerProd_mul_eq_zero ℤ hp5 hleg hj1 hjp n,
    show A * (p * (p * n + j) + (u + v) * ((p ^ 2 - 1) / 24)) + B =
      A * p * (p * n + j) + (B + A * ((u + v) * ((p ^ 2 - 1) / 24))) by ring] at h
  exact h

end PrimeExtraction

end Papers.arxiv_2104_05303
