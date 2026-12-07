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

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Two-Dissections of Euler Infinite Products ($1/f_1^2$, $f_3^3/f_1$, $f_9/f_1$)

Characteristic-free formalization in Lean with standard axioms of the shared power-series
dissection/summation infrastructure and the $2$-dissection identities for $1/f_1^2$,
$f_3^3/f_1$, and $f_9/f_1$ over every commutative ring $R$, together with cleared-denominator
forms and `PowerSeries.dissect 2 0` / `PowerSeries.dissect 2 1` projections. (The remaining
$2$-dissections for moduli $5$ and $7$ appear in
`Papers/arxiv_2104_05303/TwoDissectionsFiveSeven.lean`.)

## Main declarations

* `Helpers`: public algebraic, dilation, rescaling, cutoff-product `HasSum`, involution, and
  theta-series helpers (`two_mul_tri_nat`, `coeff_zsmul_X_pow_eq_zero`, etc.) reused across the
  $2$-dissection proofs.
* `Papers.arxiv_2104_05303.two_dissection_inv_eulerProd_one_sq` (and `_mul`,
  `dissect_two_{zero,one}_inv_eulerProd_one_sq`): $2$-dissection of $1 / f_1^2$.
* `Papers.arxiv_2104_05303.two_dissection_eulerProd_three_cube_div_one` (and `_mul`,
  `dissect_two_{zero,one}_eulerProd_three_cube_div_one`): $2$-dissection of $f_3^3 / f_1$.
* `Papers.arxiv_2104_05303.two_dissection_eulerProd_nine_div_one` (and `_mul`,
  `dissect_two_{zero,one}_eulerProd_nine_div_one`): $2$-dissection of $f_9 / f_1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Section 2, Lemma 2.4):

* `\eqref{t1}` (lines 264–265): `two_dissection_inv_eulerProd_one_sq`.
* `\eqref{t5}` (lines 275–276): `two_dissection_eulerProd_three_cube_div_one`.
* `\eqref{t2}` (lines 266–268): `two_dissection_eulerProd_nine_div_one`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

/-! ### 1. Algebraic, Dissection, and `HasSum` Infrastructure -/

section Helpers

/-- Double of a natural-number triangular number: `2 * (n * (n + 1) / 2) = n * (n + 1)`. -/
theorem two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

/-- Double of an integer triangular number: `2 * (x * (x + 1) / 2) = x * (x + 1)`. -/
theorem two_mul_tri_int (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
  have hdvd : (2 : ℤ) ∣ x * (x + 1) := by
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Int.mul_ediv_cancel' hdvd

/-- Nonnegativity of integer triangular numbers `x * (x + 1) / 2`. -/
theorem tri_int_nonneg (x : ℤ) : 0 ≤ x * (x + 1) / 2 := by
  have h0 : 0 ≤ x * (x + 1) := by
    rcases le_or_gt 0 x with h | h <;> nlinarith
  exact Int.ediv_nonneg h0 (by decide)

/-- Double of shifted integer triangular number: `2 * (x * (x - 1) / 2) = x * (x - 1)`. -/
theorem two_mul_tri_sub_int (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  rw [show x * (x - 1) = (x - 1) * ((x - 1) + 1) by ring]
  exact two_mul_tri_int (x - 1)

/-- Nonnegativity of shifted integer triangular numbers `x * (x - 1) / 2`. -/
theorem tri_sub_int_nonneg (x : ℤ) : 0 ≤ x * (x - 1) / 2 := by
  rw [show x * (x - 1) = (x - 1) * ((x - 1) + 1) by ring]
  exact tri_int_nonneg (x - 1)

/-- Dilated multiplicative `eulerProd` identity for `ramanujanPhi`:
`φ(X^m) * f_m^2 * f_{4m}^2 = f_{2m}^5`. -/
theorem expand_ramanujanPhi_mul_eulerProd (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≠ 0) :
    PowerSeries.expand m hm (PowerSeries.ramanujanPhi R) *
        eulerProd R m ^ 2 * eulerProd R (4 * m) ^ 2 =
      eulerProd R (2 * m) ^ 5 := by
  have h := congrArg (PowerSeries.expand m hm) (ramanujanPhi_mul_eulerProd R)
  simp only [map_mul, map_pow, expand_eulerProd, mul_one] at h
  simpa only [Nat.mul_comm m 4, Nat.mul_comm m 2] using h

/-- Dilated multiplicative `eulerProd` identity for alternating `ramanujanPhi`:
`φ(-X^m) * f_{2m} = f_m^2`. -/
theorem expand_rescale_neg_one_ramanujanPhi_mul_eulerProd (R : Type*) [CommRing R]
    {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.expand m hm (PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPhi R)) *
        eulerProd R (2 * m) =
      eulerProd R m ^ 2 := by
  have h := congrArg (PowerSeries.expand m hm) (rescale_neg_one_ramanujanPhi_mul_eulerProd R)
  simp only [map_mul, map_pow, expand_eulerProd, mul_one] at h
  simpa only [Nat.mul_comm m 2] using h

/-- Dilated multiplicative `eulerProd` identity for `ramanujanPsi`:
`ψ(X^m) * f_m = f_{2m}^2`. -/
theorem expand_ramanujanPsi_mul_eulerProd (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≠ 0) :
    PowerSeries.expand m hm (PowerSeries.ramanujanPsi R) * eulerProd R m =
      eulerProd R (2 * m) ^ 2 := by
  have h := congrArg (PowerSeries.expand m hm) (ramanujanPsi_mul_eulerProd R)
  simp only [map_mul, map_pow, expand_eulerProd, mul_one] at h
  simpa only [Nat.mul_comm m 2] using h

/-- Dilated multiplicative `eulerProd` identity for `signedTriangularSeries`:
`signedTriangularSeries(X^m) * f_{2m} = f_m * f_{4m}`. -/
theorem expand_signedTriangularSeries_mul_eulerProd (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≠ 0) :
    PowerSeries.expand m hm (PowerSeries.signedTriangularSeries R) * eulerProd R (2 * m) =
      eulerProd R m * eulerProd R (4 * m) := by
  have h := congrArg (PowerSeries.expand m hm) (signedTriangularSeries_mul_eulerProd R)
  simp only [map_mul, expand_eulerProd, mul_one] at h
  simpa only [Nat.mul_comm m 2, Nat.mul_comm m 4] using h

/-- Commutation of `PowerSeries.rescale (-1)` with `PowerSeries.expand k`. -/
theorem rescale_neg_one_expand (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0)
    (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) (PowerSeries.expand k hk f) =
      PowerSeries.expand k hk (PowerSeries.rescale ((-1 : R) ^ k) f) := by
  ext n; by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_rescale, pow_mul]
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand_of_not_dvd k hk _ hd,
      PowerSeries.coeff_expand_of_not_dvd k hk _ hd, mul_zero]

/-- Sign-rescaling `PowerSeries.rescale (-1)` fixes `PowerSeries.expand k hk f` when `k` is even.
-/
theorem rescale_neg_one_expand_even (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0)
    (he : Even k) (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) (PowerSeries.expand k hk f) =
      PowerSeries.expand k hk f := by
  rw [rescale_neg_one_expand, he.neg_one_pow]
  have h1 : PowerSeries.rescale (1 : R) f = f := by ext n; simp
  rw [h1]

/-- Involution property `PowerSeries.rescale (-1) (PowerSeries.rescale (-1) f) = f`. -/
theorem rescale_neg_one_invol (R : Type*) [CommRing R] (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) (PowerSeries.rescale (-1 : R) f) = f := by
  ext n; simp [PowerSeries.coeff_rescale, ← mul_assoc, ← pow_add]

/-- Injectivity of `PowerSeries.expand m hm` for `m ≠ 0`. -/
theorem expand_injective (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (PowerSeries.expand m hm : R⟦X⟧ → R⟦X⟧) := by
  intro f g h
  have := congrArg (PowerSeries.dissect m 0) h
  simpa only [PowerSeries.dissect_expand_zero] using this

/-- Coefficient vanishing `coeff k (c • X ^ m) = 0` when `k < m`. -/
theorem coeff_zsmul_X_pow_eq_zero {c : ℤ} {m k : ℕ} (hkm : k < m) :
    PowerSeries.coeff k (c • (PowerSeries.X : ℤ⟦X⟧) ^ m) = 0 := by
  simp [PowerSeries.coeff_X_pow, Nat.ne_of_lt hkm]

/-- Coefficientwise semiring homomorphisms commute with `PowerSeries.ramanujanPsi`. -/
theorem map_ramanujanPsi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.ramanujanPsi R) = PowerSeries.ramanujanPsi S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, rfl⟩ := hn
    simp [PowerSeries.coeff_ramanujanPsi_tri]
  · push Not at hn
    simp [PowerSeries.coeff_ramanujanPsi_eq_zero _ hn]

/-- Coefficientwise ring homomorphisms commute with `PowerSeries.ramanujanPhi`. -/
theorem map_ramanujanPhi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.ramanujanPhi R) = PowerSeries.ramanujanPhi S := by
  rw [ramanujanPhi_eq_ramanujanTheta, ramanujanPhi_eq_ramanujanTheta, map_ramanujanTheta,
    PowerSeries.map_X]

/-- Sign-rescaling `ψ(-X)` equals `PowerSeries.signedTriangularSeries R`. -/
theorem rescale_neg_one_ramanujanPsi (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPsi R) =
      PowerSeries.signedTriangularSeries R := by
  ext n
  rw [PowerSeries.coeff_rescale]
  by_cases hn : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_ramanujanPsi_tri, PowerSeries.coeff_signedTriangularSeries_tri,
      mul_one, Int.negOnePow_ceilHalf_eq_negOnePow_tri, Int.negOnePow_def, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  · push Not at hn
    rw [PowerSeries.coeff_ramanujanPsi_eq_zero _ hn,
      PowerSeries.coeff_signedTriangularSeries_eq_zero _ hn, mul_zero]

/-- Product `HasSum` theorem on `ℤ⟦X⟧` under finite-cutoff degree bounds. -/
theorem hasSum_mul_of_cutoff {α β : Type*}
    {f : α → ℤ⟦X⟧} {g : β → ℤ⟦X⟧} {S T : ℤ⟦X⟧}
    (hf : HasSum f S) (hg : HasSum g T)
    (hAf : ∀ n : ℕ, ∃ A : Finset α, ∀ a ∉ A, ∀ k ≤ n, PowerSeries.coeff k (f a) = 0)
    (hBg : ∀ n : ℕ, ∃ B : Finset β, ∀ b ∉ B, ∀ k ≤ n, PowerSeries.coeff k (g b) = 0) :
    HasSum (fun p : α × β ↦ f p.1 * g p.2) (S * T) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hf hg ⊢
  intro n
  obtain ⟨A, hA⟩ := hAf n
  obtain ⟨B, hB⟩ := hBg n
  have hfin : ∀ p : α × β, p ∉ A ×ˢ B →
      PowerSeries.coeff n (f p.1 * g p.2) = 0 := by
    intro p hp
    rw [Finset.mem_product, not_and_or] at hp
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rcases hp with h1 | h2
    · rw [hA p.1 h1 kl.1 (by omega), zero_mul]
    · rw [hB p.2 h2 kl.2 (by omega), mul_zero]
  have hS : ∀ k ≤ n, PowerSeries.coeff k S = ∑ a ∈ A, PowerSeries.coeff k (f a) := by
    intro k hk
    have hsum : HasSum (fun a ↦ PowerSeries.coeff k (f a))
        (∑ a ∈ A, PowerSeries.coeff k (f a)) :=
      hasSum_sum_of_ne_finset_zero fun a ha ↦ hA a ha k hk
    exact (hf k).unique hsum
  have hT : ∀ k ≤ n, PowerSeries.coeff k T = ∑ b ∈ B, PowerSeries.coeff k (g b) := by
    intro k hk
    have hsum : HasSum (fun b ↦ PowerSeries.coeff k (g b))
        (∑ b ∈ B, PowerSeries.coeff k (g b)) :=
      hasSum_sum_of_ne_finset_zero fun b hb ↦ hB b hb k hk
    exact (hg k).unique hsum
  have hcoeff : PowerSeries.coeff n (S * T) =
      ∑ p ∈ A ×ˢ B, PowerSeries.coeff n (f p.1 * g p.2) := by
    have hprod : ∑ p ∈ A ×ˢ B, PowerSeries.coeff n (f p.1 * g p.2) =
        PowerSeries.coeff n ((∑ a ∈ A, f a) * (∑ b ∈ B, g b)) := by
      rw [Finset.sum_mul_sum, map_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]
    rw [hprod, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [hS kl.1 (by omega), hT kl.2 (by omega), map_sum, map_sum]
  rw [hcoeff]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- Monomial-product `HasSum` specialization on `ℤ⟦X⟧` under exponent cutoffs. -/
theorem hasSum_mul_X_pow_of_cutoff {α β : Type*}
    {c : α → ℤ} {d : β → ℤ} {ea : α → ℕ} {eb : β → ℕ} {S T : ℤ⟦X⟧}
    (hf : HasSum (fun a ↦ c a • (PowerSeries.X : ℤ⟦X⟧) ^ ea a) S)
    (hg : HasSum (fun b ↦ d b • (PowerSeries.X : ℤ⟦X⟧) ^ eb b) T)
    (hAa : ∀ n : ℕ, ∃ A : Finset α, ∀ a ∉ A, n < ea a)
    (hBb : ∀ n : ℕ, ∃ B : Finset β, ∀ b ∉ B, n < eb b) :
    HasSum (fun p : α × β ↦
      (c p.1 * d p.2) • (PowerSeries.X : ℤ⟦X⟧) ^ (ea p.1 + eb p.2)) (S * T) := by
  have hm := @hasSum_mul_of_cutoff α β
    (fun a ↦ c a • (PowerSeries.X : ℤ⟦X⟧) ^ ea a)
    (fun b ↦ d b • (PowerSeries.X : ℤ⟦X⟧) ^ eb b) S T hf hg
    (fun n ↦ let ⟨A, hA⟩ := hAa n
      ⟨A, fun a ha k hk ↦ coeff_zsmul_X_pow_eq_zero (Nat.lt_of_le_of_lt hk (hA a ha))⟩)
    (fun n ↦ let ⟨B, hB⟩ := hBb n
      ⟨B, fun b hb k hk ↦ coeff_zsmul_X_pow_eq_zero (Nat.lt_of_le_of_lt hk (hB b hb))⟩)
  refine hm.congr_fun fun p ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
  ring

/-- A sum over `ℤ⟦X⟧` admitting a sign-reversing involution `σ` vanishes. -/
theorem eq_zero_of_involution_neg {ι : Type*}
    {f : ι → ℤ⟦X⟧} {S : ℤ⟦X⟧} (hf : HasSum f S) (σ : ι ≃ ι)
    (hσ : ∀ i : ι, f (σ i) = -f i) : S = 0 := by
  have h1 : HasSum (fun i ↦ f (σ i)) S := σ.hasSum_iff.mpr hf
  have h2 : HasSum (fun i ↦ -f i) (-S) := hf.neg
  have h1' : HasSum (fun i ↦ -f i) S := h1.congr_fun fun i ↦ (hσ i).symm
  have heq : S = -S := h1'.unique h2
  ext n
  have hn := congrArg (PowerSeries.coeff n) heq
  rw [map_neg] at hn
  rw [map_zero]
  omega

/-- Bilateral `ℤ`-indexed expansion of `2 * PowerSeries.ramanujanPsi ℤ`. -/
theorem hasSum_two_mul_ramanujanPsi :
    HasSum (fun x : ℤ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (x * (x + 1) / 2).toNat)
      (2 * PowerSeries.ramanujanPsi ℤ) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  set A : Finset ℤ := Finset.Icc (-(d : ℤ) - 1) (d + 1)
  have hbound : ∀ x : ℤ, x ∉ A →
      PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (x * (x + 1) / 2).toNat) = 0 := by
    intro x hx
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
    have hgt : d < (x * (x + 1) / 2).toNat := by
      rcases hx with hlt | hgt
      · have : x * (x + 1) ≥ ((d : ℤ) + 1) * ((d : ℤ) + 2) := by nlinarith
        have : 2 * (d : ℤ) + 2 ≤ x * (x + 1) := by nlinarith
        omega
      · have : 2 * (d : ℤ) + 2 ≤ x * (x + 1) := by nlinarith
        omega
    simp [PowerSeries.coeff_X_pow, hgt.ne]
  suffices hsum :
      ∑ x ∈ A, PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (x * (x + 1) / 2).toNat) =
        PowerSeries.coeff d (2 * PowerSeries.ramanujanPsi ℤ) by
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hbound
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul]
  have tri_val : ∀ x : ℤ, ((x * (x + 1) / 2).toNat : ℤ) = x * (x + 1) / 2 := fun x ↦
    Int.toNat_of_nonneg (tri_int_nonneg x)
  have tri_exists : ∀ x : ℤ, ∃ k : ℕ, (x * (x + 1) / 2).toNat = k * (k + 1) / 2 := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      refine ⟨k, ?_⟩
      have hdiv : ((k : ℤ) * ((k : ℤ) + 1) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by norm_cast
      rw [hdiv, Int.toNat_natCast]
    · set k : ℕ := (-x - 1).toNat
      have hk : x = -((k : ℤ) + 1) := by omega
      refine ⟨k, ?_⟩
      have hm : x * (x + 1) = ((k * (k + 1) : ℕ) : ℤ) := by rw [hk]; push_cast; ring
      have hdiv : x * (x + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by rw [hm]; norm_cast
      rw [hdiv, Int.toNat_natCast]
  by_cases hd : ∃ k : ℕ, k * (k + 1) / 2 = d
  · obtain ⟨k, rfl⟩ := hd
    have tri_iff : ∀ x : ℤ,
        (x * (x + 1) / 2).toNat = k * (k + 1) / 2 ↔ x = k ∨ x = -((k : ℤ) + 1) := by
      intro x
      constructor
      · intro h
        have h2x := two_mul_tri_int x
        have h2k : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
          exact_mod_cast two_mul_tri_nat k
        have hint : x * (x + 1) = (k : ℤ) * ((k : ℤ) + 1) := by
          have : ((x * (x + 1) / 2).toNat : ℤ) = ((k * (k + 1) / 2 : ℕ) : ℤ) :=
            congrArg Nat.cast h
          rw [tri_val x] at this
          omega
        have hfac : (x - (k : ℤ)) * (x + (k : ℤ) + 1) = 0 := by linarith [show
          (x - (k : ℤ)) * (x + (k : ℤ) + 1) = x * (x + 1) - (k : ℤ) * ((k : ℤ) + 1) by ring]
        rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
      · rintro (rfl | rfl)
        · have hdiv : (k : ℤ) * ((k : ℤ) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by norm_cast
          rw [hdiv, Int.toNat_natCast]
        · have hm : (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = ((k * (k + 1) : ℕ) : ℤ) := by
            push_cast; ring
          have hdiv : (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) / 2 =
              ((k * (k + 1) / 2 : ℕ) : ℤ) := by
            rw [hm]; norm_cast
          rw [hdiv, Int.toNat_natCast]
    have hk_le : k ≤ k * (k + 1) / 2 := by
      rcases k with _ | k'
      · simp
      · have hk2 := two_mul_tri_nat (k' + 1)
        have h' : (k' + 1) * (k' + 1 + 1) = (k' + 1) * (k' + 2) := rfl
        have : 2 * (k' + 1) ≤ (k' + 1) * (k' + 2) := by nlinarith
        omega
    have hkA : (k : ℤ) ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk'A : -((k : ℤ) + 1) ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hne : (k : ℤ) ≠ -((k : ℤ) + 1) := by omega
    have hterm : ∀ x : ℤ,
        PowerSeries.coeff (k * (k + 1) / 2) ((PowerSeries.X : ℤ⟦X⟧) ^ (x * (x + 1) / 2).toNat) =
          if x = k ∨ x = -((k : ℤ) + 1) then 1 else 0 := by
      intro x
      rw [PowerSeries.coeff_X_pow]
      by_cases hx : x = k ∨ x = -((k : ℤ) + 1)
      · have hlhs : (x * (x + 1) / 2).toNat = k * (k + 1) / 2 := (tri_iff x).mpr hx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlhs.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      · have hlhs : (x * (x + 1) / 2).toNat ≠ k * (k + 1) / 2 := mt (tri_iff x).mp hx
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlhs,
          ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (A.filter fun x ↦ x = (k : ℤ) ∨ x = -((k : ℤ) + 1)) =
        {(k : ℤ), -((k : ℤ) + 1)} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨by rcases hx with rfl | rfl <;> assumption, hx⟩⟩
    rw [hflt, Finset.card_pair hne, PowerSeries.coeff_ramanujanPsi_tri]
    norm_num
  · push Not at hd
    have h0 : ∀ x : ℤ,
        PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (x * (x + 1) / 2).toNat) = 0 := by
      intro x
      obtain ⟨k, hk⟩ := tri_exists x
      have hne : d ≠ (x * (x + 1) / 2).toNat := by rw [hk]; exact (hd k).symm
      simp [PowerSeries.coeff_X_pow, hne]
    simp_rw [h0, Finset.sum_const_zero, PowerSeries.coeff_ramanujanPsi_eq_zero (R := ℤ) hd,
      mul_zero]

/-- Explicit form of `QAnalogue.jacobiTerm (X ^ u) (X ^ v) k` as a power of `X`. -/
theorem jacobiTerm_X_pow (R : Type*) [CommRing R] (u v : ℕ) (k : ℤ) :
    QAnalogue.jacobiTerm ((PowerSeries.X : R⟦X⟧) ^ u) ((PowerSeries.X : R⟦X⟧) ^ v) k =
      (PowerSeries.X : R⟦X⟧) ^
        (((u : ℤ) * (k * (k + 1)) + (v : ℤ) * (k * (k - 1))) / 2).toNat := by
  have hdvd : ∀ a : ℤ, (2 : ℤ) ∣ a * (a + 1) := fun a ↦
    ⟨a * (a + 1) / 2, (two_mul_tri_int a).symm⟩
  have hdvdSub : ∀ a : ℤ, (2 : ℤ) ∣ a * (a - 1) := fun a ↦ by
    rw [show a * (a - 1) = (a - 1) * ((a - 1) + 1) by ring]
    exact hdvd (a - 1)
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have ha : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_nat n
    have hb : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      rcases n with _ | m
      · simp
      · have hnat : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
          simpa [Nat.mul_comm] using two_mul_tri_nat m
        have hcast : ((m + 1) * (m + 1 - 1) / 2 : ℕ) = (m + 1) * m / 2 := rfl
        have hm1 : (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) = (((m + 1) * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [hcast, hm1]
        exact_mod_cast hnat
    have hmul : ((u * (n * (n + 1) / 2) + v * (n * (n - 1) / 2) : ℕ) : ℤ) * 2 =
        (u : ℤ) * ((n : ℤ) * ((n : ℤ) + 1)) + (v : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by
      rw [show ((u * (n * (n + 1) / 2) + v * (n * (n - 1) / 2) : ℕ) : ℤ) * 2 =
          (u : ℤ) * (2 * ((n * (n + 1) / 2 : ℕ) : ℤ)) +
          (v : ℤ) * (2 * ((n * (n - 1) / 2 : ℕ) : ℤ)) by push_cast; ring, ha, hb]
    have hd : (2 : ℤ) ∣
        (u : ℤ) * ((n : ℤ) * ((n : ℤ) + 1)) + (v : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) :=
      dvd_add (dvd_mul_of_dvd_right (hdvd n) _) (dvd_mul_of_dvd_right (hdvdSub n) _)
    omega
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have ha : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_nat n
    have hb : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
      exact_mod_cast two_mul_tri_nat (n + 1)
    have hneg : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := Int.negSucc_eq n
    have h1 : (Int.negSucc n : ℤ) * ((Int.negSucc n : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by
      rw [hneg]; ring
    have h2 : (Int.negSucc n : ℤ) * ((Int.negSucc n : ℤ) - 1) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
      rw [hneg]; ring
    have hd : (2 : ℤ) ∣
        (u : ℤ) * ((Int.negSucc n : ℤ) * ((Int.negSucc n : ℤ) + 1)) +
          (v : ℤ) * ((Int.negSucc n : ℤ) * ((Int.negSucc n : ℤ) - 1)) :=
      dvd_add (dvd_mul_of_dvd_right (hdvd _) _) (dvd_mul_of_dvd_right (hdvdSub _) _)
    have hmul : ((u * (n * (n + 1) / 2) + v * ((n + 1) * (n + 2) / 2) : ℕ) : ℤ) * 2 =
        (u : ℤ) * ((Int.negSucc n : ℤ) * ((Int.negSucc n : ℤ) + 1)) +
          (v : ℤ) * ((Int.negSucc n : ℤ) * ((Int.negSucc n : ℤ) - 1)) := by
      rw [h1, h2, show ((u * (n * (n + 1) / 2) + v * ((n + 1) * (n + 2) / 2) : ℕ) : ℤ) * 2 =
          (u : ℤ) * (2 * ((n * (n + 1) / 2 : ℕ) : ℤ)) +
          (v : ℤ) * (2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ)) by push_cast; ring, ha, hb]
    omega

/-- Bilateral series expansion of `ramanujanTheta (X ^ u) (X ^ v)` for `u ≠ 0` and `v ≠ 0`. -/
theorem hasSum_ramanujanTheta_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    HasSum
      (fun k : ℤ ↦ (PowerSeries.X : R⟦X⟧) ^
        (((u : ℤ) * (k * (k + 1)) + (v : ℤ) * (k * (k - 1))) / 2).toNat)
      (ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ u) (PowerSeries.X ^ v)) := by
  refine (hasSum_ramanujanTheta
    (by simp [hu]) (by simp [hv]) :
      HasSum (QAnalogue.jacobiTerm ((PowerSeries.X : R⟦X⟧) ^ u) (PowerSeries.X ^ v)) _).congr_fun
    fun k ↦ (jacobiTerm_X_pow R u v k).symm

/-- Bilateral `ℤ`-indexed expansion of `2 * eulerProd ℤ m ^ 3` for `m ≠ 0`. -/
theorem hasSum_two_mul_eulerProd_cube {m : ℕ} (hm : m ≠ 0) :
    HasSum
      (fun y : ℤ ↦ (y.negOnePow * (2 * y + 1)) •
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * (y * (y + 1) / 2).toNat))
      (2 * eulerProd ℤ m ^ 3) := by
  have h1 : HasSum
      (fun k : ℕ ↦ ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) •
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * (k * (k + 1) / 2)))
      (eulerProd ℤ m ^ 3) := by
    have hs := PowerSeries.hasSum_expand (PowerSeries.hasSum_jacobiCubeSeries (R := ℤ)) m hm
    rw [← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries, map_pow,
      ← eulerProd_of_ne_zero ℤ hm] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [map_smul, map_pow, PowerSeries.expand_X, ← pow_mul]
  let g : ℤ → ℤ⟦X⟧ := fun y ↦
    (y.negOnePow * (2 * y + 1)) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * (y * (y + 1) / 2).toNat)
  let s : Set ℤ := {y : ℤ | 0 ≤ y}
  let ePos : ℕ ≃ s :=
    { toFun := fun n ↦ ⟨n, Int.natCast_nonneg n⟩
      invFun := fun y ↦ y.1.toNat
      left_inv := fun n ↦ Int.toNat_natCast n
      right_inv := fun y ↦ Subtype.ext (Int.toNat_of_nonneg y.2) }
  let eNeg : ℕ ≃ ↑sᶜ :=
    { toFun := fun n ↦ ⟨-((n : ℤ) + 1), by simp [s]; omega⟩
      invFun := fun y ↦ (-y.1 - 1).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun y ↦ Subtype.ext (by
        have hy : ¬ 0 ≤ y.1 := y.2
        dsimp only
        omega) }
  have hPos : HasSum (g ∘ (↑) : s → ℤ⟦X⟧) (eulerProd ℤ m ^ 3) := by
    refine (ePos.hasSum_iff).mp (h1.congr_fun fun n ↦ ?_)
    have hdiv : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by norm_cast
    have hpow : ((n : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ n := by
      rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    dsimp only [g, ePos, Function.comp_apply, Equiv.coe_fn_mk]
    rw [hdiv, Int.toNat_natCast, hpow]
  have hNeg : HasSum (g ∘ (↑) : ↑sᶜ → ℤ⟦X⟧) (eulerProd ℤ m ^ 3) := by
    refine (eNeg.hasSum_iff).mp (h1.congr_fun fun n ↦ ?_)
    have hsign : ((-((n : ℤ) + 1)).negOnePow : ℤ) * (2 * (-((n : ℤ) + 1)) + 1) =
        (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) := by
      have hn : ((-((n : ℤ) + 1)).negOnePow : ℤ) = -((-1 : ℤ) ^ n) := by
        rw [Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, Units.val_neg,
          Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      rw [hn]; ring
    have htri : ((-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) / 2).toNat = n * (n + 1) / 2 := by
      have hm1 : (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) = ((n * (n + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have hdiv : (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) / 2 =
          ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        rw [hm1]; norm_cast
      rw [hdiv, Int.toNat_natCast]
    dsimp only [g, eNeg, Function.comp_apply, Equiv.coe_fn_mk]
    rw [hsign, htri]
  have htot := (hPos.hasSum_compl_iff).mp hNeg
  rwa [← two_mul] at htot

/-- Cutoff bound for dilated integer triangular exponents `m * (k * (k + 1) / 2).toNat`. -/
theorem cutoff_tri_int {m : ℕ} (hm : m ≠ 0) :
    ∀ n : ℕ, ∃ A : Finset ℤ, ∀ k ∉ A, n < m * (k * (k + 1) / 2).toNat := by
  intro n
  refine ⟨Finset.Icc (-(n : ℤ) - 1) (n + 1), fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hgt : n < (k * (k + 1) / 2).toNat := by
    rcases hk with hlt | hgt
    · have : k * (k + 1) ≥ ((n : ℤ) + 1) * ((n : ℤ) + 2) := by nlinarith
      have : 2 * (n : ℤ) + 2 ≤ k * (k + 1) := by nlinarith
      omega
    · have : 2 * (n : ℤ) + 2 ≤ k * (k + 1) := by nlinarith
      omega
  exact lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))

/-- Cutoff bound for dilated integer square exponents `m * k.natAbs ^ 2`. -/
theorem cutoff_natAbs_sq {m : ℕ} (hm : m ≠ 0) :
    ∀ n : ℕ, ∃ A : Finset ℤ, ∀ k ∉ A, n < m * k.natAbs ^ 2 := by
  intro n
  refine ⟨Finset.Icc (-(n : ℤ)) n, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hlt : n < k.natAbs := by
    rcases Int.natAbs_eq k with h1 | h1 <;> rcases hk with h | h <;> omega
  have hsq : n < k.natAbs ^ 2 := by
    calc n < k.natAbs := hlt
      _ ≤ k.natAbs * k.natAbs := Nat.le_mul_self _
      _ = k.natAbs ^ 2 := (sq _).symm
  exact lt_of_lt_of_le hsq (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))

/-- Bilateral expansion of `PowerSeries.expand m hm (PowerSeries.ramanujanPhi ℤ)`. -/
theorem hasSum_expand_ramanujanPhi {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun k : ℤ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * k.natAbs ^ 2))
      (PowerSeries.expand m hm (PowerSeries.ramanujanPhi ℤ)) := by
  have hs := PowerSeries.hasSum_expand (PowerSeries.hasSum_ramanujanPhi (R := ℤ)) m hm
  refine hs.congr_fun fun k ↦ ?_
  rw [map_pow, PowerSeries.expand_X, ← pow_mul]

/-- Bilateral expansion of `PowerSeries.expand m hm (PowerSeries.rescale (-1) (ramanujanPhi ℤ))`.
-/
theorem hasSum_expand_rescale_neg_one_ramanujanPhi {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun k : ℤ ↦ (k.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * k.natAbs ^ 2))
      (PowerSeries.expand m hm (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by
  have hs := PowerSeries.hasSum_expand
    (PowerSeries.hasSum_rescale_neg_one_ramanujanPhi (R := ℤ)) m hm
  refine hs.congr_fun fun k ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, map_pow,
    PowerSeries.expand_X, ← pow_mul]

/-- Bilateral expansion of `2 * PowerSeries.expand m hm (PowerSeries.ramanujanPsi ℤ)`. -/
theorem hasSum_two_mul_expand_ramanujanPsi {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun x : ℤ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * (x * (x + 1) / 2).toNat))
      (2 * PowerSeries.expand m hm (PowerSeries.ramanujanPsi ℤ)) := by
  have hs := PowerSeries.hasSum_expand hasSum_two_mul_ramanujanPsi m hm
  rw [map_mul, map_ofNat] at hs
  refine hs.congr_fun fun x ↦ ?_
  rw [map_pow, PowerSeries.expand_X, ← pow_mul]

/-- Vanishing of the odd-weighted bilateral series `∑ v : ℤ, (-1)^v * 2v * X^{m v^2}` for
`m ≠ 0`. -/
theorem hasSum_odd_int_negOnePow_mul_X_pow_sq {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun v : ℤ ↦ (v.negOnePow * (2 * v)) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * v.natAbs ^ 2))
      0 := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  set A' : Finset ℤ := Finset.Icc (-(d : ℤ)) d
  have hfin : ∀ v : ℤ, v ∉ A' →
      PowerSeries.coeff d
        ((v.negOnePow * (2 * v)) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * v.natAbs ^ 2)) = 0 := by
    intro v hv
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hv
    have hlt : d < v.natAbs := by
      rcases Int.natAbs_eq v with h1 | h1 <;> rcases hv with h | h <;> omega
    have hgt : d < m * v.natAbs ^ 2 :=
      lt_of_lt_of_le (lt_of_lt_of_le hlt (by rw [sq]; exact Nat.le_mul_self _))
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))
    exact coeff_zsmul_X_pow_eq_zero hgt
  have hsum : ∑ v ∈ A', PowerSeries.coeff d
      ((v.negOnePow * (2 * v)) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * v.natAbs ^ 2)) = 0 := by
    have hneg : ∑ v ∈ A', PowerSeries.coeff d
        ((v.negOnePow * (2 * v)) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * v.natAbs ^ 2)) =
        - ∑ v ∈ A', PowerSeries.coeff d
          ((v.negOnePow * (2 * v)) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * v.natAbs ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ (fun v _ ↦ neg_neg v) (fun v _ ↦ neg_neg v)
        fun v _ ↦ ?_
      · intro v hv; rw [Finset.mem_Icc] at hv ⊢; omega
      · intro v hv; rw [Finset.mem_Icc] at hv ⊢; omega
      · rw [← map_neg]
        congr 1
        have h1 : ((-v).negOnePow : ℤ) * (2 * (-v)) = -((v.negOnePow : ℤ) * (2 * v)) := by
          rw [Int.negOnePow_neg]; ring
        have h2 : (-v).natAbs = v.natAbs := Int.natAbs_neg v
        rw [h1, h2, neg_smul, neg_neg]
    omega
  rw [map_zero, ← hsum]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- Nonzero integer constants cast to nonzero power series in `ℤ⟦X⟧`. -/
theorem int_cast_powerSeries_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (m : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_intCast, map_zero] at this
  exact hm this

/-- Vanishing of the alternating triangular series `∑ u : ℤ, (-1)^u * X^{m u(u+1)/2}` for
`m ≠ 0`. -/
theorem hasSum_int_negOnePow_X_pow_tri {m : ℕ} (hm : m ≠ 0) :
    HasSum
      (fun u : ℤ ↦ (u.negOnePow : ℤ) •
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * (u * (u + 1) / 2).toNat))
      0 := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  set A : Finset ℤ := Finset.Icc (-(d : ℤ) - 2) (d + 1)
  have hfin : ∀ u : ℤ, u ∉ A →
      PowerSeries.coeff d
        ((u.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * (u * (u + 1) / 2).toNat)) = 0 := by
    intro u hu
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hu
    have hgt : d < (u * (u + 1) / 2).toNat := by
      rcases hu with hlt | hgt
      · have : u * (u + 1) ≥ ((d : ℤ) + 1) * ((d : ℤ) + 2) := by nlinarith
        have : 2 * (d : ℤ) + 2 ≤ u * (u + 1) := by nlinarith
        omega
      · have : 2 * (d : ℤ) + 2 ≤ u * (u + 1) := by nlinarith
        omega
    exact coeff_zsmul_X_pow_eq_zero
      (lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)))
  have hsum : ∑ u ∈ A, PowerSeries.coeff d
      ((u.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * (u * (u + 1) / 2).toNat)) = 0 := by
    have hneg : ∑ u ∈ A, PowerSeries.coeff d
        ((u.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * (u * (u + 1) / 2).toNat)) =
        - ∑ u ∈ A, PowerSeries.coeff d
          ((u.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ (m * (u * (u + 1) / 2).toNat)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun u ↦ -1 - u) (fun u ↦ -1 - u) ?_ ?_
        (fun u _ ↦ by omega) (fun u _ ↦ by omega) fun u _ ↦ ?_
      · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
      · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
      · rw [← map_neg]
        congr 1
        have h1 : ((-1 - u).negOnePow : ℤ) = -(u.negOnePow : ℤ) := by
          rw [show -1 - u = -(u + 1) by ring, Int.negOnePow_neg, Int.negOnePow_add,
            Int.negOnePow_one, mul_neg_one, Units.val_neg]
        have h2 : (-1 - u) * (-1 - u + 1) = u * (u + 1) := by ring
        rw [h1, h2, neg_smul, neg_neg]
    omega
  rw [map_zero, ← hsum]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- Combining two `HasSum` pieces along an equivalence `α ⊕ β ≃ γ`. -/
theorem hasSum_equiv_sum {α β γ : Type*} (e : α ⊕ β ≃ γ) {F : γ → ℤ⟦X⟧} {a b : ℤ⟦X⟧}
    (ha : HasSum (fun x ↦ F (e (Sum.inl x))) a)
    (hb : HasSum (fun y ↦ F (e (Sum.inr y))) b) :
    HasSum F (a + b) :=
  (e.hasSum_iff).mp (HasSum.sum (f := F ∘ e) ha hb)

/-- Combining `HasSum` over a subset `s` and its complement via an equivalence `s ≃ ↑sᶜ`. -/
theorem hasSum_compl_equiv {ι : Type*} (s : Set ι) (e : s ≃ ↑sᶜ) {F : ι → ℤ⟦X⟧}
    {a b : ℤ⟦X⟧} (hs : HasSum (fun p : s ↦ F p.1) a)
    (hc : HasSum (fun p : s ↦ F (e p).1) b) :
    HasSum F (a + b) :=
  (hs.hasSum_compl_iff).mp ((e.hasSum_iff).mp hc)

end Helpers

/-! ### 2. Two-Dissection of $1 / f_1^2$ (`\eqref{t1}`) -/

section EqT1

/-- Cleared-denominator $2$-dissection identity for $1 / f_1^2$:
`f_2^5 * f_8 * f_{16}^2 = f_1^2 * (f_8^6 + 2 * X * f_4^2 * f_{16}^4)`. -/
theorem two_dissection_inv_eulerProd_one_sq_mul (R : Type*) [CommRing R] :
    eulerProd R 2 ^ 5 * eulerProd R 8 * eulerProd R 16 ^ 2 =
      eulerProd R 1 ^ 2 *
        (eulerProd R 8 ^ 6 + 2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 4)) := by
  have hphi1 := ramanujanPhi_mul_eulerProd R
  have hphi4 := expand_ramanujanPhi_mul_eulerProd R (NeZero.ne 4)
  have hpsi8 := expand_ramanujanPsi_mul_eulerProd R (NeZero.ne 8)
  have hdis := PowerSeries.ramanujanPhi_eq_expand_four_add (R := R)
  calc
    eulerProd R 2 ^ 5 * eulerProd R 8 * eulerProd R 16 ^ 2
      = (PowerSeries.ramanujanPhi R * eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2) *
          eulerProd R 8 * eulerProd R 16 ^ 2 := by rw [hphi1]
    _ = ((PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi R) +
            (2 : ℕ) • (PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8)
              (PowerSeries.ramanujanPsi R))) *
          eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2) *
          eulerProd R 8 * eulerProd R 16 ^ 2 := by rw [← hdis]
    _ = eulerProd R 1 ^ 2 *
          ((PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi R) *
              eulerProd R 4 ^ 2 * eulerProd R 16 ^ 2) * eulerProd R 8 +
            2 * PowerSeries.X *
              ((PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
                  eulerProd R 8) *
                eulerProd R 4 ^ 2 * eulerProd R 16 ^ 2)) := by
          rw [nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ = eulerProd R 1 ^ 2 *
          (eulerProd R 8 ^ 6 +
            2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 4)) := by
          rw [hphi4, hpsi8]; ring

/-- Two-dissection identity for $1 / f_1^2$:
`f_1⁻² = f_8^5 / (f_2^5 f_{16}^2) + 2 X f_4^2 f_{16}^2 / (f_2^5 f_8)`. -/
theorem two_dissection_inv_eulerProd_one_sq (R : Type*) [CommRing R] :
    Ring.inverse (eulerProd R 1 ^ 2) =
      eulerProd R 8 ^ 5 * Ring.inverse (eulerProd R 2 ^ 5 * eulerProd R 16 ^ 2) +
        2 * PowerSeries.X *
          (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 2 *
            Ring.inverse (eulerProd R 2 ^ 5 * eulerProd R 8)) := by
  have hmul := two_dissection_inv_eulerProd_one_sq_mul R
  have u1 : IsUnit (eulerProd R 1 ^ 2) := (isUnit_eulerProd R one_ne_zero).pow 2
  have u2 : IsUnit (eulerProd R 2 ^ 5) := (isUnit_eulerProd R (NeZero.ne 2)).pow 5
  have u8 : IsUnit (eulerProd R 8) := isUnit_eulerProd R (NeZero.ne 8)
  have u16 : IsUnit (eulerProd R 16 ^ 2) := (isUnit_eulerProd R (NeZero.ne 16)).pow 2
  have u2_16 : IsUnit (eulerProd R 2 ^ 5 * eulerProd R 16 ^ 2) := u2.mul u16
  have u2_8 : IsUnit (eulerProd R 2 ^ 5 * eulerProd R 8) := u2.mul u8
  have u_all : IsUnit (eulerProd R 2 ^ 5 * eulerProd R 8 * eulerProd R 16 ^ 2) :=
    (u2.mul u8).mul u16
  symm
  refine eq_ringInverse_of_mul_eq_one u1 ?_
  have h1 : eulerProd R 1 ^ 2 *
      (eulerProd R 8 ^ 5 * Ring.inverse (eulerProd R 2 ^ 5 * eulerProd R 16 ^ 2) +
        2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 2 *
          Ring.inverse (eulerProd R 2 ^ 5 * eulerProd R 8))) =
      eulerProd R 1 ^ 2 *
        (eulerProd R 8 ^ 6 + 2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 4)) *
        Ring.inverse (eulerProd R 2 ^ 5 * eulerProd R 8 * eulerProd R 16 ^ 2) := by
    rw [ringInverse_mul u2 u16, ringInverse_mul u2 u8,
      ringInverse_mul (u2.mul u8) u16, ringInverse_mul u2 u8]
    calc
      eulerProd R 1 ^ 2 *
          (eulerProd R 8 ^ 5 *
              (Ring.inverse (eulerProd R 2 ^ 5) * Ring.inverse (eulerProd R 16 ^ 2)) +
            2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 2 *
              (Ring.inverse (eulerProd R 2 ^ 5) * Ring.inverse (eulerProd R 8))))
        = eulerProd R 1 ^ 2 *
            (eulerProd R 8 ^ 5 * (eulerProd R 8 * Ring.inverse (eulerProd R 8)) *
                Ring.inverse (eulerProd R 2 ^ 5) * Ring.inverse (eulerProd R 16 ^ 2) +
              2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 2 *
                (eulerProd R 16 ^ 2 * Ring.inverse (eulerProd R 16 ^ 2)) *
                Ring.inverse (eulerProd R 2 ^ 5) * Ring.inverse (eulerProd R 8))) := by
            rw [Ring.mul_inverse_cancel _ u8, Ring.mul_inverse_cancel _ u16]; ring_nf
      _ = eulerProd R 1 ^ 2 *
            (eulerProd R 8 ^ 6 + 2 * PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 16 ^ 4)) *
            (Ring.inverse (eulerProd R 2 ^ 5) * Ring.inverse (eulerProd R 8) *
              Ring.inverse (eulerProd R 16 ^ 2)) := by ring
  rw [h1, ← hmul, Ring.mul_inverse_cancel _ u_all]

/-- Even $2$-dissection of $1 / f_1^2$:
`dissect 2 0 (f_1⁻²) = f_4^5 / (f_1^5 f_8^2)`. -/
theorem dissect_two_zero_inv_eulerProd_one_sq (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (Ring.inverse (eulerProd R 1 ^ 2)) =
      eulerProd R 4 ^ 5 * Ring.inverse (eulerProd R 1 ^ 5 * eulerProd R 8 ^ 2) := by
  refine PowerSeries.dissect_two_zero_of_eq
    (h := 2 * (eulerProd R 2 ^ 2 * eulerProd R 8 ^ 2 *
      Ring.inverse (eulerProd R 1 ^ 5 * eulerProd R 4))) ?_
  rw [two_dissection_inv_eulerProd_one_sq]
  have u1 : IsUnit (eulerProd R 1 ^ 5 * eulerProd R 8 ^ 2) :=
    ((isUnit_eulerProd R one_ne_zero).pow 5).mul ((isUnit_eulerProd R (NeZero.ne 8)).pow 2)
  have u2 : IsUnit (eulerProd R 1 ^ 5 * eulerProd R 4) :=
    ((isUnit_eulerProd R one_ne_zero).pow 5).mul (isUnit_eulerProd R (NeZero.ne 4))
  simp only [map_mul, map_pow, map_ofNat, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]
  norm_num only
  ring

/-- Odd $2$-dissection of $1 / f_1^2$:
`dissect 2 1 (f_1⁻²) = 2 f_2^2 f_8^2 / (f_1^5 f_4)`. -/
theorem dissect_two_one_inv_eulerProd_one_sq (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (Ring.inverse (eulerProd R 1 ^ 2)) =
      2 * (eulerProd R 2 ^ 2 * eulerProd R 8 ^ 2 *
        Ring.inverse (eulerProd R 1 ^ 5 * eulerProd R 4)) := by
  refine PowerSeries.dissect_two_one_of_eq
    (g := eulerProd R 4 ^ 5 * Ring.inverse (eulerProd R 1 ^ 5 * eulerProd R 8 ^ 2)) ?_
  rw [two_dissection_inv_eulerProd_one_sq]
  have u1 : IsUnit (eulerProd R 1 ^ 5 * eulerProd R 8 ^ 2) :=
    ((isUnit_eulerProd R one_ne_zero).pow 5).mul ((isUnit_eulerProd R (NeZero.ne 8)).pow 2)
  have u2 : IsUnit (eulerProd R 1 ^ 5 * eulerProd R 4) :=
    ((isUnit_eulerProd R one_ne_zero).pow 5).mul (isUnit_eulerProd R (NeZero.ne 4))
  simp only [map_mul, map_pow, map_ofNat, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]
  norm_num only
  ring

end EqT1

/-! ### 3. Two-Dissection of $f_3^3 / f_1$ (`\eqref{t5}`) -/

section EqT5

private theorem ramanujanPsi_mul_eulerProd_three_cube_int :
    PowerSeries.ramanujanPsi ℤ * eulerProd ℤ 3 ^ 3 =
      eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3 := by
  let ea : ℤ → ℕ := fun x ↦ (x * (x + 1) / 2).toNat
  let eb : ℤ → ℕ := fun y ↦ 3 * (y * (y + 1) / 2).toNat
  let F : ℤ × ℤ → ℤ⟦X⟧ := fun p ↦
    ((p.2.negOnePow : ℤ) * (2 * p.2 + 1)) • (PowerSeries.X : ℤ⟦X⟧) ^ (ea p.1 + eb p.2)
  have hLHS : HasSum F (4 * (PowerSeries.ramanujanPsi ℤ * eulerProd ℤ 3 ^ 3)) := by
    have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
      (d := fun y : ℤ ↦ (y.negOnePow : ℤ) * (2 * y + 1)) (ea := ea) (eb := eb)
      (by simpa using hasSum_two_mul_ramanujanPsi)
      (hasSum_two_mul_eulerProd_cube (NeZero.ne 3))
      (by simpa only [one_mul] using cutoff_tri_int one_ne_zero)
      (cutoff_tri_int (NeZero.ne 3))
    have hmul : 4 * (PowerSeries.ramanujanPsi ℤ * eulerProd ℤ 3 ^ 3) =
        (2 * PowerSeries.ramanujanPsi ℤ) * (2 * eulerProd ℤ 3 ^ 3) := by ring
    rw [hmul]
    refine hs.congr_fun fun p ↦ ?_
    dsimp only [F]
    rw [one_mul]
  let s : Set (ℤ × ℤ) := {p : ℤ × ℤ | Even (p.1 - p.2)}
  let eSwap : s ≃ ↑sᶜ :=
    { toFun := fun p ↦ ⟨(-1 - p.1.1, p.1.2), by
        have hp : Even (p.1.1 - p.1.2) := p.2
        rcases hp with ⟨k, hk⟩
        intro h
        rcases h with ⟨m, hm⟩
        dsimp only at hm
        omega⟩
      invFun := fun p ↦ ⟨(-1 - p.1.1, p.1.2), by
        have hp : ¬ Even (p.1.1 - p.1.2) := p.2
        rcases Int.even_or_odd (p.1.1 - p.1.2) with h | ⟨k, hk⟩
        · exact absurd h hp
        · refine ⟨-k - p.1.2 - 1, ?_⟩
          dsimp only at hk ⊢
          omega⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
      right_inv := fun p ↦ Subtype.ext (Prod.ext (by dsimp only; omega) rfl) }
  let eEven : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ s :=
    { toFun := Sum.elim
        (fun p ↦ ⟨(p.1 + 3 * p.2, p.1 - p.2), ⟨2 * p.2, by ring⟩⟩)
        (fun p ↦ ⟨(p.1 + 3 * p.2 + 1, p.1 - p.2 - 1), ⟨2 * p.2 + 1, by ring⟩⟩)
      invFun := fun p ↦
        if (p.1.1 - p.1.2) % 4 = 0 then
          Sum.inl (p.1.2 + (p.1.1 - p.1.2) / 4, (p.1.1 - p.1.2) / 4)
        else
          Sum.inr (p.1.2 + (p.1.1 - p.1.2 - 2) / 4 + 1, (p.1.1 - p.1.2 - 2) / 4)
      left_inv := fun q ↦ by
        rcases q with ⟨u, v⟩ | ⟨u, v⟩
        · have hmod : ((u + 3 * v) - (u - v)) % 4 = 0 := by omega
          rw [Sum.elim_inl]
          dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
          congr 1; ext <;> dsimp only <;> omega
        · have hmod : ((u + 3 * v + 1) - (u - v - 1)) % 4 ≠ 0 := by omega
          rw [Sum.elim_inr]
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
          congr 1; ext <;> dsimp only <;> omega
      right_inv := fun p ↦ by
        rcases p with ⟨⟨x, y⟩, ⟨k, hk⟩⟩
        dsimp only
        by_cases h4 : (x - y) % 4 = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h4 h, Sum.elim_inl]
          ext <;> dsimp only <;> omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4, Sum.elim_inr]
          ext <;> dsimp only <;> omega }
  have hexpA : ∀ u v : ℤ,
      ea (u + 3 * v) + eb (u - v) = 4 * (u * (u + 1) / 2).toNat + 6 * v.natAbs ^ 2 := by
    intro u v
    have h1 := two_mul_tri_int (u + 3 * v)
    have h2 := two_mul_tri_int (u - v)
    have h3 := two_mul_tri_int u
    have hn1 := tri_int_nonneg (u + 3 * v)
    have hn2 := tri_int_nonneg (u - v)
    have hn3 := tri_int_nonneg u
    zify [ea, eb]
    rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2, Int.toNat_of_nonneg hn3, sq_abs]
    nlinarith
  have hexpB : ∀ u v : ℤ,
      ea (u + 3 * v + 1) + eb (u - v - 1) =
        1 + 2 * u.natAbs ^ 2 + 12 * (v * (v + 1) / 2).toNat := by
    intro u v
    have h1 := two_mul_tri_int (u + 3 * v + 1)
    have h2 := two_mul_tri_int (u - v - 1)
    have h3 := two_mul_tri_int v
    have hn1 := tri_int_nonneg (u + 3 * v + 1)
    have hn2 := tri_int_nonneg (u - v - 1)
    have hn3 := tri_int_nonneg v
    zify [ea, eb]
    rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2, Int.toNat_of_nonneg hn3, sq_abs]
    have hL : 2 * ((u + 3 * v + 1) * (u + 3 * v + 1 + 1) / 2 +
          3 * ((u - v - 1) * (u - v - 1 + 1) / 2)) =
        (u + 3 * v + 1) * (u + 3 * v + 1 + 1) + 3 * ((u - v - 1) * (u - v - 1 + 1)) := by
      linarith
    have hR : 2 * (1 + 2 * u ^ 2 + 12 * (v * (v + 1) / 2)) =
        2 + 4 * u ^ 2 + 12 * (v * (v + 1)) := by
      linarith
    have hEq : (u + 3 * v + 1) * (u + 3 * v + 1 + 1) + 3 * ((u - v - 1) * (u - v - 1 + 1)) =
        2 + 4 * u ^ 2 + 12 * (v * (v + 1)) := by ring
    omega
  have hnegSub : ∀ u v : ℤ, ((u - v).negOnePow : ℤ) = (u.negOnePow : ℤ) * (v.negOnePow : ℤ) :=
    fun u v ↦ by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul]
  have hA : HasSum (fun q : ℤ × ℤ ↦ F (eEven (Sum.inl q)).1)
      (2 * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)))) := by
    have hG := hasSum_mul_X_pow_of_cutoff
      (c := fun u : ℤ ↦ (u.negOnePow : ℤ) * (2 * u + 1))
      (d := fun v : ℤ ↦ (v.negOnePow : ℤ))
      (ea := fun u : ℤ ↦ 4 * (u * (u + 1) / 2).toNat)
      (eb := fun v : ℤ ↦ 6 * v.natAbs ^ 2)
      (hasSum_two_mul_eulerProd_cube (NeZero.ne 4))
      (hasSum_expand_rescale_neg_one_ramanujanPhi (NeZero.ne 6))
      (cutoff_tri_int (NeZero.ne 4)) (cutoff_natAbs_sq (NeZero.ne 6))
    have hH := hasSum_mul_X_pow_of_cutoff
      (c := fun u : ℤ ↦ (u.negOnePow : ℤ))
      (d := fun v : ℤ ↦ (v.negOnePow : ℤ) * (2 * v))
      (ea := fun u : ℤ ↦ 4 * (u * (u + 1) / 2).toNat)
      (eb := fun v : ℤ ↦ 6 * v.natAbs ^ 2)
      (hasSum_int_negOnePow_X_pow_tri (NeZero.ne 4))
      (hasSum_odd_int_negOnePow_mul_X_pow_sq (NeZero.ne 6))
      (cutoff_tri_int (NeZero.ne 4)) (cutoff_natAbs_sq (NeZero.ne 6))
    have hAeq :
        2 * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) =
        2 * eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) - 0 * 0 := by
      ring
    rw [hAeq]
    refine (hG.sub hH).congr_fun fun p ↦ ?_
    dsimp only [eEven, Equiv.coe_fn_mk, Sum.elim_inl, F]
    rw [hexpA p.1 p.2, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, ← sub_mul, ← Int.cast_sub,
      hnegSub]
    congr 2; ring
  have hB : HasSum (fun q : ℤ × ℤ ↦ F (eEven (Sum.inr q)).1)
      (2 * (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3)) := by
    have hG0 := hasSum_mul_X_pow_of_cutoff
      (c := fun u : ℤ ↦ (u.negOnePow : ℤ))
      (d := fun v : ℤ ↦ (v.negOnePow : ℤ) * (2 * v + 1))
      (ea := fun u : ℤ ↦ 2 * u.natAbs ^ 2)
      (eb := fun v : ℤ ↦ 12 * (v * (v + 1) / 2).toNat)
      (hasSum_expand_rescale_neg_one_ramanujanPhi (NeZero.ne 2))
      (hasSum_two_mul_eulerProd_cube (NeZero.ne 12))
      (cutoff_natAbs_sq (NeZero.ne 2)) (cutoff_tri_int (NeZero.ne 12))
    have hG := hG0.mul_left PowerSeries.X
    have hH0 := hasSum_mul_X_pow_of_cutoff
      (c := fun u : ℤ ↦ (u.negOnePow : ℤ) * (2 * u))
      (d := fun v : ℤ ↦ (v.negOnePow : ℤ))
      (ea := fun u : ℤ ↦ 2 * u.natAbs ^ 2)
      (eb := fun v : ℤ ↦ 12 * (v * (v + 1) / 2).toNat)
      (hasSum_odd_int_negOnePow_mul_X_pow_sq (NeZero.ne 2))
      (hasSum_int_negOnePow_X_pow_tri (NeZero.ne 12))
      (cutoff_natAbs_sq (NeZero.ne 2)) (cutoff_tri_int (NeZero.ne 12))
    have hH := hH0.mul_left PowerSeries.X
    have hBeq :
        2 * (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3) =
        PowerSeries.X * (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
          (2 * eulerProd ℤ 12 ^ 3)) - PowerSeries.X * (0 * 0) := by
      ring
    rw [hBeq]
    refine (hG.sub hH).congr_fun fun p ↦ ?_
    dsimp only [eEven, Equiv.coe_fn_mk, Sum.elim_inr, F]
    rw [hexpB p.1 p.2, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, pow_add, pow_add, pow_one]
    have hs1 : ((p.1 - p.2 - 1).negOnePow : ℤ) =
        -((p.1.negOnePow : ℤ) * (p.2.negOnePow : ℤ)) := by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul,
        Units.val_neg, Units.val_one, mul_neg_one, hnegSub]
    have hid : ((p.1 - p.2 - 1).negOnePow : ℤ) * (2 * (p.1 - p.2 - 1) + 1) =
        (p.1.negOnePow : ℤ) * ((p.2.negOnePow : ℤ) * (2 * p.2 + 1)) -
        (p.1.negOnePow : ℤ) * (2 * p.1) * (p.2.negOnePow : ℤ) := by
      rw [hs1]; ring
    rw [hid, Int.cast_sub]
    ring
  have hEven : HasSum (fun p : s ↦ F p.1)
      (2 * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3)) := by
    have hevEq :
        2 * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3) =
        2 * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) +
        2 * (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3) := by
      ring
    rw [hevEq]
    exact hasSum_equiv_sum eEven (F := fun p : s ↦ F p.1) hA hB
  have hOdd : HasSum (fun p : s ↦ F (eSwap p).1)
      (2 * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3)) := by
    refine hEven.congr_fun fun p ↦ ?_
    dsimp only [eSwap, Equiv.coe_fn_mk, F, ea]
    rw [show (-1 - p.1.1) * (-1 - p.1.1 + 1) = p.1.1 * (p.1.1 + 1) by ring]
  have hRHS := hasSum_compl_equiv s eSwap hEven hOdd
  have heq : (4 : ℤ⟦X⟧) * (PowerSeries.ramanujanPsi ℤ * eulerProd ℤ 3 ^ 3) =
      (4 : ℤ⟦X⟧) * (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12 ^ 3) := by
    rw [hLHS.unique hRHS]
    ring
  exact mul_left_cancel₀ (int_cast_powerSeries_ne_zero (by decide : (4 : ℤ) ≠ 0)) heq

/-- Cleared-denominator $2$-dissection identity for $f_3^3 / f_1$:
`f_3^3 * (f_2^2 * f_4 * f_{12}) = f_1 * (f_4^4 * f_6^2 + X * f_2^2 * f_{12}^4)`. -/
theorem two_dissection_eulerProd_three_cube_div_one_mul (R : Type*) [CommRing R] :
    eulerProd R 3 ^ 3 * (eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 12) =
      eulerProd R 1 *
        (eulerProd R 4 ^ 4 * eulerProd R 6 ^ 2 +
          PowerSeries.X * (eulerProd R 2 ^ 2 * eulerProd R 12 ^ 4)) := by
  have hint : eulerProd ℤ 3 ^ 3 * (eulerProd ℤ 2 ^ 2 * eulerProd ℤ 4 * eulerProd ℤ 12) =
      eulerProd ℤ 1 *
        (eulerProd ℤ 4 ^ 4 * eulerProd ℤ 6 ^ 2 +
          PowerSeries.X * (eulerProd ℤ 2 ^ 2 * eulerProd ℤ 12 ^ 4)) := by
    have h := congrArg (· * (eulerProd ℤ 1 * eulerProd ℤ 4 * eulerProd ℤ 12))
      ramanujanPsi_mul_eulerProd_three_cube_int
    have hpsi := ramanujanPsi_mul_eulerProd ℤ
    have hphi2 := expand_rescale_neg_one_ramanujanPhi_mul_eulerProd ℤ (NeZero.ne 2)
    have hphi6 := expand_rescale_neg_one_ramanujanPhi_mul_eulerProd ℤ (NeZero.ne 6)
    norm_num only at hphi2 hphi6
    calc
      eulerProd ℤ 3 ^ 3 * (eulerProd ℤ 2 ^ 2 * eulerProd ℤ 4 * eulerProd ℤ 12)
        = eulerProd ℤ 3 ^ 3 * ((PowerSeries.ramanujanPsi ℤ * eulerProd ℤ 1) *
            eulerProd ℤ 4 * eulerProd ℤ 12) := by rw [hpsi]
      _ = PowerSeries.ramanujanPsi ℤ * eulerProd ℤ 3 ^ 3 *
            (eulerProd ℤ 1 * eulerProd ℤ 4 * eulerProd ℤ 12) := by ring
      _ = (eulerProd ℤ 4 ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
          PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
            eulerProd ℤ 12 ^ 3) * (eulerProd ℤ 1 * eulerProd ℤ 4 * eulerProd ℤ 12) := h
      _ = eulerProd ℤ 1 *
          (eulerProd ℤ 4 ^ 4 * (PowerSeries.expand 6 (NeZero.ne 6)
              (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 12) +
            PowerSeries.X * ((PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * eulerProd ℤ 4) *
              eulerProd ℤ 12 ^ 4)) := by ring
      _ = eulerProd ℤ 1 *
          (eulerProd ℤ 4 ^ 4 * eulerProd ℤ 6 ^ 2 +
            PowerSeries.X * (eulerProd ℤ 2 ^ 2 * eulerProd ℤ 12 ^ 4)) := by
          rw [hphi6, hphi2]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  simpa only [map_mul, map_add, map_pow, map_eulerProd, PowerSeries.map_X] using hmap

/-- Two-dissection identity for $f_3^3 / f_1$:
`f_3^3 / f_1 = f_4^3 f_6^2 / (f_2^2 f_{12}) + X f_{12}^3 / f_4`. -/
theorem two_dissection_eulerProd_three_cube_div_one (R : Type*) [CommRing R] :
    eulerProd R 3 ^ 3 * Ring.inverse (eulerProd R 1) =
      eulerProd R 4 ^ 3 * eulerProd R 6 ^ 2 *
        Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 12) +
      PowerSeries.X * (eulerProd R 12 ^ 3 * Ring.inverse (eulerProd R 4)) := by
  have hmul := two_dissection_eulerProd_three_cube_div_one_mul R
  have u1 : IsUnit (eulerProd R 1) := isUnit_eulerProd R one_ne_zero
  have u2 : IsUnit (eulerProd R 2 ^ 2) := (isUnit_eulerProd R (NeZero.ne 2)).pow 2
  have u4 : IsUnit (eulerProd R 4) := isUnit_eulerProd R (NeZero.ne 4)
  have u12 : IsUnit (eulerProd R 12) := isUnit_eulerProd R (NeZero.ne 12)
  have u_all : IsUnit (eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 12) := (u2.mul u4).mul u12
  symm
  refine eq_mul_ringInverse_of_mul_eq u1 ?_
  calc
    (eulerProd R 4 ^ 3 * eulerProd R 6 ^ 2 * Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 12) +
        PowerSeries.X * (eulerProd R 12 ^ 3 * Ring.inverse (eulerProd R 4))) * eulerProd R 1
      = eulerProd R 1 * (eulerProd R 4 ^ 4 * eulerProd R 6 ^ 2 +
          PowerSeries.X * (eulerProd R 2 ^ 2 * eulerProd R 12 ^ 4)) *
        Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 12) := by
          rw [ringInverse_mul u2 u12, ringInverse_mul (u2.mul u4) u12, ringInverse_mul u2 u4]
          calc
            (eulerProd R 4 ^ 3 * eulerProd R 6 ^ 2 *
                (Ring.inverse (eulerProd R 2 ^ 2) * Ring.inverse (eulerProd R 12)) +
              PowerSeries.X * (eulerProd R 12 ^ 3 * Ring.inverse (eulerProd R 4))) * eulerProd R 1
              = eulerProd R 1 *
                  (eulerProd R 4 ^ 3 * (eulerProd R 4 * Ring.inverse (eulerProd R 4)) *
                      eulerProd R 6 ^ 2 *
                      (Ring.inverse (eulerProd R 2 ^ 2) * Ring.inverse (eulerProd R 12)) +
                    PowerSeries.X *
                      ((eulerProd R 2 ^ 2 * Ring.inverse (eulerProd R 2 ^ 2)) *
                        (eulerProd R 12 * Ring.inverse (eulerProd R 12)) * eulerProd R 12 ^ 3 *
                        Ring.inverse (eulerProd R 4))) := by
                  rw [Ring.mul_inverse_cancel _ u4, Ring.mul_inverse_cancel _ u2,
                    Ring.mul_inverse_cancel _ u12]
                  ring
            _ = eulerProd R 1 * (eulerProd R 4 ^ 4 * eulerProd R 6 ^ 2 +
                  PowerSeries.X * (eulerProd R 2 ^ 2 * eulerProd R 12 ^ 4)) *
                (Ring.inverse (eulerProd R 2 ^ 2) * Ring.inverse (eulerProd R 4) *
                  Ring.inverse (eulerProd R 12)) := by ring
    _ = eulerProd R 3 ^ 3 * (eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 12) *
        Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 4 * eulerProd R 12) := by rw [← hmul]
    _ = eulerProd R 3 ^ 3 := by
        rw [mul_assoc, Ring.mul_inverse_cancel _ u_all, mul_one]

/-- Even $2$-dissection of $f_3^3 / f_1$:
`dissect 2 0 (f_3^3 / f_1) = f_2^3 f_3^2 / (f_1^2 f_6)`. -/
theorem dissect_two_zero_eulerProd_three_cube_div_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (eulerProd R 3 ^ 3 * Ring.inverse (eulerProd R 1)) =
      eulerProd R 2 ^ 3 * eulerProd R 3 ^ 2 *
        Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 6) := by
  refine PowerSeries.dissect_two_zero_of_eq
    (h := eulerProd R 6 ^ 3 * Ring.inverse (eulerProd R 2)) ?_
  rw [two_dissection_eulerProd_three_cube_div_one]
  have u1 : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 6) :=
    ((isUnit_eulerProd R one_ne_zero).pow 2).mul (isUnit_eulerProd R (NeZero.ne 6))
  have u2 : IsUnit (eulerProd R 2) := isUnit_eulerProd R (NeZero.ne 2)
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

/-- Odd $2$-dissection of $f_3^3 / f_1$:
`dissect 2 1 (f_3^3 / f_1) = f_6^3 / f_2`. -/
theorem dissect_two_one_eulerProd_three_cube_div_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (eulerProd R 3 ^ 3 * Ring.inverse (eulerProd R 1)) =
      eulerProd R 6 ^ 3 * Ring.inverse (eulerProd R 2) := by
  refine PowerSeries.dissect_two_one_of_eq
    (g := eulerProd R 2 ^ 3 * eulerProd R 3 ^ 2 *
      Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 6)) ?_
  rw [two_dissection_eulerProd_three_cube_div_one]
  have u1 : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 6) :=
    ((isUnit_eulerProd R one_ne_zero).pow 2).mul (isUnit_eulerProd R (NeZero.ne 6))
  have u2 : IsUnit (eulerProd R 2) := isUnit_eulerProd R (NeZero.ne 2)
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

end EqT5

/-! ### 4. Three-Dissection of $\psi(X)$ and Two-Dissection of $f_9 / f_1$ (`\eqref{t2}`) -/

section EqT2

/-- Three-dissection of Ramanujan's theta series `ψ(X) = f(X^3, X^6) + X * ψ(X^9)`. -/
theorem ramanujanPsi_eq_theta_three_six_add (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPsi R =
      ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 6) +
        PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi R) := by
  have hint : PowerSeries.ramanujanPsi ℤ =
      ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 6) +
        PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi ℤ) := by
    let eMod3 : ℤ ⊕ (ℤ ⊕ ℤ) ≃ ℤ :=
      { toFun := Sum.elim (fun k ↦ -3 * k) (Sum.elim (fun k ↦ 3 * k - 1) (fun k ↦ 3 * k + 1))
        invFun := fun x ↦
          if x % 3 = 0 then Sum.inl (-x / 3)
          else if x % 3 = 2 then Sum.inr (Sum.inl ((x + 1) / 3))
          else Sum.inr (Sum.inr ((x - 1) / 3))
        left_inv := fun q ↦ by
          rcases q with k | k | k
          · have h0 : (-3 * k) % 3 = 0 := by omega
            dsimp only
            rw [Sum.elim_inl, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; congr 1; omega
          · have h0 : (3 * k - 1) % 3 ≠ 0 := by omega
            have h2 : (3 * k - 1) % 3 = 2 := by omega
            dsimp only
            rw [Sum.elim_inr, Sum.elim_inl, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
            congr 2; omega
          · have h0 : (3 * k + 1) % 3 ≠ 0 := by omega
            have h2 : (3 * k + 1) % 3 ≠ 2 := by omega
            dsimp only
            rw [Sum.elim_inr, Sum.elim_inr, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2]
            congr 2; omega
        right_inv := fun x ↦ by
          dsimp only
          by_cases h0 : x % 3 = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Sum.elim_inl]; omega
          · by_cases h2 : x % 3 = 2
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                ite_eq_left_iff.mpr fun h ↦ absurd h2 h, Sum.elim_inr, Sum.elim_inl]
              omega
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                ite_eq_right_iff.mpr fun h ↦ absurd h h2, Sum.elim_inr, Sum.elim_inr]
              omega }
    have hθ := hasSum_ramanujanTheta_X_pow ℤ (NeZero.ne 3) (NeZero.ne 6)
    have h0 : HasSum (fun k : ℤ ↦
        (PowerSeries.X : ℤ⟦X⟧) ^ ((-3 * k) * (-3 * k + 1) / 2).toNat)
        (ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 6)) := by
      refine hθ.congr_fun fun k ↦ ?_
      rw [show ((3 : ℕ) : ℤ) * (k * (k + 1)) + ((6 : ℕ) : ℤ) * (k * (k - 1)) =
        (-3 * k) * (-3 * k + 1) by norm_num; ring]
    have h2 : HasSum (fun k : ℤ ↦
        (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k - 1) * ((3 * k - 1) + 1) / 2).toNat)
        (ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 6)) := by
      refine hθ.congr_fun fun k ↦ ?_
      rw [show ((3 : ℕ) : ℤ) * (k * (k + 1)) + ((6 : ℕ) : ℤ) * (k * (k - 1)) =
        (3 * k - 1) * ((3 * k - 1) + 1) by norm_num; ring]
    have h1 : HasSum (fun k : ℤ ↦
        (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * k + 1) * ((3 * k + 1) + 1) / 2).toNat)
        (2 * (PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9)
          (PowerSeries.ramanujanPsi ℤ))) := by
      have hs := (hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 9)).mul_left PowerSeries.X
      have h1eq :
          2 * (PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi ℤ)) =
          PowerSeries.X * (2 * PowerSeries.expand 9 (NeZero.ne 9)
            (PowerSeries.ramanujanPsi ℤ)) := by
        ring
      rw [h1eq]
      refine hs.congr_fun fun k ↦ ?_
      rw [← pow_succ']
      congr 1
      have ha := two_mul_tri_int (3 * k + 1)
      have hb := two_mul_tri_int k
      have hn1 := tri_int_nonneg (3 * k + 1)
      have hn2 := tri_int_nonneg k
      zify
      rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2]
      have hL : 2 * ((3 * k + 1) * (3 * k + 1 + 1) / 2) = (3 * k + 1) * (3 * k + 1 + 1) := ha
      have hR : 2 * (1 + 9 * (k * (k + 1) / 2)) = 2 + 9 * (k * (k + 1)) := by linarith
      have hEq : (3 * k + 1) * (3 * k + 1 + 1) = 2 + 9 * (k * (k + 1)) := by ring
      omega
    have h21 : HasSum (fun y : ℤ ⊕ ℤ ↦
        (PowerSeries.X : ℤ⟦X⟧) ^
          (eMod3 (Sum.inr y) * (eMod3 (Sum.inr y) + 1) / 2).toNat)
        (ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 6) +
          2 * (PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi ℤ))) :=
      HasSum.sum h2 h1
    have htot := hasSum_equiv_sum eMod3 (F := fun x : ℤ ↦
      (PowerSeries.X : ℤ⟦X⟧) ^ (x * (x + 1) / 2).toNat) h0 h21
    have heq := hasSum_two_mul_ramanujanPsi.unique htot
    have h2eq : (2 : ℤ⟦X⟧) * PowerSeries.ramanujanPsi ℤ =
        (2 : ℤ⟦X⟧) * (ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 6) +
          PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi ℤ)) := by
      rw [heq]; ring
    exact mul_left_cancel₀ (int_cast_powerSeries_ne_zero (by decide : (2 : ℤ) ≠ 0)) h2eq
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  simpa only [map_add, map_mul, map_pow, map_ramanujanPsi, map_ramanujanTheta,
    PowerSeries.map_X, PowerSeries.map_expand] using hmap

/-- Infinite-product evaluation `f(X^3, X^6) * (f_3 * f_{18}) = f_6 * f_9^2`. -/
theorem ramanujanTheta_three_six_mul_eulerProd (R : Type*) [CommRing R] :
    ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 6) *
        (eulerProd R 3 * eulerProd R 18) =
      eulerProd R 6 * eulerProd R 9 ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hθ := ramanujanTheta_eq_tprod
    (by simp : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ 3) = 0)
    (by simp : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ 6) = 0)
  have hsplit : (∏' i : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (i + 1)))) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 0 + 1)))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 1 + 1)))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 2 + 1)))) := by
    have hp := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (i + 1))) fun d ↦
        ⟨d, fun i hi ↦ by
          rw [add_sub_cancel_left]
          exact pow_dvd_pow _ (by omega)⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hp
    simpa only [add_assoc] using hp
  have hp3 := tprod_one_add_X_pow_mul_eulerProd R (NeZero.ne 3)
  have hp9 := tprod_one_add_X_pow_mul_eulerProd R (NeZero.ne 9)
  norm_num only at hp3 hp9
  have he9 := eulerProd_eq_tprod R (NeZero.ne 9)
  have h1 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ 3 *
        ((PowerSeries.X : R⟦X⟧) ^ 3 * PowerSeries.X ^ 6) ^ n)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 0 + 1))) := by
    refine tprod_congr fun n ↦ ?_
    rw [← pow_add, ← pow_mul, ← pow_add, show 3 + (3 + 6) * n = 3 * (3 * n + 0 + 1) by ring]
  have h2 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ 6 *
        ((PowerSeries.X : R⟦X⟧) ^ 3 * PowerSeries.X ^ 6) ^ n)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 1 + 1))) := by
    refine tprod_congr fun n ↦ ?_
    rw [← pow_add, ← pow_mul, ← pow_add, show 6 + (3 + 6) * n = 3 * (3 * n + 1 + 1) by ring]
  have h3 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (9 * (n + 1)))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 2 + 1))) := by
    refine tprod_congr fun n ↦ ?_
    rw [show 9 * (n + 1) = 3 * (3 * n + 2 + 1) by ring]
  have h4 : (∏' n : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ 3 * PowerSeries.X ^ 6) ^ (n + 1))) =
      eulerProd R 9 := by
    rw [he9]
    refine tprod_congr fun n ↦ ?_
    rw [← pow_add, ← pow_mul, show (3 + 6) * (n + 1) = 9 * (n + 1) by ring]
  rw [hθ, h1, h2, h4, ← hp9, h3, ← hp3, hsplit]
  ring

/-- Cleared-denominator $2$-dissection identity for $f_9 / f_1$:
`f_9 * (f_2^3 * f_6 * f_{12} * f_{36}) =
  f_1 * (f_2 * f_{12}^4 * f_{18} + X * f_4^2 * f_6^2 * f_{36}^2)`. -/
theorem two_dissection_eulerProd_nine_div_one_mul (R : Type*) [CommRing R] :
    eulerProd R 9 * (eulerProd R 2 ^ 3 * eulerProd R 6 * eulerProd R 12 * eulerProd R 36) =
      eulerProd R 1 *
        (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18 +
          PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 6 ^ 2 * eulerProd R 36 ^ 2)) := by
  have hpsi1 := ramanujanPsi_eq_theta_three_six_add R
  have hmul1 : eulerProd R 2 ^ 2 * eulerProd R 3 * eulerProd R 9 * eulerProd R 18 =
      eulerProd R 1 * eulerProd R 6 * eulerProd R 9 ^ 3 +
        PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 18 ^ 3 := by
    have h := congrArg (· * (eulerProd R 1 * eulerProd R 3 * eulerProd R 9 * eulerProd R 18)) hpsi1
    have hp1 := ramanujanPsi_mul_eulerProd R
    have hθ := ramanujanTheta_three_six_mul_eulerProd R
    have hp9 := expand_ramanujanPsi_mul_eulerProd R (NeZero.ne 9)
    norm_num only at hp9
    calc
      eulerProd R 2 ^ 2 * eulerProd R 3 * eulerProd R 9 * eulerProd R 18
        = (PowerSeries.ramanujanPsi R * eulerProd R 1) *
            eulerProd R 3 * eulerProd R 9 * eulerProd R 18 := by rw [hp1]
      _ = PowerSeries.ramanujanPsi R *
            (eulerProd R 1 * eulerProd R 3 * eulerProd R 9 * eulerProd R 18) := by ring
      _ = (ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 6) +
            PowerSeries.X * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi R)) *
            (eulerProd R 1 * eulerProd R 3 * eulerProd R 9 * eulerProd R 18) := h
      _ = eulerProd R 1 * (ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 6) *
              (eulerProd R 3 * eulerProd R 18)) * eulerProd R 9 +
            PowerSeries.X * eulerProd R 1 * eulerProd R 3 *
              (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi R) *
                eulerProd R 9) * eulerProd R 18 := by ring
      _ = eulerProd R 1 * eulerProd R 6 * eulerProd R 9 ^ 3 +
            PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 18 ^ 3 := by
          rw [hθ, hp9]; ring
  have hmul2 : eulerProd R 4 ^ 2 * eulerProd R 6 * eulerProd R 18 * eulerProd R 36 =
      eulerProd R 2 * eulerProd R 12 * eulerProd R 18 ^ 3 +
        PowerSeries.X ^ 2 * eulerProd R 2 * eulerProd R 6 * eulerProd R 36 ^ 3 := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hmul1
    simp only [map_mul, map_add, map_pow, expand_eulerProd, PowerSeries.expand_X] at h
    norm_num only at h
    exact h
  have ht5 := congrArg (PowerSeries.expand 3 (NeZero.ne 3))
    (two_dissection_eulerProd_three_cube_div_one_mul R)
  simp only [map_mul, map_add, map_pow, expand_eulerProd, PowerSeries.expand_X] at ht5
  norm_num only at ht5
  have hunit : IsUnit (eulerProd R 3 * eulerProd R 6 * eulerProd R 18) :=
    ((isUnit_eulerProd R (NeZero.ne 3)).mul (isUnit_eulerProd R (NeZero.ne 6))).mul
      (isUnit_eulerProd R (NeZero.ne 18))
  refine hunit.mul_left_cancel ?_
  calc
    (eulerProd R 3 * eulerProd R 6 * eulerProd R 18) *
        (eulerProd R 9 * (eulerProd R 2 ^ 3 * eulerProd R 6 * eulerProd R 12 * eulerProd R 36))
      = (eulerProd R 2 ^ 2 * eulerProd R 3 * eulerProd R 9 * eulerProd R 18) *
          (eulerProd R 2 * eulerProd R 6 ^ 2 * eulerProd R 12 * eulerProd R 36) := by ring
    _ = (eulerProd R 1 * eulerProd R 6 * eulerProd R 9 ^ 3 +
            PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 18 ^ 3) *
          (eulerProd R 2 * eulerProd R 6 ^ 2 * eulerProd R 12 * eulerProd R 36) := by
        rw [hmul1]
    _ = eulerProd R 1 * eulerProd R 2 * eulerProd R 6 *
          (eulerProd R 9 ^ 3 * (eulerProd R 6 ^ 2 * eulerProd R 12 * eulerProd R 36)) +
        PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 6 ^ 2 *
          (eulerProd R 2 * eulerProd R 12 * eulerProd R 18 ^ 3 * eulerProd R 36) := by ring
    _ = eulerProd R 1 * eulerProd R 2 * eulerProd R 6 *
          (eulerProd R 3 * (eulerProd R 12 ^ 4 * eulerProd R 18 ^ 2 +
            PowerSeries.X ^ 3 * (eulerProd R 6 ^ 2 * eulerProd R 36 ^ 4))) +
        PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 6 ^ 2 *
          (eulerProd R 2 * eulerProd R 12 * eulerProd R 18 ^ 3 * eulerProd R 36) := by rw [ht5]
    _ = (eulerProd R 3 * eulerProd R 6 * eulerProd R 18) *
          (eulerProd R 1 * (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18)) +
        PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 6 ^ 2 * eulerProd R 36 *
          (eulerProd R 2 * eulerProd R 12 * eulerProd R 18 ^ 3 +
            PowerSeries.X ^ 2 * eulerProd R 2 * eulerProd R 6 * eulerProd R 36 ^ 3) := by ring
    _ = (eulerProd R 3 * eulerProd R 6 * eulerProd R 18) *
          (eulerProd R 1 * (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18)) +
        PowerSeries.X * eulerProd R 1 * eulerProd R 3 * eulerProd R 6 ^ 2 * eulerProd R 36 *
          (eulerProd R 4 ^ 2 * eulerProd R 6 * eulerProd R 18 * eulerProd R 36) := by
        rw [← hmul2]
    _ = (eulerProd R 3 * eulerProd R 6 * eulerProd R 18) *
          (eulerProd R 1 *
            (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18 +
              PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 6 ^ 2 * eulerProd R 36 ^ 2))) := by
        ring

/-- Two-dissection identity for $f_9 / f_1$:
`f_9 / f_1 = f_{12}^3 f_{18} / (f_2^2 f_6 f_{36}) + X f_4^2 f_6 f_{36} / (f_2^3 f_{12})`. -/
theorem two_dissection_eulerProd_nine_div_one (R : Type*) [CommRing R] :
    eulerProd R 9 * Ring.inverse (eulerProd R 1) =
      eulerProd R 12 ^ 3 * eulerProd R 18 *
        Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 6 * eulerProd R 36) +
      PowerSeries.X *
        (eulerProd R 4 ^ 2 * eulerProd R 6 * eulerProd R 36 *
          Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 12)) := by
  have hmul := two_dissection_eulerProd_nine_div_one_mul R
  have u1 : IsUnit (eulerProd R 1) := isUnit_eulerProd R one_ne_zero
  have u2 : IsUnit (eulerProd R 2) := isUnit_eulerProd R (NeZero.ne 2)
  have u6 : IsUnit (eulerProd R 6) := isUnit_eulerProd R (NeZero.ne 6)
  have u12 : IsUnit (eulerProd R 12) := isUnit_eulerProd R (NeZero.ne 12)
  have u36 : IsUnit (eulerProd R 36) := isUnit_eulerProd R (NeZero.ne 36)
  have u22 : IsUnit (eulerProd R 2 ^ 2) := u2.pow 2
  have u23 : IsUnit (eulerProd R 2 ^ 3) := u2.pow 3
  have u_all : IsUnit (eulerProd R 2 ^ 3 * eulerProd R 6 * eulerProd R 12 * eulerProd R 36) :=
    ((u23.mul u6).mul u12).mul u36
  symm
  refine eq_mul_ringInverse_of_mul_eq u1 ?_
  refine u_all.mul_right_cancel ?_
  calc
    (eulerProd R 12 ^ 3 * eulerProd R 18 *
          Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 6 * eulerProd R 36) +
        PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 6 * eulerProd R 36 *
          Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 12))) * eulerProd R 1 *
        (eulerProd R 2 ^ 3 * eulerProd R 6 * eulerProd R 12 * eulerProd R 36)
      = eulerProd R 1 *
          (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18 *
              ((eulerProd R 2 ^ 2 * eulerProd R 6 * eulerProd R 36) *
                Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 6 * eulerProd R 36)) +
            PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 6 ^ 2 * eulerProd R 36 ^ 2) *
              ((eulerProd R 2 ^ 3 * eulerProd R 12) *
                Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 12))) := by ring
    _ = eulerProd R 1 * (eulerProd R 2 * eulerProd R 12 ^ 4 * eulerProd R 18 +
          PowerSeries.X * (eulerProd R 4 ^ 2 * eulerProd R 6 ^ 2 * eulerProd R 36 ^ 2)) := by
        rw [Ring.mul_inverse_cancel _ ((u22.mul u6).mul u36),
          Ring.mul_inverse_cancel _ (u23.mul u12)]
        ring
    _ = eulerProd R 9 * (eulerProd R 2 ^ 3 * eulerProd R 6 * eulerProd R 12 * eulerProd R 36) :=
        hmul.symm

/-- Even $2$-dissection of $f_9 / f_1$:
`dissect 2 0 (f_9 / f_1) = f_6^3 f_9 / (f_1^2 f_3 f_{18})`. -/
theorem dissect_two_zero_eulerProd_nine_div_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (eulerProd R 9 * Ring.inverse (eulerProd R 1)) =
      eulerProd R 6 ^ 3 * eulerProd R 9 *
        Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 3 * eulerProd R 18) := by
  refine PowerSeries.dissect_two_zero_of_eq
    (h := eulerProd R 2 ^ 2 * eulerProd R 3 * eulerProd R 18 *
      Ring.inverse (eulerProd R 1 ^ 3 * eulerProd R 6)) ?_
  rw [two_dissection_eulerProd_nine_div_one]
  have u1 : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 3 * eulerProd R 18) :=
    (((isUnit_eulerProd R one_ne_zero).pow 2).mul (isUnit_eulerProd R (NeZero.ne 3))).mul
      (isUnit_eulerProd R (NeZero.ne 18))
  have u2 : IsUnit (eulerProd R 1 ^ 3 * eulerProd R 6) :=
    ((isUnit_eulerProd R one_ne_zero).pow 3).mul (isUnit_eulerProd R (NeZero.ne 6))
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

/-- Odd $2$-dissection of $f_9 / f_1$:
`dissect 2 1 (f_9 / f_1) = f_2^2 f_3 f_{18} / (f_1^3 f_6)`. -/
theorem dissect_two_one_eulerProd_nine_div_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (eulerProd R 9 * Ring.inverse (eulerProd R 1)) =
      eulerProd R 2 ^ 2 * eulerProd R 3 * eulerProd R 18 *
        Ring.inverse (eulerProd R 1 ^ 3 * eulerProd R 6) := by
  refine PowerSeries.dissect_two_one_of_eq
    (g := eulerProd R 6 ^ 3 * eulerProd R 9 *
      Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 3 * eulerProd R 18)) ?_
  rw [two_dissection_eulerProd_nine_div_one]
  have u1 : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 3 * eulerProd R 18) :=
    (((isUnit_eulerProd R one_ne_zero).pow 2).mul (isUnit_eulerProd R (NeZero.ne 3))).mul
      (isUnit_eulerProd R (NeZero.ne 18))
  have u2 : IsUnit (eulerProd R 1 ^ 3 * eulerProd R 6) :=
    ((isUnit_eulerProd R one_ne_zero).pow 3).mul (isUnit_eulerProd R (NeZero.ne 6))
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

end EqT2

end Papers.arxiv_2104_05303
