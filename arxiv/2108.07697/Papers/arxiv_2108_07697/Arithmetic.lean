module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Precillas Dagal, Jose Arnaldo
   Bebita Dris, "On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd perfect number --
   Part II", arXiv:2108.07697 (v2), https://arxiv.org/abs/2108.07697. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deficiency, Aliquot Sums, and Submultiplicativity Identities

Arithmetic functions $D(x) = 2x - \sigma_1(x)$ and $s(x) = \sigma_1(x) - x$, prime-power
evaluations, and multiplicativity/submultiplicativity identities for $\sigma_1$, $I$, and $D$
from Section 1 of Dagal and Dris (`arXiv:2108.07697v2`).

## Main declarations

- Arithmetic functions: `deficiency`, `aliquotSum`.
- Basic identities and prime-power formulas: `deficiency_eq_zero_iff_perfect`,
  `deficiency_eq_zero_of_perfect`, `self_le_sigma_one`, `cast_aliquotSum_int`,
  `cast_aliquotSum_real`, `aliquotSum_eq_sum_properDivisors`, `cast_deficiency_div_eq`,
  `cast_aliquotSum_div_eq`, `pred_mul_deficiency_prime_pow`, `cast_deficiency_prime_pow`,
  `pred_mul_aliquotSum_prime_pow`, `cast_aliquotSum_prime_pow`.
- Submultiplicativity and deficiency identities: `sigma_one_mul_le`, `sigma_one_mul_eq_iff`,
  `abundancyIndex_mul_le`, `abundancyIndex_mul_eq_iff`, `deficiency_mul_sub_eq`,
  `deficiency_mul_le`.

## Source correspondence

- `main.tex` (`arXiv:2108.07697v2`), Section 1 (Introduction,
  lines 41--58): definitions of $\sigma$, $D$, $s$, $I$, submultiplicativity of $\sigma$, $I$,
  and $D$, and the identity $D(u) D(v) - D(uv) = 2 s(u) s(v)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07697

open Finset Nat
open scoped ArithmeticFunction.sigma

section ArithmeticFunctions

/-- The deficiency $D(x) = 2x - \sigma_1(x)$ of a natural number $x$, valued in $\mathbb{Z}$ so
that negative values on abundant numbers are preserved without truncation. -/
def deficiency (x : ℕ) : ℤ :=
  2 * (x : ℤ) - (σ 1 x : ℤ)

/-- Definitional unfolding of `deficiency`. -/
theorem deficiency_def (x : ℕ) : deficiency x = 2 * (x : ℤ) - (σ 1 x : ℤ) := by
  rw [deficiency]

/-- `deficiency 0 = 0`. -/
@[simp] theorem deficiency_zero : deficiency 0 = 0 := by
  simp [deficiency]

/-- `deficiency 1 = 1`. -/
@[simp] theorem deficiency_one : deficiency 1 = 1 := by
  simp [deficiency]

/-- A positive natural number $x$ is perfect if and only if $D(x) = 0$. -/
theorem deficiency_eq_zero_iff_perfect {x : ℕ} (hx : 0 < x) :
    deficiency x = 0 ↔ x.Perfect := by
  rw [deficiency, sub_eq_zero, ← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_inj,
    ArithmeticFunction.sigma_one_apply, Nat.perfect_iff_sum_divisors_eq_two_mul hx]
  exact eq_comm

/-- For a perfect number $x$, $D(x) = 0$. -/
theorem deficiency_eq_zero_of_perfect {x : ℕ} (hp : x.Perfect) : deficiency x = 0 :=
  (deficiency_eq_zero_iff_perfect hp.2).mpr hp

/-- The sum of proper (aliquot) divisors $s(x) = \sigma_1(x) - x$ of a natural number $x$. -/
def aliquotSum (x : ℕ) : ℕ :=
  σ 1 x - x

/-- Definitional unfolding of `aliquotSum`. -/
theorem aliquotSum_def (x : ℕ) : aliquotSum x = σ 1 x - x := by
  rw [aliquotSum]

/-- `aliquotSum 0 = 0`. -/
@[simp] theorem aliquotSum_zero : aliquotSum 0 = 0 := by
  simp [aliquotSum]

/-- `aliquotSum 1 = 0`. -/
@[simp] theorem aliquotSum_one : aliquotSum 1 = 0 := by
  simp [aliquotSum]

/-- Every positive natural number $x$ satisfies $x \le \sigma_1(x)$. -/
theorem self_le_sigma_one {x : ℕ} (hx : 0 < x) : x ≤ σ 1 x := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hx.ne'⟩)

/-- For $0 < x$, `(aliquotSum x : ℤ) = (σ 1 x : ℤ) - (x : ℤ)`. -/
theorem cast_aliquotSum_int {x : ℕ} (hx : 0 < x) :
    (aliquotSum x : ℤ) = (σ 1 x : ℤ) - (x : ℤ) := by
  rw [aliquotSum, Nat.cast_sub (self_le_sigma_one hx)]

/-- For $0 < x$, `(aliquotSum x : ℝ) = (σ 1 x : ℝ) - (x : ℝ)`. -/
theorem cast_aliquotSum_real {x : ℕ} (hx : 0 < x) :
    (aliquotSum x : ℝ) = (σ 1 x : ℝ) - (x : ℝ) := by
  exact_mod_cast cast_aliquotSum_int hx

/-- For all $x \in \mathbb{N}$, `aliquotSum x = ∑ d ∈ x.properDivisors, d`. -/
theorem aliquotSum_eq_sum_properDivisors (x : ℕ) :
    aliquotSum x = ∑ d ∈ x.properDivisors, d := by
  rw [aliquotSum, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]

/-- For $0 < x$, `(deficiency x : ℝ) / (x : ℝ) = 2 - (x.abundancyIndex : ℝ)`. -/
theorem cast_deficiency_div_eq {x : ℕ} (hx : 0 < x) :
    (deficiency x : ℝ) / (x : ℝ) = 2 - (x.abundancyIndex : ℝ) := by
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [deficiency, Nat.abundancyIndex_eq_sigma_one_div]
  push_cast
  field_simp [hx0]

/-- For $0 < x$, `(aliquotSum x : ℝ) / (x : ℝ) = (x.abundancyIndex : ℝ) - 1`. -/
theorem cast_aliquotSum_div_eq {x : ℕ} (hx : 0 < x) :
    (aliquotSum x : ℝ) / (x : ℝ) = (x.abundancyIndex : ℝ) - 1 := by
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [cast_aliquotSum_real hx, Nat.abundancyIndex_eq_sigma_one_div]
  push_cast
  field_simp [hx0]

/-- For a prime $q$ and $k \in \mathbb{N}$,
$(q - 1) D(q^k) = q^{k+1} - 2 q^k + 1$ in $\mathbb{Z}$. -/
theorem pred_mul_deficiency_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ((q : ℤ) - 1) * deficiency (q ^ k) =
      (q : ℤ) ^ (k + 1) - 2 * (q : ℤ) ^ k + 1 := by
  have hsig : (((q - 1) * σ 1 (q ^ k) : ℕ) : ℤ) = ((q ^ (k + 1) - 1 : ℕ) : ℤ) :=
    congr_arg Nat.cast (Nat.mul_pred_sigma_one_prime_pow hq k)
  rw [Nat.cast_mul, Nat.cast_sub hq.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.one_le_pow (k + 1) q hq.pos), Nat.cast_pow, Nat.cast_one] at hsig
  rw [deficiency, Nat.cast_pow]
  linarith [show ((q : ℤ) - 1) * (2 * (q : ℤ) ^ k - (σ 1 (q ^ k) : ℤ)) =
      2 * (q : ℤ) ^ (k + 1) - 2 * (q : ℤ) ^ k - ((q : ℤ) - 1) * (σ 1 (q ^ k) : ℤ) by ring]

/-- For a prime $q$ and $k \in \mathbb{N}$,
$(D(q^k) : \mathbb{R}) = \frac{q^{k+1} - 2 q^k + 1}{q - 1}$. -/
theorem cast_deficiency_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (deficiency (q ^ k) : ℝ) =
      ((q : ℝ) ^ (k + 1) - 2 * (q : ℝ) ^ k + 1) / ((q : ℝ) - 1) := by
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq.two_le
    linarith
  have hcast : (((q : ℤ) - 1) * deficiency (q ^ k) : ℝ) =
      ((q : ℤ) ^ (k + 1) - 2 * (q : ℤ) ^ k + 1 : ℝ) := by
    exact_mod_cast pred_mul_deficiency_prime_pow hq k
  push_cast at hcast
  rw [eq_div_iff hq1]
  linarith

/-- For a prime $q$ and $k \in \mathbb{N}$, `aliquotSum (q ^ k) = σ 1 (q ^ k) - q ^ k` satisfies
$(q - 1) s(q^k) = q^k - 1$. -/
theorem pred_mul_aliquotSum_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (q - 1) * aliquotSum (q ^ k) = q ^ k - 1 := by
  have hsig : (((q - 1) * σ 1 (q ^ k) : ℕ) : ℤ) = ((q ^ (k + 1) - 1 : ℕ) : ℤ) :=
    congr_arg Nat.cast (Nat.mul_pred_sigma_one_prime_pow hq k)
  rw [Nat.cast_mul, Nat.cast_sub hq.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.one_le_pow (k + 1) q hq.pos), Nat.cast_pow, Nat.cast_one] at hsig
  have hpow : (q : ℤ) ^ (k + 1) = (q : ℤ) ^ k * (q : ℤ) := pow_succ (q : ℤ) k
  rw [hpow] at hsig
  have hle : q ^ k ≤ σ 1 (q ^ k) := self_le_sigma_one (pow_pos hq.pos k)
  zify [hle, hq.one_lt.le, Nat.one_le_pow k q hq.pos]
  rw [aliquotSum, Nat.cast_sub hle]
  push_cast
  linarith [show ((q : ℤ) - 1) * ((σ 1 (q ^ k) : ℤ) - (q : ℤ) ^ k) =
      ((q : ℤ) - 1) * (σ 1 (q ^ k) : ℤ) - (q : ℤ) ^ k * (q : ℤ) + (q : ℤ) ^ k by ring]

/-- For a prime $q$ and $k \in \mathbb{N}$,
$(s(q^k) : \mathbb{R}) = \frac{q^k - 1}{q - 1}$. -/
theorem cast_aliquotSum_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (aliquotSum (q ^ k) : ℝ) = ((q : ℝ) ^ k - 1) / ((q : ℝ) - 1) := by
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq.two_le
    linarith
  have hcast : (((q - 1) * aliquotSum (q ^ k) : ℕ) : ℝ) = ((q ^ k - 1 : ℕ) : ℝ) :=
    congr_arg Nat.cast (pred_mul_aliquotSum_prime_pow hq k)
  rw [Nat.cast_mul, Nat.cast_sub hq.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.one_le_pow k q hq.pos), Nat.cast_pow, Nat.cast_one] at hcast
  rw [eq_div_iff hq1]
  linarith

end ArithmeticFunctions

section SubmultiplicativityAndDeficiencyIdentities

/-- Submultiplicativity of $\sigma_1$: for all $y, z \in \mathbb{N}$,
$\sigma_1(yz) \le \sigma_1(y)\sigma_1(z)$. -/
theorem sigma_one_mul_le (y z : ℕ) : σ 1 (y * z) ≤ σ 1 y * σ 1 z := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  simp only [ArithmeticFunction.sigma_one_apply]
  have hsub : (y * z).divisors ⊆ (y.divisors ×ˢ z.divisors).image (fun p ↦ p.1 * p.2) := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    refine Finset.mem_image.mpr ⟨(Nat.gcd d y, d / Nat.gcd d y), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d y, hy⟩
      · refine Nat.mem_divisors.mpr ⟨?_, hz⟩
        have hg_pos : 0 < Nat.gcd d y := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hy)
        have hcop : (d / Nat.gcd d y).Coprime (y / Nat.gcd d y) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have hdvd2 : d / Nat.gcd d y ∣ (y / Nat.gcd d y) * z := by
          refine (Nat.mul_dvd_mul_iff_left hg_pos).mp ?_
          calc Nat.gcd d y * (d / Nat.gcd d y) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d y)
            _ ∣ y * z := hdvd
            _ = (Nat.gcd d y * (y / Nat.gcd d y)) * z := by
                rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d y)]
            _ = Nat.gcd d y * ((y / Nat.gcd d y) * z) := by ring
        exact hcop.dvd_of_dvd_mul_left hdvd2
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d y)
  calc ∑ d ∈ (y * z).divisors, d
      ≤ ∑ d ∈ (y.divisors ×ˢ z.divisors).image (fun p ↦ p.1 * p.2), d :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ p ∈ y.divisors ×ˢ z.divisors, p.1 * p.2 := Finset.sum_image_le_of_nonneg
        fun _ _ ↦ Nat.zero_le _
    _ = (∑ d₁ ∈ y.divisors, d₁) * (∑ d₂ ∈ z.divisors, d₂) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d₁ _ ↦ (Finset.mul_sum z.divisors _ d₁).symm

/-- For positive $y, z \in \mathbb{N}$, $\sigma_1(yz) = \sigma_1(y)\sigma_1(z)$ if and only if
$\gcd(y, z) = 1$. -/
theorem sigma_one_mul_eq_iff {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    σ 1 (y * z) = σ 1 y * σ 1 z ↔ y.Coprime z := by
  refine ⟨fun heq ↦ ?_, fun hcop ↦ hcop.sigma_one_mul⟩
  by_contra hncop
  set g := Nat.gcd y z
  have hg1 : 1 < g := by
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left z hy
    have hne1 : g ≠ 1 := fun h1 ↦ hncop h1
    omega
  have hsub : insert g (y * z).divisors ⊆
      (y.divisors ×ˢ z.divisors).image (fun p ↦ p.1 * p.2) := by
    refine Finset.insert_subset_iff.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(g, 1), ?_, mul_one g⟩
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left y z, hy.ne'⟩,
        Nat.one_mem_divisors.mpr hz.ne'⟩
    · intro d hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      refine Finset.mem_image.mpr ⟨(Nat.gcd d y, d / Nat.gcd d y), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d y, hy.ne'⟩, ?_⟩
        refine Nat.mem_divisors.mpr ⟨?_, hz.ne'⟩
        have hg_pos : 0 < Nat.gcd d y := Nat.gcd_pos_of_pos_right d hy
        have hcop : (d / Nat.gcd d y).Coprime (y / Nat.gcd d y) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have hdvd2 : d / Nat.gcd d y ∣ (y / Nat.gcd d y) * z := by
          refine (Nat.mul_dvd_mul_iff_left hg_pos).mp ?_
          calc Nat.gcd d y * (d / Nat.gcd d y) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d y)
            _ ∣ y * z := hdvd
            _ = Nat.gcd d y * ((y / Nat.gcd d y) * z) := by
                rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d y)]
        exact hcop.dvd_of_dvd_mul_left hdvd2
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d y)
  set S := y.divisors ×ˢ z.divisors
  have hp1 : (g, 1) ∈ S := Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left y z, hy.ne'⟩, Nat.one_mem_divisors.mpr hz.ne'⟩
  have hp2 : (1, g) ∈ S := Finset.mem_product.mpr
    ⟨Nat.one_mem_divisors.mpr hy.ne', Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right y z, hz.ne'⟩⟩
  have hp_ne : (g, 1) ≠ (1, g) := fun h12 ↦ by
    have : g = 1 := congr_arg Prod.fst h12
    omega
  have himg_eq : S.image (fun p ↦ p.1 * p.2) = (S.erase (1, g)).image (fun p ↦ p.1 * p.2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun ⟨p, ⟨_, hp⟩, hx⟩ ↦ ⟨p, hp, hx⟩⟩
    rintro ⟨p, hp, rfl⟩
    rcases eq_or_ne p (1, g) with rfl | hne
    · exact ⟨(g, 1), ⟨hp_ne, hp1⟩, by simp⟩
    · exact ⟨p, ⟨hne, hp⟩, rfl⟩
  have hstrict : ∑ d ∈ (y * z).divisors, d < σ 1 y * σ 1 z := by
    calc ∑ d ∈ (y * z).divisors, d
        ≤ ∑ d ∈ S.image (fun p ↦ p.1 * p.2), d :=
          Finset.sum_le_sum_of_subset ((Finset.subset_insert g _).trans hsub)
      _ = ∑ d ∈ (S.erase (1, g)).image (fun p ↦ p.1 * p.2), d := by rw [himg_eq]
      _ ≤ ∑ p ∈ S.erase (1, g), p.1 * p.2 :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
      _ < (1, g).1 * (1, g).2 + ∑ p ∈ S.erase (1, g), p.1 * p.2 := by simp; omega
      _ = ∑ p ∈ S, p.1 * p.2 := Finset.add_sum_erase S (fun p ↦ p.1 * p.2) hp2
      _ = σ 1 y * σ 1 z := by
          simp only [ArithmeticFunction.sigma_one_apply, S]
          rw [Finset.sum_product, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d₁ _ ↦ (Finset.mul_sum z.divisors _ d₁).symm
  rw [← ArithmeticFunction.sigma_one_apply] at hstrict
  omega

/-- Submultiplicativity of the abundancy index: $I(yz) \le I(y) I(z)$ for all
$y, z \in \mathbb{N}$. -/
theorem abundancyIndex_mul_le (y z : ℕ) :
    (y * z).abundancyIndex ≤ y.abundancyIndex * z.abundancyIndex := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  simp only [Nat.abundancyIndex_eq_sigma_one_div]
  have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz
  have hyz0 : (0 : ℚ) < (y : ℚ) * (z : ℚ) := by
    positivity
  have hcast : ((σ 1 (y * z) : ℕ) : ℚ) ≤ (σ 1 y : ℚ) * (σ 1 z : ℚ) := by
    exact_mod_cast sigma_one_mul_le y z
  have hrhs : (σ 1 y : ℚ) / (y : ℚ) * ((σ 1 z : ℚ) / (z : ℚ)) =
      ((σ 1 y : ℚ) * (σ 1 z : ℚ)) / ((y : ℚ) * (z : ℚ)) := by
    field_simp
  rw [hrhs, Nat.cast_mul]
  exact div_le_div_of_nonneg_right hcast hyz0.le

/-- For positive $y, z \in \mathbb{N}$, $I(yz) = I(y) I(z)$ if and only if $\gcd(y, z) = 1$. -/
theorem abundancyIndex_mul_eq_iff {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    (y * z).abundancyIndex = y.abundancyIndex * z.abundancyIndex ↔ y.Coprime z := by
  simp only [Nat.abundancyIndex_eq_sigma_one_div]
  have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hyz0 : (y : ℚ) * (z : ℚ) ≠ 0 := mul_ne_zero hy0 hz0
  have hrhs : (σ 1 y : ℚ) / (y : ℚ) * ((σ 1 z : ℚ) / (z : ℚ)) =
      ((σ 1 y : ℚ) * (σ 1 z : ℚ)) / ((y : ℚ) * (z : ℚ)) := by
    field_simp
  rw [hrhs, Nat.cast_mul, div_eq_div_iff hyz0 hyz0, mul_eq_mul_right_iff]
  simp only [hyz0, or_false]
  exact_mod_cast sigma_one_mul_eq_iff hy hz

/-- Fundamental deficiency identity for coprime natural numbers $u, v$:
$D(u) D(v) - D(uv) = 2 s(u) s(v)$ in $\mathbb{Z}$. -/
theorem deficiency_mul_sub_eq {u v : ℕ} (hcop : u.Coprime v) :
    deficiency u * deficiency v - deficiency (u * v) =
      2 * (aliquotSum u : ℤ) * (aliquotSum v : ℤ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu_pos : 0 < u := pos_of_ne_zero hu
  have hv_pos : 0 < v := pos_of_ne_zero hv
  rw [deficiency, deficiency, deficiency, cast_aliquotSum_int hu_pos, cast_aliquotSum_int hv_pos,
    hcop.sigma_one_mul]
  push_cast
  ring

/-- Submultiplicativity of deficiency on coprime integers: if $\gcd(y, z) = 1$, then
$D(yz) \le D(y) D(z)$. -/
theorem deficiency_mul_le {y z : ℕ} (hcop : y.Coprime z) :
    deficiency (y * z) ≤ deficiency y * deficiency z := by
  have hid := deficiency_mul_sub_eq hcop
  have hnonneg : (0 : ℤ) ≤ 2 * (aliquotSum y : ℤ) * (aliquotSum z : ℤ) := by positivity
  linarith

end SubmultiplicativityAndDeficiencyIdentities

end Papers.arxiv_2108_07697

end
