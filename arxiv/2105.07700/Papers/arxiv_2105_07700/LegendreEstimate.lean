module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07700.LegendrePolytope

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Central Binomial Upper Bound on $\chi_n(t)$ and Asymptotic Ratio Bound

Supporting inequalities for Section 3 (Eq. (11)) of Mikhail Nevskii,
*On Properties of a Regular Simplex Inscribed into a Ball* (`arXiv:2105.07700`):

* `stdLegendre_le_centralBinom_mul_pow`: $\chi_n(t) \le \frac{1}{2^n}\binom{2n}{n} t^n$ for
  $t \ge 1$.
* `nevskiiConst` ($C = \frac{\pi^{1/3}}{\sqrt{12e}\cdot 3^{1/6}}$) and
  `centralBinom_mul_nevskiiConst_lt_volRatioK`: $\frac{1}{2^n}\binom{2n}{n}(C\sqrt{n})^n < K_n$.

## Source correspondence

* Section 3, Eq. (11).

-/

public section

noncomputable section

open Finset MeasureTheory Module Metric
open scoped ENNReal InnerProductSpace Matrix Nat Real

namespace Papers.arxiv_2105_07700

-- ## Upper bound on $\chi_n(t)$ via central binomial coefficients

private lemma choose_mul_choose_sub_eq (n p m : ℕ) (hp : p ≤ n) (hm : m ≤ n) :
    n.choose p * p.choose (n - m) = n.choose m * m.choose (n - p) := by
  rcases lt_or_ge p (n - m) with hpm | hmp
  · rw [Nat.choose_eq_zero_of_lt hpm, mul_zero,
      Nat.choose_eq_zero_of_lt (show m < n - p by omega), mul_zero]
  · have h1 := Nat.choose_mul_factorial_mul_factorial hp
    have h2 := Nat.choose_mul_factorial_mul_factorial hmp
    have h3 := Nat.choose_mul_factorial_mul_factorial hm
    have h4 := Nat.choose_mul_factorial_mul_factorial (show n - p ≤ m by omega)
    have hpos : 0 < (n - m).factorial * (p - (n - m)).factorial * (n - p).factorial := by
      positivity
    have heq1 : (n.choose p * p.choose (n - m)) *
        ((n - m).factorial * (p - (n - m)).factorial * (n - p).factorial) = n.factorial := by
      calc (n.choose p * p.choose (n - m)) *
            ((n - m).factorial * (p - (n - m)).factorial * (n - p).factorial)
          = (n.choose p * (p.choose (n - m) * (n - m).factorial * (p - (n - m)).factorial)) *
              (n - p).factorial := by ring
        _ = n.choose p * p.factorial * (n - p).factorial := by rw [h2]
        _ = n.factorial := h1
    have heq2 : (n.choose m * m.choose (n - p)) *
        ((n - m).factorial * (p - (n - m)).factorial * (n - p).factorial) = n.factorial := by
      have hsub : m - (n - p) = p - (n - m) := by omega
      calc (n.choose m * m.choose (n - p)) *
            ((n - m).factorial * (p - (n - m)).factorial * (n - p).factorial)
          = (n.choose m * (m.choose (n - p) * (n - p).factorial *
              (m - (n - p)).factorial)) * (n - m).factorial := by rw [hsub]; ring
        _ = n.choose m * m.factorial * (n - m).factorial := by rw [h4]
        _ = n.factorial := h3
    exact Nat.eq_of_mul_eq_mul_right hpos (heq1.trans heq2.symm)

private lemma sum_choose_mul_choose_sub_eq (n m : ℕ) :
    ∑ p ∈ Finset.range (n + 1), n.choose p * m.choose (n - p) = (n + m).choose n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma two_pow_mul_choose_le_centralBinom (n k : ℕ) (hk : k ≤ n) :
    2 ^ k * (2 * n - k).choose n ≤ (2 * n).choose n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have hstep : 2 * (2 * n - (k + 1)).choose n ≤ (2 * n - k).choose n := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n - (k + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n - k by omega)
      have hsub1 : 2 * n - (k + 1) - n = n - (k + 1) := by omega
      have hsub2 : 2 * n - k - n = n - k := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac : (2 * n - k).factorial = (2 * n - k) * (2 * n - (k + 1)).factorial := by
        have hpos : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
      have hfac_nk : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        have hpos : n - k = (n - (k + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
      have hpos : 0 < n.factorial * (n - k).factorial := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc (2 * (2 * n - (k + 1)).choose n) * (n.factorial * (n - k).factorial)
          = 2 * (n - k) *
              ((2 * n - (k + 1)).choose n * n.factorial * (n - (k + 1)).factorial) := by
            rw [hfac_nk]; ring
        _ = 2 * (n - k) * (2 * n - (k + 1)).factorial := by rw [h1]
        _ ≤ (2 * n - k) * (2 * n - (k + 1)).factorial :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (2 * n - k).factorial := hfac.symm
        _ = (2 * n - k).choose n * (n.factorial * (n - k).factorial) := by rw [← h2]; ring
    calc 2 ^ (k + 1) * (2 * n - (k + 1)).choose n
        = 2 ^ k * (2 * (2 * n - (k + 1)).choose n) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * (2 * n - k).choose n := Nat.mul_le_mul_left _ hstep
      _ ≤ (2 * n).choose n := ih hk'

/-- For every $n \ge 0$ and every $t \ge 1$,
$\chi_n(t) \le \frac{1}{2^n} \binom{2n}{n} t^n$. -/
theorem stdLegendre_le_centralBinom_mul_pow (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    stdLegendre n t ≤ (1 / (2 : ℝ) ^ n) * ((2 * n).choose n : ℝ) * t ^ n := by
  set u : ℝ := (t - 1) / 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have ht1 : (t + 1) / 2 = u + 1 := by dsimp only [u]; ring
  have ht2 : t = 2 * u + 1 := by dsimp only [u]; ring
  rw [stdLegendre_eq_sum_choose_sq, ht1]
  have hexpand : ∑ p ∈ Finset.range (n + 1),
      (n.choose p : ℝ) ^ 2 * (u + 1) ^ p * u ^ (n - p) =
      ∑ m ∈ Finset.range (n + 1),
        ((∑ p ∈ Finset.range (n + 1), n.choose p ^ 2 * p.choose (n - m) : ℕ) : ℝ) * u ^ m := by
    have hterm : ∀ p ∈ Finset.range (n + 1),
        (n.choose p : ℝ) ^ 2 * (u + 1) ^ p * u ^ (n - p) =
          ∑ m ∈ Finset.range (n + 1),
            (n.choose p : ℝ) ^ 2 * (p.choose (n - m) : ℝ) * u ^ m := by
      intro p hp
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [add_pow u 1, Finset.mul_sum, Finset.sum_mul]
      simp only [one_pow, mul_one]
      have hshift : ∑ r ∈ Finset.range (p + 1),
          (n.choose p : ℝ) ^ 2 * (u ^ r * (p.choose r : ℝ)) * u ^ (n - p) =
          ∑ m ∈ Finset.Ico (n - p) (n + 1),
            (n.choose p : ℝ) ^ 2 * (p.choose (n - m) : ℝ) * u ^ m := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hlen : n + 1 - (n - p) = p + 1 := by omega
        rw [hlen]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub : n - (n - p + r) = p - r := by omega
        rw [hsub, Nat.choose_symm hrp]
        have hpow_u : u ^ r * u ^ (n - p) = u ^ (n - p + r) := by
          rw [← pow_add, Nat.add_comm]
        calc (n.choose p : ℝ) ^ 2 * (u ^ r * (p.choose r : ℝ)) * u ^ (n - p)
            = (n.choose p : ℝ) ^ 2 * (p.choose r : ℝ) * (u ^ r * u ^ (n - p)) := by ring
          _ = (n.choose p : ℝ) ^ 2 * (p.choose r : ℝ) * u ^ (n - p + r) := by rw [hpow_u]
      rw [hshift]
      refine Finset.sum_subset
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2) fun m hm hnot ↦ ?_
      simp only [Finset.mem_range, Finset.mem_Ico] at hm hnot
      have hlt : p < n - m := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rfl
  rw [hexpand, ht2, add_pow (2 * u) 1, Finset.mul_sum]
  simp only [one_pow, mul_one]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hcomb_eq : ∑ p ∈ Finset.range (n + 1), n.choose p ^ 2 * p.choose (n - m) =
      n.choose m * (n + m).choose n := by
    calc ∑ p ∈ Finset.range (n + 1), n.choose p ^ 2 * p.choose (n - m)
        = ∑ p ∈ Finset.range (n + 1), n.choose p * (n.choose p * p.choose (n - m)) := by
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ p ∈ Finset.range (n + 1), n.choose p * (n.choose m * m.choose (n - p)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [choose_mul_choose_sub_eq n p m hpn hmn]
      _ = n.choose m * ∑ p ∈ Finset.range (n + 1), n.choose p * m.choose (n - p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = n.choose m * (n + m).choose n := by rw [sum_choose_mul_choose_sub_eq n m]
  have hbound_nat : 2 ^ (n - m) * (n.choose m * (n + m).choose n) ≤
      (2 * n).choose n * n.choose m := by
    have hadd_sub : 2 * n - (n - m) = n + m := by omega
    have hle := two_pow_mul_choose_le_centralBinom n (n - m) (by omega)
    rw [hadd_sub] at hle
    calc 2 ^ (n - m) * (n.choose m * (n + m).choose n)
        = n.choose m * (2 ^ (n - m) * (n + m).choose n) := by ring
      _ ≤ n.choose m * (2 * n).choose n := Nat.mul_le_mul_left _ hle
      _ = (2 * n).choose n * n.choose m := by ring
  have hbound_real : (2 : ℝ) ^ (n - m) *
      ((∑ p ∈ Finset.range (n + 1), n.choose p ^ 2 * p.choose (n - m) : ℕ) : ℝ) ≤
      ((2 * n).choose n : ℝ) * (n.choose m : ℝ) := by
    rw [hcomb_eq]
    exact_mod_cast hbound_nat
  have hpow2_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  calc ((∑ p ∈ Finset.range (n + 1), n.choose p ^ 2 * p.choose (n - m) : ℕ) : ℝ) * u ^ m
      ≤ (((2 * n).choose n : ℝ) * (n.choose m : ℝ) / (2 : ℝ) ^ (n - m)) * u ^ m := by
        gcongr
        exact (le_div_iff₀' h2_pos).mpr hbound_real
    _ = 1 / (2 : ℝ) ^ n * ((2 * n).choose n : ℝ) * ((2 * u) ^ m * (n.choose m : ℝ)) := by
        rw [hpow2_eq, mul_pow]
        have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2_pos.ne', h2m_ne]

-- ## Nevskii's universal constant $C$ and Stirling comparison with $K_n$

/-- Nevskii's universal constant $C = \frac{\pi^{1/3}}{\sqrt{12e}\cdot 3^{1/6}} \approx 0.2135$. -/
def nevskiiConst : ℝ :=
  Real.pi ^ (1 / 3 : ℝ) / (Real.sqrt (12 * Real.exp 1) * (3 : ℝ) ^ (1 / 6 : ℝ))

/-- Definitional unfolding of `nevskiiConst`. -/
theorem nevskiiConst_def :
    nevskiiConst =
      Real.pi ^ (1 / 3 : ℝ) / (Real.sqrt (12 * Real.exp 1) * (3 : ℝ) ^ (1 / 6 : ℝ)) := by
  unfold nevskiiConst; rfl

theorem nevskiiConst_pos : 0 < nevskiiConst := by
  unfold nevskiiConst
  positivity

private lemma nevskiiConst_sq :
    nevskiiConst ^ 2 = Real.pi ^ (2 / 3 : ℝ) / (12 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) := by
  unfold nevskiiConst
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← Real.rpow_natCast (Real.pi ^ (1 / 3 : ℝ)) 2,
    ← Real.rpow_mul Real.pi_nonneg,
    ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 6 : ℝ)) 2,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  · congr 1; norm_num
  · congr 2; norm_num

private lemma factorial_le_stirling_upper {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hanti : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ k - 1 by omega)
    simpa [Nat.sub_add_cancel hk] using h
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  rw [div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr zero_lt_two)] at hanti
  have hsqrt2 : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul zero_le_two (k : ℝ)
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (Real.pi * (k : ℝ)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 : (k.factorial : ℝ) * Real.sqrt 2 ≤
      (Real.exp 1 * Real.sqrt (Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) * Real.sqrt 2 := by
    calc (k.factorial : ℝ) * Real.sqrt 2
        ≤ Real.exp 1 * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := hanti
      _ = (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) * Real.sqrt 2 := by
          rw [hsqrt2]; ring
      _ ≤ (Real.exp 1 * Real.sqrt (Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
            Real.sqrt 2 := by gcongr
  exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr zero_lt_two)

private lemma one_add_inv_pow_le_exp_half {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (2 * (m : ℝ))) ^ m ≤ Real.exp (1 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 1 + 1 / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (2 * (m : ℝ)))
  calc (1 + 1 / (2 * (m : ℝ))) ^ m
      ≤ (Real.exp (1 / (2 * (m : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp ((m : ℝ) * (1 / (2 * (m : ℝ)))) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp (1 / 2 : ℝ) := by
        congr 1; field_simp [hm_pos.ne']

private lemma centralBinom_div_two_pow_le {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 : ℝ) ^ (2 * m)) * ((4 * m).choose (2 * m) : ℝ) ≤
      (Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) * (4 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hchoose_eq : ((4 * m).choose (2 * m) : ℝ) =
      ((4 * m).factorial : ℝ) / (((2 * m).factorial : ℝ) ^ 2) := by
    have hnat : (4 * m).choose (2 * m) * ((2 * m).factorial ^ 2) = (4 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
      have hsub : 4 * m - 2 * m = 2 * m := by omega
      rw [hsub] at h
      linarith [show (4 * m).choose (2 * m) * (2 * m).factorial * (2 * m).factorial =
        (4 * m).choose (2 * m) * ((2 * m).factorial ^ 2) by ring]
    have hreal : ((4 * m).choose (2 * m) : ℝ) * (((2 * m).factorial : ℝ) ^ 2) =
        ((4 * m).factorial : ℝ) := by exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hreal
  have h4m_up : ((4 * m).factorial : ℝ) ≤
      Real.exp 1 * (2 * Real.sqrt (Real.pi * (m : ℝ))) *
        (4 * (m : ℝ) / Real.exp 1) ^ (4 * m) := by
    have h := factorial_le_stirling_upper (show 1 ≤ 4 * m by omega)
    push_cast at h
    have hsqrt : Real.sqrt (Real.pi * (4 * (m : ℝ))) = 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      rw [show Real.pi * (4 * (m : ℝ)) = (2 ^ 2) * (Real.pi * (m : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    rw [hsqrt] at h
    exact h
  have h2m_lo : (2 * Real.sqrt (Real.pi * (m : ℝ))) * (2 * (m : ℝ) / Real.exp 1) ^ (2 * m) ≤
      ((2 * m).factorial : ℝ) := by
    have h := Stirling.le_factorial_stirling (2 * m)
    push_cast at h
    have hsqrt : Real.sqrt (2 * Real.pi * (2 * (m : ℝ))) = 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      rw [show 2 * Real.pi * (2 * (m : ℝ)) = (2 ^ 2) * (Real.pi * (m : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    rw [hsqrt] at h
    exact h
  rw [hchoose_eq]
  have h2m_sq_lo : (4 * (Real.pi * (m : ℝ))) * ((2 * (m : ℝ) / Real.exp 1) ^ (2 * m)) ^ 2 ≤
      ((2 * m).factorial : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) h2m_lo 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  calc 1 / (2 : ℝ) ^ (2 * m) * (((4 * m).factorial : ℝ) / ((2 * m).factorial : ℝ) ^ 2)
      ≤ 1 / (2 : ℝ) ^ (2 * m) *
          ((Real.exp 1 * (2 * Real.sqrt (Real.pi * (m : ℝ))) *
            (4 * (m : ℝ) / Real.exp 1) ^ (4 * m)) /
          (4 * (Real.pi * (m : ℝ)) * ((2 * (m : ℝ) / Real.exp 1) ^ (2 * m)) ^ 2)) := by
        gcongr
    _ = (Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) * (4 : ℝ) ^ m := by
        rw [div_pow, mul_pow, div_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * m * 2 = 4 * m by ring]
        have h4_4m : (4 : ℝ) ^ (4 * m) =
            (4 : ℝ) ^ m * (4 : ℝ) ^ m * ((4 : ℝ) ^ m * (4 : ℝ) ^ m) := by
          rw [show 4 * m = (m + m) + (m + m) by ring, pow_add, pow_add]
        have h2_4m : (2 : ℝ) ^ (4 * m) = (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
          rw [show 4 * m = 2 * (m + m) by ring, pow_mul, pow_add]; norm_num
        have h2_2m : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
          rw [pow_mul]; norm_num
        rw [h4_4m, h2_4m, h2_2m]
        nth_rw 2 [← Real.sq_sqrt (show 0 ≤ Real.pi * (m : ℝ) by positivity)]
        have ha : (4 : ℝ) ^ m ≠ 0 := by positivity
        have hc : (m : ℝ) ^ (4 * m) ≠ 0 := by positivity
        have hd : (Real.exp 1) ^ (4 * m) ≠ 0 := by positivity
        have he : Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := by positivity
        field_simp [ha, hc, hd, he]; ring

private lemma centralBinom_mul_nevskiiConst_lt_volRatioK_even {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 : ℝ) ^ (2 * m)) * ((2 * (2 * m)).choose (2 * m) : ℝ) *
      (nevskiiConst * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ (2 * m) <
      volRatioK (2 * m) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  rw [volRatioK_two_mul hm]
  have hcb := centralBinom_div_two_pow_le hm
  have hpow_C : (nevskiiConst * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ (2 * m) =
      (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (6 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
    rw [pow_mul, mul_pow, nevskiiConst_sq, Real.sq_sqrt (by positivity)]
    push_cast; congr 1; field_simp; ring
  have hlhs_le : 1 / (2 : ℝ) ^ (2 * m) * ((2 * (2 * m)).choose (2 * m) : ℝ) *
      (nevskiiConst * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ (2 * m) ≤
      (Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) *
        (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
          (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
    rw [show 2 * (2 * m) = 4 * m by ring, hpow_C]
    calc 1 / (2 : ℝ) ^ (2 * m) * ((4 * m).choose (2 * m) : ℝ) *
          (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (6 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m
        ≤ ((Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) * (4 : ℝ) ^ m) *
            (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
              (6 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by gcongr
      _ = (Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) *
            (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
              (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
          rw [mul_assoc, ← mul_pow]
          congr 2; field_simp; ring
  -- Lower bound on `K_{2m}`
  have h2m_lo : (2 * Real.sqrt (Real.pi * (m : ℝ))) * (2 * (m : ℝ) / Real.exp 1) ^ (2 * m) ≤
      ((2 * m).factorial : ℝ) := by
    have h := Stirling.le_factorial_stirling (2 * m)
    push_cast at h
    have hsqrt : Real.sqrt (2 * Real.pi * (2 * (m : ℝ))) = 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      rw [show 2 * Real.pi * (2 * (m : ℝ)) = (2 ^ 2) * (Real.pi * (m : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    rwa [hsqrt] at h
  have hm_up := factorial_le_stirling_upper hm
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h2m1_pow : (2 * (m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2) ≤
      (2 : ℝ) ^ m * (m : ℝ) ^ m * 2 * Real.sqrt (3 * (m : ℝ)) := by
    rw [Real.rpow_add h2m1_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hbase : (2 * (m : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * (m : ℝ) ^ m * 2 := by
      have heq : 2 * (m : ℝ) + 1 = (2 * (m : ℝ)) * (1 + 1 / (2 * (m : ℝ))) := by
        field_simp [hm_pos.ne']
      rw [heq, mul_pow, mul_pow]
      calc (2 : ℝ) ^ m * (m : ℝ) ^ m * (1 + 1 / (2 * (m : ℝ))) ^ m
          ≤ (2 : ℝ) ^ m * (m : ℝ) ^ m * Real.exp (1 / 2 : ℝ) := by
            gcongr; exact one_add_inv_pow_le_exp_half hm
        _ ≤ (2 : ℝ) ^ m * (m : ℝ) ^ m * 2 := by gcongr
    have hsq3 : Real.sqrt (2 * (m : ℝ) + 1) ≤ Real.sqrt (3 * (m : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    gcongr
  have hrhs_ge : (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ)))) *
      (4 * Real.pi * (m : ℝ) / Real.exp 1) ^ m ≤
      ((2 * m).factorial : ℝ) * (2 * Real.pi * (m : ℝ)) ^ m /
        ((m.factorial : ℝ) * (2 * (m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2)) := by
    calc (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ)))) *
          (4 * Real.pi * (m : ℝ) / Real.exp 1) ^ m
        = ((2 * Real.sqrt (Real.pi * (m : ℝ))) * (2 * (m : ℝ) / Real.exp 1) ^ (2 * m)) *
            (2 * Real.pi * (m : ℝ)) ^ m /
            ((Real.exp 1 * Real.sqrt (Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) *
              ((2 : ℝ) ^ m * (m : ℝ) ^ m * 2 * Real.sqrt (3 * (m : ℝ)))) := by
          rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, div_pow, mul_pow, mul_pow,
            show 2 * m = m + m by ring, pow_add, pow_add, pow_add]
          have h4_m : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          rw [h4_m]
          have ha : Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := by positivity
          have hb : Real.sqrt (3 * (m : ℝ)) ≠ 0 := by positivity
          have hc : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hd : (m : ℝ) ^ m ≠ 0 := by positivity
          have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
          have hf : (Real.exp 1) ^ m ≠ 0 := by positivity
          field_simp [ha, hb, hc, hd, he, hf]
      _ ≤ ((2 * m).factorial : ℝ) * (2 * Real.pi * (m : ℝ)) ^ m /
            ((m.factorial : ℝ) * (2 * (m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2)) := by
          gcongr
  -- Compare `(e / (2 * sqrt (pi * m))) * A ^ m < (1 / (e * sqrt (3 * m))) * B ^ m`
  have hA_pos : 0 < 2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
      (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  have hB_ge : 12 * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
      (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ≤
      4 * Real.pi * (m : ℝ) / Real.exp 1 := by
    have hpi_eq : Real.pi = Real.pi ^ (1 / 3 : ℝ) * Real.pi ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    have h3pi_gt : (2 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) * Real.pi ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) Real.pi_nonneg]
      have hlt : (2 : ℝ) ^ (3 : ℝ) < 3 * Real.pi := by
        have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
        linarith [Real.pi_gt_three]
      calc (2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul zero_le_two]; norm_num
        _ < (3 * Real.pi) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
    have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have h3_ne : (3 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    have h8_le : 8 / (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 4 * Real.pi ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 12 * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
          (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)))
        = (8 / (3 : ℝ) ^ (1 / 3 : ℝ)) *
            (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / Real.exp 1) := by
          field_simp [he_ne, h3_ne]; ring
      _ ≤ (4 * Real.pi ^ (1 / 3 : ℝ)) *
            (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / Real.exp 1) := by gcongr
      _ = 4 * (Real.pi ^ (1 / 3 : ℝ) * Real.pi ^ (2 / 3 : ℝ)) * (m : ℝ) / Real.exp 1 := by
          ring
      _ = 4 * Real.pi * (m : ℝ) / Real.exp 1 := by rw [← hpi_eq]
  have hpow_12 : (12 : ℝ) ^ 1 ≤ (12 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) hm
  have hpow_AB : 12 * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
      (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m ≤
      (4 * Real.pi * (m : ℝ) / Real.exp 1) ^ m := by
    calc 12 * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
          (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m
        ≤ (12 : ℝ) ^ m * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
          gcongr; simpa using hpow_12
      _ = (12 * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)))) ^ m := (mul_pow _ _ _).symm
      _ ≤ (4 * Real.pi * (m : ℝ) / Real.exp 1) ^ m :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) hA_pos.le) hB_ge m
  have hpref : Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ))) <
      12 * (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ)))) := by
    have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
    have he_sq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith
    have hsqrt_le : Real.sqrt (3 * (m : ℝ)) ≤ 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      calc Real.sqrt (3 * (m : ℝ))
          ≤ Real.sqrt (4 * (Real.pi * (m : ℝ))) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
        _ = 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
            rw [show 4 * (Real.pi * (m : ℝ)) = 2 ^ 2 * (Real.pi * (m : ℝ)) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hs_ne : Real.sqrt (3 * (m : ℝ)) ≠ 0 := by positivity
    have hs_pos : 0 < Real.sqrt (3 * (m : ℝ)) := by positivity
    have hmul : Real.exp 1 * Real.exp 1 * Real.sqrt (3 * (m : ℝ)) <
        24 * Real.sqrt (Real.pi * (m : ℝ)) := by
      calc Real.exp 1 * Real.exp 1 * Real.sqrt (3 * (m : ℝ))
          < 9 * Real.sqrt (3 * (m : ℝ)) := by nlinarith
        _ ≤ 24 * Real.sqrt (Real.pi * (m : ℝ)) := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    calc Real.exp 1
        = (Real.exp 1 * Real.exp 1 * Real.sqrt (3 * (m : ℝ))) /
            (Real.exp 1 * Real.sqrt (3 * (m : ℝ))) := by
          field_simp [he_ne, hs_ne]
      _ < (24 * Real.sqrt (Real.pi * (m : ℝ))) /
            (Real.exp 1 * Real.sqrt (3 * (m : ℝ))) := by gcongr
      _ = 12 * (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ)))) *
            (2 * Real.sqrt (Real.pi * (m : ℝ))) := by
          field_simp [he_ne, hs_ne]; ring
  calc 1 / (2 : ℝ) ^ (2 * m) * ((2 * (2 * m)).choose (2 * m) : ℝ) *
        (nevskiiConst * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ (2 * m)
      ≤ (Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) *
          (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := hlhs_le
    _ < (12 * (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ))))) *
          (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by gcongr
    _ = (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ)))) *
          (12 * (2 * Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (3 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m) := by ring
    _ ≤ (1 / (Real.exp 1 * Real.sqrt (3 * (m : ℝ)))) *
          (4 * Real.pi * (m : ℝ) / Real.exp 1) ^ m := by gcongr
    _ ≤ ((2 * m).factorial : ℝ) * (2 * Real.pi * (m : ℝ)) ^ m /
          ((m.factorial : ℝ) * (2 * (m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2)) := hrhs_ge

private lemma centralBinom_mul_nevskiiConst_lt_volRatioK_odd {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) *
      (nevskiiConst * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) <
      volRatioK (2 * m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hC_nonneg : 0 ≤ nevskiiConst := nevskiiConst_pos.le
  rw [volRatioK_two_mul_add_one m]
  have hchoose_step : ((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) ≤
      4 * ((4 * m).choose (2 * m) : ℝ) := by
    have hnat : (4 * m + 2).choose (2 * m + 1) ≤ 4 * (4 * m).choose (2 * m) := by
      have h1 : (4 * m + 2) * (4 * m + 1).choose (2 * m) =
          (4 * m + 2).choose (2 * m + 1) * (2 * m + 1) :=
        Nat.add_one_mul_choose_eq (4 * m + 1) (2 * m)
      have h2 : (4 * m + 1) * (4 * m).choose (2 * m) =
          (4 * m + 1).choose (2 * m) * (2 * m + 1) := by
        have h := Nat.choose_mul_succ_eq (4 * m) (2 * m)
        have hsub : 4 * m + 1 - 2 * m = 2 * m + 1 := by omega
        rw [hsub, Nat.mul_comm] at h
        exact h
      have hmul : (4 * m + 2).choose (2 * m + 1) * ((2 * m + 1) ^ 2) =
          (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by
        calc (4 * m + 2).choose (2 * m + 1) * ((2 * m + 1) ^ 2)
            = ((4 * m + 2).choose (2 * m + 1) * (2 * m + 1)) * (2 * m + 1) := by ring
          _ = (4 * m + 2) * ((4 * m + 1).choose (2 * m) * (2 * m + 1)) := by rw [← h1]; ring
          _ = (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by rw [← h2]; ring
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 * m + 1) ^ 2)
      rw [hmul]
      nlinarith
    have heq : 2 * (2 * m + 1) = 4 * m + 2 := by ring
    rw [heq]
    exact_mod_cast hnat
  have hcb_odd : 1 / (2 : ℝ) ^ (2 * m + 1) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) ≤
      (Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) * (4 : ℝ) ^ m := by
    have hstep1 : 1 / (2 : ℝ) ^ (2 * m + 1) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ) ≤
        1 / ((2 : ℝ) ^ (2 * m) * 2) * (4 * ((4 * m).choose (2 * m) : ℝ)) := by
      rw [pow_succ]
      gcongr
    calc 1 / (2 : ℝ) ^ (2 * m + 1) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ)
        ≤ 1 / ((2 : ℝ) ^ (2 * m) * 2) * (4 * ((4 * m).choose (2 * m) : ℝ)) := hstep1
      _ = 2 * (1 / (2 : ℝ) ^ (2 * m) * ((4 * m).choose (2 * m) : ℝ)) := by ring
      _ ≤ 2 * ((Real.exp 1 / (2 * Real.sqrt (Real.pi * (m : ℝ)))) * (4 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (centralBinom_div_two_pow_le hm) zero_le_two
      _ = (Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) * (4 : ℝ) ^ m := by ring
  have hpow_C_odd : (nevskiiConst * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) ≤
      (nevskiiConst * Real.sqrt (3 * (m : ℝ))) *
        (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
    rw [pow_succ', pow_mul, mul_pow, nevskiiConst_sq, Real.sq_sqrt (by positivity)]
    push_cast
    have hsqrt3 : Real.sqrt (2 * (m : ℝ) + 1) ≤ Real.sqrt (3 * (m : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hbase3 : Real.pi ^ (2 / 3 : ℝ) / (12 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) *
        (2 * (m : ℝ) + 1) ≤
        Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) := by
      calc Real.pi ^ (2 / 3 : ℝ) / (12 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) *
            (2 * (m : ℝ) + 1)
          ≤ Real.pi ^ (2 / 3 : ℝ) / (12 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) *
              (3 * (m : ℝ)) := by
            gcongr; linarith
        _ = Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) := by
            ring
    gcongr
  -- Lower bound on `K_{2m+1} = (2^m / sqrt (m + 1)) * (2 - 1/(m + 1))^(m + 1/2) * pi^m * m!`
  have hm_lo := Stirling.le_factorial_stirling m
  have h2_sub : (3 / 2 : ℝ) ≤ 2 - 1 / ((m : ℝ) + 1) := by
    have : 1 / ((m : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h3_half_pow : (3 / 2 : ℝ) ^ ((m : ℝ) + 1 / 2) =
      ((3 : ℝ) ^ m / (2 : ℝ) ^ m) * (Real.sqrt 3 / Real.sqrt 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, div_pow,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
  have hK_odd_ge : (Real.sqrt 3 * Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1))) *
      (3 * Real.pi * ((m : ℝ) / Real.exp 1)) ^ m ≤
      ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) *
        (2 - 1 / ((m : ℝ) + 1)) ^ ((m : ℝ) + 1 / 2) *
        Real.pi ^ m * (m.factorial : ℝ) := by
    have hsqrt_div_pim : Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1)) =
        Real.sqrt (Real.pi * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) :=
      Real.sqrt_div (mul_nonneg Real.pi_nonneg hm_pos.le) ((m : ℝ) + 1)
    have hsqrt_2pim : Real.sqrt (2 * Real.pi * (m : ℝ)) =
        Real.sqrt 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      rw [mul_assoc, Real.sqrt_mul zero_le_two]
    calc (Real.sqrt 3 * Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1))) *
          (3 * Real.pi * ((m : ℝ) / Real.exp 1)) ^ m
        = ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) *
            (3 / 2 : ℝ) ^ ((m : ℝ) + 1 / 2) *
            Real.pi ^ m * (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
          rw [h3_half_pow, hsqrt_div_pim, hsqrt_2pim, mul_pow, mul_pow]
          have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
          have hsm1_ne : Real.sqrt ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp [h2m_ne, hs2_ne, hsm1_ne]
      _ ≤ ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) *
            (2 - 1 / ((m : ℝ) + 1)) ^ ((m : ℝ) + 1 / 2) *
            Real.pi ^ m * (m.factorial : ℝ) := by
          gcongr
  have hC_lt : nevskiiConst < 1 / 2 := by
    unfold nevskiiConst
    have hpi_lt : Real.pi ^ (1 / 3 : ℝ) < 2 := by
      have h1 : Real.pi < (2 : ℝ) ^ (3 : ℝ) := by
        linarith [Real.pi_lt_four, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      calc Real.pi ^ (1 / 3 : ℝ) < ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow Real.pi_nonneg h1 (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul zero_le_two]; norm_num
    have hexp_gt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hsqrt_gt : 4 < Real.sqrt (12 * Real.exp 1) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    have h3_gt : 1 < (3 : ℝ) ^ (1 / 6 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpref_odd : (Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) *
      (nevskiiConst * Real.sqrt (3 * (m : ℝ))) <
      Real.sqrt 3 * Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1)) := by
    have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hsqrt_cancel : Real.sqrt (3 * (m : ℝ)) / Real.sqrt (Real.pi * (m : ℝ)) =
        Real.sqrt 3 / Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul Real.pi_nonneg]
      have hm_ne : Real.sqrt (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    have h32_lt_pi : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_three]
    have hratio_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1)) := by
      rw [Real.le_sqrt (by norm_num) (div_nonneg (mul_nonneg Real.pi_nonneg hm_pos.le)
        (by positivity))]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.two_le_pi]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_div_pos : 0 < Real.sqrt 3 / Real.sqrt Real.pi :=
      div_pos hs3_pos (Real.sqrt_pos.mpr Real.pi_pos)
    calc (Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) *
          (nevskiiConst * Real.sqrt (3 * (m : ℝ)))
        = Real.exp 1 * nevskiiConst *
            (Real.sqrt (3 * (m : ℝ)) / Real.sqrt (Real.pi * (m : ℝ))) := by ring
      _ = Real.exp 1 * nevskiiConst * (Real.sqrt 3 / Real.sqrt Real.pi) := by
          rw [hsqrt_cancel]
      _ < 3 * (1 / 2) * (Real.sqrt 3 / Real.sqrt Real.pi) :=
          mul_lt_mul_of_pos_right
            (mul_lt_mul' he_lt.le hC_lt hC_nonneg (by norm_num)) hsqrt_div_pos
      _ < Real.sqrt 3 := by
          have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
          rw [show 3 * (1 / 2 : ℝ) * (Real.sqrt 3 / Real.sqrt Real.pi) =
            ((3 / 2 : ℝ) / Real.sqrt Real.pi) * Real.sqrt 3 by ring]
          have hfrac_lt : (3 / 2 : ℝ) / Real.sqrt Real.pi < 1 := by
            rw [div_lt_one hsp_pos]; exact h32_lt_pi
          simpa using mul_lt_mul_of_pos_right hfrac_lt hs3_pos
      _ ≤ Real.sqrt 3 * Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1)) :=
          le_mul_of_one_le_right hs3_pos.le hratio_ge1
  have hbase_odd : Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) ≤
      3 * Real.pi * ((m : ℝ) / Real.exp 1) := by
    have hpi_eq : Real.pi = Real.pi ^ (1 / 3 : ℝ) * Real.pi ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    have h3_gt : (1 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hpi_gt : (1 : ℝ) < Real.pi ^ (1 / 3 : ℝ) :=
      Real.one_lt_rpow (by linarith [Real.two_le_pi]) (by norm_num)
    have hnum_nonneg : 0 ≤ Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) :=
      mul_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hm_pos.le
    have hden_le : Real.exp 1 ≤ Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ) :=
      le_mul_of_one_le_right (Real.exp_pos 1).le h3_gt.le
    calc Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))
        ≤ Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / Real.exp 1 :=
          div_le_div_of_nonneg_left hnum_nonneg (Real.exp_pos 1) hden_le
      _ ≤ 3 * Real.pi * ((m : ℝ) / Real.exp 1) := by
          have h3pi : Real.pi ^ (2 / 3 : ℝ) ≤ 3 * Real.pi := by
            calc Real.pi ^ (2 / 3 : ℝ)
                ≤ 3 * (Real.pi ^ (1 / 3 : ℝ) * Real.pi ^ (2 / 3 : ℝ)) := by
                  nlinarith [Real.rpow_nonneg Real.pi_nonneg (2 / 3 : ℝ)]
              _ = 3 * Real.pi := by rw [← hpi_eq]
          have heq1 : Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / Real.exp 1 =
              Real.pi ^ (2 / 3 : ℝ) * ((m : ℝ) / Real.exp 1) := by ring
          rw [heq1]
          exact mul_le_mul_of_nonneg_right h3pi (div_nonneg hm_pos.le (Real.exp_pos 1).le)
  have hpow_C_odd_nonneg :
      0 ≤ (nevskiiConst * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) :=
    pow_nonneg (mul_nonneg hC_nonneg (Real.sqrt_nonneg _)) _
  have hcb_odd_rhs_nonneg :
      0 ≤ (Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) * (4 : ℝ) ^ m :=
    mul_nonneg (div_nonneg (Real.exp_pos 1).le (Real.sqrt_nonneg _))
      (pow_nonneg (by norm_num) _)
  have hprod1 : (1 / (2 : ℝ) ^ (2 * m + 1) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℝ)) *
      (nevskiiConst * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) ≤
      ((Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) * (4 : ℝ) ^ m) *
        ((nevskiiConst * Real.sqrt (3 * (m : ℝ))) *
          (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
            (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m) :=
    mul_le_mul hcb_odd hpow_C_odd hpow_C_odd_nonneg hcb_odd_rhs_nonneg
  have hrearr : ((Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) * (4 : ℝ) ^ m) *
      ((nevskiiConst * Real.sqrt (3 * (m : ℝ))) *
        (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
          (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m) =
      ((Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) *
        (nevskiiConst * Real.sqrt (3 * (m : ℝ)))) *
        (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
          (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
    have h1 : (4 : ℝ) ^ m * (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
        (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m =
        (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m := by
      rw [← mul_pow]; congr 1; ring
    calc ((Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) * (4 : ℝ) ^ m) *
          ((nevskiiConst * Real.sqrt (3 * (m : ℝ))) *
            (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
              (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m)
        = ((Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) *
            (nevskiiConst * Real.sqrt (3 * (m : ℝ)))) *
            ((4 : ℝ) ^ m * (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
              (4 * Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m) := by ring
      _ = _ := by rw [h1]
  have hA_odd_nonneg :
      0 ≤ Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ)) :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hm_pos.le)
      (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg (by norm_num) _))
  have hA_odd_pow_pos :
      0 < (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) / (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m :=
    pow_pos (div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) hm_pos)
      (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num) _))) _
  have hrhs_pref_nonneg : 0 ≤ Real.sqrt 3 * Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpow_odd : (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
      (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m ≤
      (3 * Real.pi * ((m : ℝ) / Real.exp 1)) ^ m :=
    pow_le_pow_left₀ hA_odd_nonneg hbase_odd m
  have hprod2 : ((Real.exp 1 / Real.sqrt (Real.pi * (m : ℝ))) *
      (nevskiiConst * Real.sqrt (3 * (m : ℝ)))) *
      (Real.pi ^ (2 / 3 : ℝ) * (m : ℝ) /
        (Real.exp 1 * (3 : ℝ) ^ (1 / 3 : ℝ))) ^ m <
      (Real.sqrt 3 * Real.sqrt (Real.pi * (m : ℝ) / ((m : ℝ) + 1))) *
        (3 * Real.pi * ((m : ℝ) / Real.exp 1)) ^ m :=
    lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hpref_odd hA_odd_pow_pos)
      (mul_le_mul_of_nonneg_left hpow_odd hrhs_pref_nonneg)
  exact lt_of_le_of_lt (hprod1.trans_eq hrearr) (lt_of_lt_of_le hprod2 hK_odd_ge)

/-- For every $n \ge 1$, $\frac{1}{2^n} \binom{2n}{n} (C \sqrt{n})^n < K_n$. -/
theorem centralBinom_mul_nevskiiConst_lt_volRatioK {n : ℕ} (hn : 1 ≤ n) :
    (1 / (2 : ℝ) ^ n) * ((2 * n).choose n : ℝ) * (nevskiiConst * Real.sqrt (n : ℝ)) ^ n <
      volRatioK n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hK1 : volRatioK 1 = 1 := by
      have h := volRatioK_two_mul_add_one 0
      norm_num at h
      exact h
    rw [hK1]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, pow_one]
    have h21 : (2 : ℕ).choose 1 = 2 := by decide
    rw [h21]
    norm_num
    unfold nevskiiConst
    have hpi_lt : Real.pi ^ (1 / 3 : ℝ) < 2 := by
      have h1 : Real.pi < (2 : ℝ) ^ (3 : ℝ) := by
        linarith [Real.pi_lt_four, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      calc Real.pi ^ (1 / 3 : ℝ) < ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow Real.pi_nonneg h1 (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul zero_le_two]; norm_num
    have hexp_gt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hsqrt_gt : 4 < Real.sqrt (12 * Real.exp 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have h3_gt : 1 < (3 : ℝ) ^ (1 / 6 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [div_lt_one (by positivity)]
    nlinarith
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by ring
      rw [h2m]
      exact centralBinom_mul_nevskiiConst_lt_volRatioK_even (by omega)
    · exact centralBinom_mul_nevskiiConst_lt_volRatioK_odd (by omega)


end Papers.arxiv_2105_07700
