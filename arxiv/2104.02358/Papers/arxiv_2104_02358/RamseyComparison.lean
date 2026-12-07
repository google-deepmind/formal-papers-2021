module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enhui Shi, Hui Xu, "A dynamical argument
   for a Ramsey property", arXiv:2104.02358, https://arxiv.org/abs/2104.02358. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Enhui Shi and Hui Xu,
"A dynamical argument for a Ramsey property", arXiv:2104.02358 (v3),
https://arxiv.org/abs/2104.02358. Original paper copyright (c) 2021 Enhui Shi and Hui Xu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02358.RamseyBounds
public import Papers.arxiv_2104_02358.SuperPolynomial

/-!
# Subsequence Extraction, Ramsey Sandwich, and Classical Bound Comparison

This module formalizes the Section 3 subsequence-extraction, two-sided Ramsey-sandwich, and
classical-bound comparison results of Enhui Shi and Hui Xu, *A dynamical argument for a Ramsey
property* (`arXiv:2104.02358v3`), building on `Papers.arxiv_2104_02358.RamseyBounds` and
`Papers.arxiv_2104_02358.SuperPolynomial`:

1. **Divergence from logarithmic super-polynomiality**: any `q : ℕ → ℕ` such that
   `n ↦ (q (⌊Real.log n⌋₊ + 1) : ℝ)` or `n ↦ (q (⌊Real.sqrt (Real.log n)⌋₊ + 1) : ℝ)` is
   super-polynomial tends to infinity (`Filter.Tendsto q Filter.atTop Filter.atTop`), together with
   explicit `ℕ → ℕ` witnesses inhabiting both hypotheses and quadratic-exponential domination over
   `(2 : ℝ) ^ (C * (2 * n + 1) ^ 2 * k)`.
2. **Pigeonhole subsequence extraction and Ramsey sandwich**: whenever `1 ≤ g n` eventually,
   `2 ≤ q n` eventually, and
   `Filter.limsup (fun n ↦ (oppositeRamsey (g n) (q n) : ℝ≥0∞)) Filter.atTop < ⊤`, there exist
   an integer `r ≥ 2` and a strictly increasing positive-integer subsequence `n` along which
   `oppositeRamsey (g (n i)) (q (n i)) = r` and
   `symmetricMulticolorRamsey (g (n i)) r ≤ q (n i) < symmetricMulticolorRamsey (g (n i)) (r + 1)`.
3. **Specialization to `(2 * n + 1) ^ 2` colors and classical Ramsey comparison**: combining the
   Ramsey sandwich along `(n i)` with super-exponential growth (`q m / A ^ m → ∞`), the
   Greenwood–Gleason upper bound, the Abbott / Lefmann–Rödl exponential lower bound, and the
   quadratic-exponential domination regime (`q (⌊Real.sqrt (Real.log n)⌋₊ + 1)` super-polynomial)
   beating `(2 : ℝ) ^ (C * (2 * n i + 1) ^ 2 * (r + 1))` for every `C : ℝ`.

## Main declarations

- `Papers.arxiv_2104_02358.tendsto_nat_atTop_of_isSuperPolynomial_log_floor`: divergence `q → ∞`
  when `n ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)` is super-polynomial.
- `Papers.arxiv_2104_02358.tendsto_nat_atTop_of_isSuperPolynomial_sqrt_log_floor`: divergence
  `q → ∞` when `n ↦ (q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) : ℝ)` is super-polynomial.
- `Papers.arxiv_2104_02358.liminf_div_two_rpow_sq_odd_eq_top_of_isSuperPolynomial_sqrt_log_floor`:
  quadratic-exponential domination over `(2 : ℝ) ^ (C * (2 * n + 1) ^ 2 * k)` for all `C : ℝ` and
  `k : ℕ`.
- `Papers.arxiv_2104_02358.isSuperPolynomial_two_pow_four_pow_log_floor`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_two_pow_four_pow_sq_sqrt_log_floor`: explicit `ℕ → ℕ`
  sequences inhabiting both logarithmic super-polynomiality hypotheses.
- `Papers.arxiv_2104_02358.exists_strictMono_oppositeRamsey_eq_of_limsup_lt_top`: general
  color-count pigeonhole subsequence extraction and two-sided Ramsey sandwich from finite `limsup`.
- `Papers.arxiv_2104_02358.exists_strictMono_oppositeRamsey_sq_odd_eq_and_sandwich`:
  `(2 * n + 1) ^ 2`-color specialization combining super-exponential `q m / A ^ m` divergence,
  constant opposite-Ramsey subsequence extraction, the Ramsey sandwich, and classical lower and
  upper Ramsey bounds.
- `Papers.arxiv_2104_02358.exists_strictMono_ramsey_gt_two_rpow_of_sqrt_log_floor`:
  subsequence extraction under `q (⌊Real.sqrt (Real.log n)⌋₊ + 1)` super-polynomiality yielding
  `symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)` faster than
  `(2 : ℝ) ^ (C * (2 * n i + 1) ^ 2 * (r + 1))` for every `C : ℝ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.02358v3`):
- Section 3 (lines 215–233):
  `exists_strictMono_oppositeRamsey_eq_of_limsup_lt_top`,
  `exists_strictMono_oppositeRamsey_sq_odd_eq_and_sandwich`.
- Section 3 (lines 235–244):
  `tendsto_nat_atTop_of_isSuperPolynomial_log_floor`,
  `isSuperPolynomial_two_pow_four_pow_log_floor`.
- Section 3 (lines 245–252):
  `tendsto_nat_atTop_of_isSuperPolynomial_sqrt_log_floor`,
  `isSuperPolynomial_two_pow_four_pow_sq_sqrt_log_floor`,
  `liminf_div_two_rpow_sq_odd_eq_top_of_isSuperPolynomial_sqrt_log_floor`,
  `exists_strictMono_ramsey_gt_two_rpow_of_sqrt_log_floor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_02358

open Real
open scoped ENNReal

private lemma liminf_ofReal_eq_top_iff_tendsto_atTop {u : ℕ → ℝ} :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop = ⊤ ↔
      Filter.Tendsto u Filter.atTop Filter.atTop :=
  ⟨fun h ↦ ENNReal.tendsto_ofReal_nhds_top.mp (tendsto_of_le_liminf_of_limsup_le h.ge le_top),
    fun h ↦ (ENNReal.tendsto_ofReal_nhds_top.mpr h).liminf_eq⟩

/-! ### 1. Divergence and Quadratic-Exponential Domination from Super-Polynomiality -/

section SuperPolynomialComparison

private lemma tendsto_nat_atTop_of_liminf_ofReal_eq_top {q : ℕ → ℕ}
    (h : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (q n : ℝ)) Filter.atTop = ⊤) :
    Filter.Tendsto q Filter.atTop Filter.atTop := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop Filter.atTop :=
    liminf_ofReal_eq_top_iff_tendsto_atTop.mp h
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht (M : ℝ)
  exact ⟨N, fun n hn ↦ Nat.cast_le.mp (hN n hn)⟩

/-- If `q : ℕ → ℕ` satisfies `IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ))`,
then `q` tends to `∞` along `Filter.atTop`. -/
theorem tendsto_nat_atTop_of_isSuperPolynomial_log_floor {q : ℕ → ℕ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ (q (⌊log (n : ℝ)⌋₊ + 1) : ℝ))) :
    Filter.Tendsto q Filter.atTop Filter.atTop := by
  have hlim := liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor
    (fun n ↦ Nat.cast_nonneg (q n)) hq zero_lt_one
  simp only [one_pow, div_one] at hlim
  exact tendsto_nat_atTop_of_liminf_ofReal_eq_top hlim

/-- If `q : ℕ → ℕ` satisfies
`IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) : ℝ))`, then `q` tends
to `∞` along `Filter.atTop`. -/
theorem tendsto_nat_atTop_of_isSuperPolynomial_sqrt_log_floor {q : ℕ → ℕ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ (q (⌊sqrt (log (n : ℝ))⌋₊ + 1) : ℝ))) :
    Filter.Tendsto q Filter.atTop Filter.atTop := by
  have hlim := liminf_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor
    (fun n ↦ Nat.cast_nonneg (q n)) hq zero_lt_one
  simp only [one_pow, div_one] at hlim
  exact tendsto_nat_atTop_of_liminf_ofReal_eq_top hlim

/-- **Quadratic-exponential domination over exponential `(2 * n + 1) ^ 2 * k` bounds.** If
`q : ℕ → ℕ` satisfies
`IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) : ℝ))`, then for every
`C : ℝ` and every `k : ℕ`,
`Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((q n : ℝ) / (2 : ℝ) ^ (C * (2 * n + 1) ^ 2 * k)))`
along `Filter.atTop` equals `⊤`. -/
theorem liminf_div_two_rpow_sq_odd_eq_top_of_isSuperPolynomial_sqrt_log_floor {q : ℕ → ℕ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ (q (⌊sqrt (log (n : ℝ))⌋₊ + 1) : ℝ)))
    (C : ℝ) (k : ℕ) :
    Filter.liminf
      (fun n : ℕ ↦
        ENNReal.ofReal ((q n : ℝ) / (2 : ℝ) ^ (C * (((2 * n + 1) ^ 2 : ℕ) : ℝ) * (k : ℝ))))
      Filter.atTop = ⊤ := by
  rw [liminf_ofReal_eq_top_iff_tendsto_atTop]
  let M : ℝ := max (C * (k : ℝ)) 1
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_right _ _)
  let A : ℝ := (2 : ℝ) ^ (9 * M)
  have hA : 0 < A := rpow_pos_of_pos zero_lt_two (9 * M)
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ) / A ^ (n ^ 2)) Filter.atTop Filter.atTop :=
    liminf_ofReal_eq_top_iff_tendsto_atTop.mp
      (liminf_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor
        (fun n ↦ Nat.cast_nonneg (q n)) hq hA)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hbase
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hsq_nat : (2 * n + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
  have hsq_real : (((2 * n + 1) ^ 2 : ℕ) : ℝ) ≤ 9 * ((n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hsq_nat
  have hexp : C * (((2 * n + 1) ^ 2 : ℕ) : ℝ) * (k : ℝ) ≤ (9 * M) * ((n ^ 2 : ℕ) : ℝ) :=
    calc C * (((2 * n + 1) ^ 2 : ℕ) : ℝ) * (k : ℝ)
        = (C * (k : ℝ)) * (((2 * n + 1) ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ M * (((2 * n + 1) ^ 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ M * (9 * ((n ^ 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsq_real hM0
      _ = (9 * M) * ((n ^ 2 : ℕ) : ℝ) := by ring
  have hpow_eq : A ^ (n ^ 2) = (2 : ℝ) ^ ((9 * M) * ((n ^ 2 : ℕ) : ℝ)) := by
    calc A ^ (n ^ 2)
        = ((2 : ℝ) ^ (9 * M)) ^ ((n ^ 2 : ℕ) : ℝ) := (rpow_natCast A (n ^ 2)).symm
      _ = (2 : ℝ) ^ ((9 * M) * ((n ^ 2 : ℕ) : ℝ)) :=
          (rpow_mul zero_le_two (9 * M) ((n ^ 2 : ℕ) : ℝ)).symm
  have hden_le : (2 : ℝ) ^ (C * (((2 * n + 1) ^ 2 : ℕ) : ℝ) * (k : ℝ)) ≤ A ^ (n ^ 2) := by
    rw [hpow_eq]
    exact rpow_le_rpow_of_exponent_le one_le_two hexp
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (rpow_pos_of_pos zero_lt_two _) hden_le

private lemma exp_one_le_four : exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ exp (-1 / 2) := by
    linarith [add_one_le_exp (-1 / 2 : ℝ)]
  have hquarter : (1 / 4 : ℝ) ≤ exp (-1) := by
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ exp (-1 / 2) * exp (-1 / 2) := mul_self_le_mul_self (by norm_num) hhalf
      _ = exp (-1) := by rw [← exp_add]; norm_num
  have hprod : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  have hexp_pos : 0 < exp 1 := exp_pos 1
  nlinarith

private lemma isSuperPolynomial_of_two_pow_le {f : ℕ → ℕ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop, n ≤ f n) :
    IsSuperPolynomial (fun n : ℕ ↦ ((2 ^ f n : ℕ) : ℝ)) := by
  rw [isSuperPolynomial_iff_pow]
  intro k
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (isSuperPolynomial_iff_pow.mp
    isSuperPolynomial_two_pow k)
  filter_upwards [hle] with n hn
  have hpow : (2 : ℝ) ^ n ≤ ((2 ^ f n : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hn
  rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n),
    abs_of_nonneg (Nat.cast_nonneg (2 ^ f n))]
  exact div_le_div_of_nonneg_right hpow (by positivity)

private lemma le_four_pow_of_log_le {n m : ℕ} (hn1 : 1 ≤ n) (hlog : log (n : ℝ) ≤ (m : ℝ)) :
    n ≤ 4 ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hreal : (n : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
    calc (n : ℝ) = exp (log (n : ℝ)) := (exp_log hn_pos).symm
      _ ≤ exp (m : ℝ) := exp_le_exp.mpr hlog
      _ = (exp 1) ^ m := by rw [← exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (exp_nonneg 1) exp_one_le_four m
      _ = ((4 ^ m : ℕ) : ℝ) := by norm_cast
  exact_mod_cast hreal

/-- Explicit `ℕ → ℕ` witness `q m = 2 ^ (4 ^ m)` inhabiting the hypothesis
`IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ))`. -/
theorem isSuperPolynomial_two_pow_four_pow_log_floor :
    IsSuperPolynomial
      (fun n : ℕ ↦ (((fun m : ℕ ↦ 2 ^ (4 ^ m)) (⌊log (n : ℝ)⌋₊ + 1) : ℕ) : ℝ)) := by
  refine isSuperPolynomial_of_two_pow_le ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  refine le_four_pow_of_log_le hn1 ?_
  push_cast
  exact (Nat.lt_floor_add_one (log (n : ℝ))).le

/-- Explicit `ℕ → ℕ` witness `q m = 2 ^ (4 ^ (m ^ 2))` inhabiting the hypothesis
`IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) : ℝ))`. -/
theorem isSuperPolynomial_two_pow_four_pow_sq_sqrt_log_floor :
    IsSuperPolynomial
      (fun n : ℕ ↦ (((fun m : ℕ ↦ 2 ^ (4 ^ (m ^ 2))) (⌊sqrt (log (n : ℝ))⌋₊ + 1) : ℕ) : ℝ)) := by
  refine isSuperPolynomial_of_two_pow_le ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hlog_nn : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn1)
  refine le_four_pow_of_log_le hn1 ?_
  have hsqrt_le : sqrt (log (n : ℝ)) ≤ ((⌊sqrt (log (n : ℝ))⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one (sqrt (log (n : ℝ)))).le
  calc log (n : ℝ) = (sqrt (log (n : ℝ))) ^ 2 := (sq_sqrt hlog_nn).symm
    _ ≤ ((⌊sqrt (log (n : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (sqrt_nonneg _) hsqrt_le 2
    _ = (((⌊sqrt (log (n : ℝ))⌋₊ + 1) ^ 2 : ℕ) : ℝ) := by push_cast; rfl

end SuperPolynomialComparison

/-! ### 2. Pigeonhole Subsequence Extraction, Ramsey Sandwich, and Classical Comparison -/

section SubsequenceAndComparison

private lemma exists_infinite_fiber_of_lt {u : ℕ → ℕ} :
    ∀ {B N₀ : ℕ}, (∀ m ≥ N₀, u m < B) → ∃ r < B, ∀ M : ℕ, ∃ m ≥ M, u m = r
  | 0, N₀, hB => absurd (hB N₀ le_rfl) (Nat.not_lt_zero _)
  | B + 1, N₀, hB => by
    by_cases htop : ∀ M : ℕ, ∃ m ≥ M, u m = B
    · exact ⟨B, Nat.lt_succ_self B, htop⟩
    · push Not at htop
      obtain ⟨M₁, hM₁⟩ := htop
      have hB' : ∀ m ≥ max N₀ M₁, u m < B := fun m hm ↦ by
        have hlt : u m < B + 1 := hB m ((le_max_left N₀ M₁).trans hm)
        have hne : u m ≠ B := hM₁ m ((le_max_right N₀ M₁).trans hm)
        omega
      obtain ⟨r, hrB, hfreq⟩ := exists_infinite_fiber_of_lt hB'
      exact ⟨r, Nat.lt_succ_of_lt hrB, hfreq⟩

/-- **General pigeonhole subsequence extraction and two-sided Ramsey sandwich.** If `g q : ℕ → ℕ`
satisfy `1 ≤ g n` eventually, `2 ≤ q n` eventually, and
`Filter.limsup (fun n : ℕ ↦ (oppositeRamsey (g n) (q n) : ℝ≥0∞)) Filter.atTop < ⊤`, then there
exist an integer `r : ℕ` with `2 ≤ r` (hence `1 ≤ r`) and a strictly increasing sequence
`n : ℕ → ℕ` of positive integers along which `oppositeRamsey (g (n i)) (q (n i)) = r` and
`symmetricMulticolorRamsey (g (n i)) r ≤ q (n i) < symmetricMulticolorRamsey (g (n i)) (r + 1)`. -/
theorem exists_strictMono_oppositeRamsey_eq_of_limsup_lt_top {g q : ℕ → ℕ}
    (hg : ∀ᶠ n in Filter.atTop, 1 ≤ g n) (hq : ∀ᶠ n in Filter.atTop, 2 ≤ q n)
    (hlim : Filter.limsup (fun n : ℕ ↦ (oppositeRamsey (g n) (q n) : ℝ≥0∞)) Filter.atTop < ⊤) :
    ∃ (r : ℕ) (n : ℕ → ℕ),
      2 ≤ r ∧ 1 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
        (∀ i : ℕ, oppositeRamsey (g (n i)) (q (n i)) = r) ∧
        (∀ i : ℕ, symmetricMulticolorRamsey (g (n i)) r ≤ q (n i)) ∧
        (∀ i : ℕ, q (n i) < symmetricMulticolorRamsey (g (n i)) (r + 1)) ∧
        (∀ i : ℕ, q (n i) ≤ symmetricMulticolorRamsey (g (n i)) (r + 1)) := by
  let L : ℝ≥0∞ := Filter.limsup (fun n : ℕ ↦ (oppositeRamsey (g n) (q n) : ℝ≥0∞)) Filter.atTop
  let B : ℕ := ⌊L.toReal⌋₊ + 1
  have hLB : L < (B : ℝ≥0∞) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hlim.ne).symm
      _ < ENNReal.ofReal (B : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by
            dsimp only [B]; push_cast; exact Nat.lt_floor_add_one L.toReal)
      _ = (B : ℝ≥0∞) := ENNReal.ofReal_natCast B
  have huB_enn : ∀ᶠ m in Filter.atTop, (oppositeRamsey (g m) (q m) : ℝ≥0∞) < (B : ℝ≥0∞) :=
    Filter.eventually_lt_of_limsup_lt hLB
  have huB : ∀ᶠ m in Filter.atTop, oppositeRamsey (g m) (q m) < B := by
    filter_upwards [huB_enn] with m hm
    exact Nat.cast_lt.mp hm
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hg.and (hq.and huB))
  obtain ⟨r, _, hfreq⟩ := exists_infinite_fiber_of_lt (N₀ := N₀) fun m hm ↦ (hN₀ m hm).2.2
  have hex : ∀ M : ℕ, ∃ m : ℕ, max M (max N₀ 1) ≤ m ∧ oppositeRamsey (g m) (q m) = r :=
    fun M ↦ hfreq (max M (max N₀ 1))
  let seq : ℕ → ℕ :=
    Nat.rec (Classical.choose (hex 1)) fun _ prev ↦ Classical.choose (hex (prev + 1))
  have hseq_base : ∀ i : ℕ, max N₀ 1 ≤ seq i ∧ oppositeRamsey (g (seq i)) (q (seq i)) = r := by
    intro i
    cases i with
    | zero =>
      have h0 := Classical.choose_spec (hex 1)
      exact ⟨(le_max_right 1 (max N₀ 1)).trans h0.1, h0.2⟩
    | succ j =>
      have hj := Classical.choose_spec (hex (seq j + 1))
      exact ⟨(le_max_right (seq j + 1) (max N₀ 1)).trans hj.1, hj.2⟩
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun i ↦ by
      have hi := (Classical.choose_spec (hex (seq i + 1))).1
      have hle : seq i + 1 ≤ seq (i + 1) := (le_max_left (seq i + 1) (max N₀ 1)).trans hi
      omega
  have hseq_N₀ : ∀ i : ℕ, N₀ ≤ seq i := fun i ↦ (le_max_left N₀ 1).trans (hseq_base i).1
  have hseq_pos : ∀ i : ℕ, 1 ≤ seq i := fun i ↦ (le_max_right N₀ 1).trans (hseq_base i).1
  have hg_seq : ∀ i : ℕ, 1 ≤ g (seq i) := fun i ↦ (hN₀ (seq i) (hseq_N₀ i)).1
  have hq_seq : ∀ i : ℕ, 2 ≤ q (seq i) := fun i ↦ (hN₀ (seq i) (hseq_N₀ i)).2.1
  have hr2 : 2 ≤ r := by
    rw [← (hseq_base 0).2]
    exact two_le_oppositeRamsey (hg_seq 0) (hq_seq 0)
  refine ⟨r, seq, hr2, by omega, hseq_mono, hseq_pos, fun i ↦ (hseq_base i).2,
    fun i ↦ symmetricMulticolorRamsey_le_of_oppositeRamsey_eq (hg_seq i) (hseq_base i).2,
    fun i ↦ lt_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq (hg_seq i) (hseq_base i).2,
    fun i ↦ le_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq (hg_seq i) (hseq_base i).2⟩

/-- **Subsequence extraction, Ramsey sandwich, and classical bounds for `(2 * n + 1) ^ 2` colors.**
If `q : ℕ → ℕ` satisfies `IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ))` and
`Filter.limsup (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) (q n) : ℝ≥0∞)) Filter.atTop < ⊤`,
then `q` dominates every exponential `A ^ m` (`0 < A`) and there exist `r ≥ 2` and a strictly
increasing sequence `n : ℕ → ℕ` of positive integers along which `q (n i)` sandwiches the
classical Ramsey numbers between `(2 : ℝ) ^ ((2 * n i + 1) ^ 2 * (r + 1) / 9)` and
`((2 * n i + 1) ^ 2) ^ ((2 * n i + 1) ^ 2 * r)`. -/
theorem exists_strictMono_oppositeRamsey_sq_odd_eq_and_sandwich {q : ℕ → ℕ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)))
    (hlim :
      Filter.limsup (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) (q n) : ℝ≥0∞))
        Filter.atTop < ⊤) :
    (∀ A : ℝ, 0 < A →
      Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal ((q m : ℝ) / A ^ m)) Filter.atTop = ⊤) ∧
      ∃ (r : ℕ) (n : ℕ → ℕ),
        2 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
          ∀ i : ℕ,
            oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r ∧
              symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) ∧
              q (n i) < symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
              q (n i) ≤ symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
              (2 : ℝ) ^ ((((2 * n i + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / 9) <
                (symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) : ℝ) ∧
              (symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r : ℝ) ≤
                ((((2 * n i + 1) ^ 2) ^ ((2 * n i + 1) ^ 2 * r) : ℕ) : ℝ) := by
  refine ⟨fun A hA ↦
    liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor
      (fun m ↦ Nat.cast_nonneg (q m)) hq hA, ?_⟩
  have hg1 : ∀ᶠ m in Filter.atTop, 1 ≤ (2 * m + 1) ^ 2 :=
    Filter.Eventually.of_forall fun m ↦ Nat.one_le_pow 2 (2 * m + 1) (by omega)
  have hq2 : ∀ᶠ m in Filter.atTop, 2 ≤ q m :=
    (tendsto_nat_atTop_of_isSuperPolynomial_log_floor hq).eventually_ge_atTop 2
  obtain ⟨r, n, hr2, hr1, hn_mono, hn_pos, hopp, hle_r, hlt_succ, hle_succ⟩ :=
    exists_strictMono_oppositeRamsey_eq_of_limsup_lt_top hg1 hq2 hlim
  refine ⟨r, n, hr2, hn_mono, hn_pos, fun i ↦ ?_⟩
  have hg2 : 2 ≤ (2 * n i + 1) ^ 2 := by nlinarith [hn_pos i]
  exact ⟨hopp i, hle_r i, hlt_succ i, hle_succ i,
    (symmetricMulticolorRamsey_sq_odd_rpow_bounds (hn_pos i) (by omega : 3 ≤ r + 1)).1,
    by exact_mod_cast symmetricMulticolorRamsey_le_pow hg2 hr1⟩

/-- **Quadratic-exponential Ramsey lower bound beating classical exponential bounds.** If
`q : ℕ → ℕ` satisfies
`IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) : ℝ))` and
`Filter.limsup (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) (q n) : ℝ≥0∞)) Filter.atTop < ⊤`,
then there exist `r ≥ 2` and a strictly increasing sequence `n : ℕ → ℕ` of positive integers such
that `oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r`,
`symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) <
  symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)` for every `i : ℕ`, and for every `C : ℝ`,
`symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)` grows faster than
`(2 : ℝ) ^ (C * (2 * n i + 1) ^ 2 * (r + 1))` as `i → ∞`. -/
theorem exists_strictMono_ramsey_gt_two_rpow_of_sqrt_log_floor {q : ℕ → ℕ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1) : ℝ)))
    (hlim :
      Filter.limsup (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) (q n) : ℝ≥0∞))
        Filter.atTop < ⊤) :
    ∃ (r : ℕ) (n : ℕ → ℕ),
      2 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
        (∀ i : ℕ,
          oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r ∧
            symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) ∧
            q (n i) < symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
            q (n i) ≤ symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)) ∧
        ∀ C : ℝ,
          Filter.liminf
            (fun i : ℕ ↦
              ENNReal.ofReal
                ((symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) : ℝ) /
                  (2 : ℝ) ^ (C * (((2 * n i + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))))
            Filter.atTop = ⊤ := by
  have hg1 : ∀ᶠ m in Filter.atTop, 1 ≤ (2 * m + 1) ^ 2 :=
    Filter.Eventually.of_forall fun m ↦ Nat.one_le_pow 2 (2 * m + 1) (by omega)
  have hq2 : ∀ᶠ m in Filter.atTop, 2 ≤ q m :=
    (tendsto_nat_atTop_of_isSuperPolynomial_sqrt_log_floor hq).eventually_ge_atTop 2
  obtain ⟨r, n, hr2, _, hn_mono, hn_pos, hopp, hle_r, hlt_succ, hle_succ⟩ :=
    exists_strictMono_oppositeRamsey_eq_of_limsup_lt_top hg1 hq2 hlim
  refine ⟨r, n, hr2, hn_mono, hn_pos,
    fun i ↦ ⟨hopp i, hle_r i, hlt_succ i, hle_succ i⟩, fun C ↦ ?_⟩
  rw [liminf_ofReal_eq_top_iff_tendsto_atTop]
  have hbase : Filter.Tendsto
      (fun m : ℕ ↦
        (q m : ℝ) / (2 : ℝ) ^ (C * (((2 * m + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)))
      Filter.atTop Filter.atTop :=
    liminf_ofReal_eq_top_iff_tendsto_atTop.mp
      (liminf_div_two_rpow_sq_odd_eq_top_of_isSuperPolynomial_sqrt_log_floor hq C (r + 1))
  refine Filter.tendsto_atTop_mono (fun i ↦ ?_) (hbase.comp hn_mono.tendsto_atTop)
  simp only [Function.comp_apply]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_succ i)
    (Real.rpow_nonneg zero_le_two _)

end SubsequenceAndComparison

end Papers.arxiv_2104_02358

end
