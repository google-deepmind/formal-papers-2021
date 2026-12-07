module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.HahnValuation
public import Papers.arxiv_2108_12933.OneVariableDefs

import Papers.arxiv_2108_12933.OneVariableWLUDOrder

/-!
# Analyticity of One-Variable $\mathrm{WLUD}^\infty$ Functions

This module formalizes the one-variable analyticity theorem and power-series differentiation theory
from Section 3 of Khodr Shamseddine, *"On the analyticity of $\mathrm{WLUD}^\infty$ functions of
one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field"* (`arXiv:2108.12933v2`), proved under standard Lean axioms,
together with a concrete non-polynomial witness on the canonical real-closed Hahn field
`Lex (HahnSeries ℚ ℝ)`:

1. **Ultrametric power-series convergence & term-by-term differentiation**: Over a complete
   non-Archimedean ordered field `𝒩` with Archimedean skeleton group, the root-test valuation bound
   `limsup (-λ(c_j) / j) < λ(u)` implies `λ(c_j u^j) → ⊤` and convergence of `∑ c_j u^j`
   (`Nonarchimedean.exists_hasSum_powerSeries_of_limsup_lt`), and any power series
   `f(x) = ∑ (a_l / l!) (x - x₀)^l` converging on `(x₀ - δ, x₀ + δ)` with
   `limsup (-λ(a_l) / l) < λ(δ)` is infinitely often ordered-differentiable with derivatives given
   by term-by-term differentiation (`Nonarchimedean.hasOrderedDerivAt_powerSeries_on_Ioo`,
   `Nonarchimedean.iterOrderedDeriv_powerSeries_on_Ioo`).
2. **Analyticity of one-variable $\mathrm{WLUD}^\infty$ functions**: If `f` is
   $\mathrm{WLUD}^\infty$ at `x₀ ∈ A` with `ε = 1` radii `δ_k > 0` satisfying
   `limsup (-λ(f^{(j)}(x₀)) / j) < ⊤` and `limsup λ(δ_k) < ⊤`, then there exists an open
   neighborhood `U ⊆ A` of `x₀` on which `f` is infinitely often ordered-differentiable and its
   Taylor series centered at any `x ∈ U` converges to `f(y)` at every `y ∈ U`
   (`Nonarchimedean.analytic_of_isWLUDInftyAt`).
3. **Intended-domain non-polynomial witness on `Lex (HahnSeries ℚ ℝ)`**: Simultaneous verification
   of all hypotheses and the analyticity conclusion for `f₀(x) = (1 - x)⁻¹` on `{x | |x| < 1 / 2}`
   with `δ_k = 1 / (k + 4)` and `f₀^{(j)}(0) = j! ≠ 0`
   (`Nonarchimedean.inv_one_sub_analytic_witness_lex_hahnSeries`).

## Main declarations

* `Nonarchimedean.exists_hasSum_powerSeries_of_limsup_lt`: ultrametric root-test power-series
  convergence in `𝒩`.
* `Nonarchimedean.hasOrderedDerivAt_powerSeries_on_Ioo`: first-order term-by-term ordered
  differentiation of a convergent power series on `(x₀ - δ, x₀ + δ)`.
* `Nonarchimedean.iterOrderedDeriv_powerSeries_on_Ioo`: infinite-order term-by-term ordered
  differentiation of a convergent power series on `(x₀ - δ, x₀ + δ)`.
* `Nonarchimedean.analytic_of_isWLUDInftyAt`: analyticity and arbitrary-center Taylor expansion of
  one-variable $\mathrm{WLUD}^\infty$ functions under derivative and radius valuation growth bounds.
* `Nonarchimedean.inv_one_sub_analytic_witness_lex_hahnSeries`: concrete non-polynomial witness for
  `f₀(x) = (1 - x)⁻¹` on `Lex (HahnSeries ℚ ℝ)`.

## Source correspondence

* Section 3, proof of `` (lines 290, 332–351, `` of
  `arXiv:2108.12933v2`): `Nonarchimedean.exists_hasSum_powerSeries_of_limsup_lt`,
  `Nonarchimedean.hasOrderedDerivAt_powerSeries_on_Ioo`,
  `Nonarchimedean.iterOrderedDeriv_powerSeries_on_Ioo`.
* Section 3, `` (lines 273–366 of `arXiv:2108.12933v2`):
  `Nonarchimedean.analytic_of_isWLUDInftyAt`,
  `Nonarchimedean.inv_one_sub_analytic_witness_lex_hahnSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2108_12933

open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass Nonarchimedean
open scoped _root_.Papers.arxiv_2108_12933.HahnSeries

namespace Nonarchimedean

/-! ### 1. Power-Series Convergence & Term-by-Term Differentiation -/

private lemma exists_real_pair_between {a b : EReal} (h : a < b) :
    ∃ r₁ r₂ : ℝ, a < (r₁ : EReal) ∧ r₁ < r₂ ∧ (r₂ : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ h).elim
    | coe y =>
      exact ⟨y - 2, y - 1, EReal.bot_lt_coe _, by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      exact ⟨0, 1, EReal.bot_lt_coe _, zero_lt_one, EReal.coe_lt_top _⟩
  | coe x =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot h).elim
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp h
      exact ⟨(2 * x + y) / 3, (x + 2 * y) / 3,
        EReal.coe_lt_coe_iff.mpr (by linarith), by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      exact ⟨x + 1, x + 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        by linarith, EReal.coe_lt_top _⟩
  | top => exact (not_top_lt h).elim

section ValuationHelpers

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

private lemma mem_Ioo_sub_add_iff {x x₀ δ : 𝒩} :
    x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) ↔ |x - x₀| < δ := by
  rw [Set.mem_Ioo, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma pow_sub_div_sub_deriv_eq {u h : 𝒩} (hh : h ≠ 0) (l : ℕ) :
    ((u + h) ^ l - u ^ l) / h - (l : 𝒩) * u ^ (l - 1) =
      h * ∑ r ∈ Finset.Ico 2 (l + 1), (l.choose r : 𝒩) * h ^ (r - 2) * u ^ (l - r) := by
  have hpoly : (u + h) ^ l - u ^ l - (l : 𝒩) * u ^ (l - 1) * h =
      h ^ 2 * ∑ r ∈ Finset.Ico 2 (l + 1), (l.choose r : 𝒩) * h ^ (r - 2) * u ^ (l - r) := by
    rcases lt_or_ge l 2 with hl | hl
    · interval_cases l
      · simp
      · simp
    · have hexp : (u + h) ^ l =
          ∑ r ∈ Finset.range (l + 1), h ^ r * u ^ (l - r) * (l.choose r : 𝒩) := by
        rw [add_comm u h, add_pow]
      rw [hexp, ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ l + 1)]
      have hhead : ∑ r ∈ Finset.range 2, h ^ r * u ^ (l - r) * (l.choose r : 𝒩) =
          u ^ l + (l : 𝒩) * u ^ (l - 1) * h := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
          pow_one, Nat.choose_one_right]
        ring
      have htail : ∑ r ∈ Finset.Ico 2 (l + 1), h ^ r * u ^ (l - r) * (l.choose r : 𝒩) =
          h ^ 2 * ∑ r ∈ Finset.Ico 2 (l + 1), (l.choose r : 𝒩) * h ^ (r - 2) * u ^ (l - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have h2r : 2 ≤ r := (Finset.mem_Ico.mp hr).1
        have hr_eq : h ^ r = h ^ 2 * h ^ (r - 2) := by
          conv_lhs => rw [← Nat.add_sub_of_le h2r, pow_add]
        rw [hr_eq]
        ring
      rw [hhead, htail]
      ring
  field_simp [hh]
  linarith [hpoly]

private lemma descFactorial_mul_div_factorial_eq (a : ℕ → 𝒩) (j m : ℕ) :
    ((j + m).descFactorial j : 𝒩) * (a (j + m) / ((j + m).factorial : 𝒩)) =
      a (j + m) / (m.factorial : 𝒩) := by
  have hm_ne : (m.factorial : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjm_ne : ((j + m).factorial : 𝒩) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m))
  have hnat : m.factorial * (j + m).descFactorial j = (j + m).factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right j m)
    rwa [Nat.add_sub_cancel_left] at h
  have hcast : (m.factorial : 𝒩) * ((j + m).descFactorial j : 𝒩) = ((j + m).factorial : 𝒩) := by
    exact_mod_cast hnat
  field_simp [hm_ne, hjm_ne]
  calc ((j + m).descFactorial j : 𝒩) * a (j + m) * (m.factorial : 𝒩)
      = a (j + m) * ((m.factorial : 𝒩) * ((j + m).descFactorial j : 𝒩)) := by ring
    _ = a (j + m) * ((j + m).factorial : 𝒩) := by rw [hcast]

private lemma choose_eq_descFactorial_div_factorial (j m : ℕ) :
    ((j + m).choose j : 𝒩) = ((j + m).descFactorial j : 𝒩) / (j.factorial : 𝒩) := by
  have hj_ne : (j.factorial : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hm_pos : 0 < m.factorial := Nat.factorial_pos m
  have hnat : (j + m).choose j * j.factorial = (j + m).descFactorial j := by
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j m)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 := Nat.factorial_mul_descFactorial (Nat.le_add_right j m)
    rw [Nat.add_sub_cancel_left] at h2
    calc m.factorial * ((j + m).choose j * j.factorial)
        = (j + m).choose j * j.factorial * m.factorial := by ring
      _ = (j + m).factorial := h1
      _ = m.factorial * (j + m).descFactorial j := h2.symm
  rw [eq_div_iff hj_ne]
  exact_mod_cast hnat

section WithHahnVal

variable [Archimedean (FiniteArchimedeanClass 𝒩)]

private lemma hahnVal_div_factorial (x : 𝒩) (l : ℕ) :
    hahnVal (x / (l.factorial : 𝒩)) = hahnVal x := by
  rw [hahnVal_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)), hahnVal_factorial, sub_zero]

private lemma coe_neg_mul_le_hahnVal_of_div_lt {x : 𝒩} {j : ℕ} {r : ℝ}
    (hj : 1 ≤ j) (hlt : -hahnVal x / (j : EReal) < (r : EReal)) :
    ((-(j : ℝ) * r : ℝ) : EReal) ≤ hahnVal x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨v, hv⟩ := exists_real_eq_hahnVal_of_ne_zero hx
    rw [← hv] at hlt ⊢
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hdiv : (-(v : EReal)) / (j : EReal) = ((-v / (j : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]
    rw [hdiv, EReal.coe_lt_coe_iff, div_lt_iff₀ hj_pos] at hlt
    rw [EReal.coe_le_coe_iff]
    linarith

private lemma limsup_neg_hahnVal_div_add_one_le (a : ℕ → 𝒩) :
    Filter.limsup (fun m : ℕ ↦ -hahnVal (a (m + 1)) / (m : EReal)) Filter.atTop ≤
      Filter.limsup (fun l : ℕ ↦ -hahnVal (a l) / (l : EReal)) Filter.atTop := by
  rw [Filter.limsup_le_iff]
  intro y hy
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂⟩ := exists_real_pair_between hy
  rcases le_or_gt r₂ 0 with hr₂_le | hr₂_pos
  · have hr₁_neg : r₁ < 0 := lt_of_lt_of_le hr₁₂ hr₂_le
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr₁)
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with m hm
    have hm1 : 1 ≤ m := le_of_max_le_right hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlt := hN₀ (m + 1) ((le_of_max_le_left hm).trans (Nat.le_succ m))
    rcases eq_or_ne (a (m + 1)) 0 with h0 | ha_ne
    · rw [h0, hahnVal_zero, EReal.neg_top,
        EReal.bot_div_of_pos_ne_top (by exact_mod_cast hm1)
          (by rw [← EReal.coe_natCast]; exact EReal.coe_ne_top _)]
      exact (EReal.bot_lt_coe r₂).trans hr₂
    · obtain ⟨v, hv⟩ := exists_real_eq_hahnVal_of_ne_zero ha_ne
      rw [← hv] at hlt ⊢
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hdiv₁ : (-(v : EReal)) / ((m + 1 : ℕ) : EReal) =
          ((-v / ((m + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]
      rw [hdiv₁, EReal.coe_lt_coe_iff, div_lt_iff₀ hm1_pos] at hlt
      have hdiv₂ : (-(v : EReal)) / (m : EReal) = ((-v / (m : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]
      have hreal_lt : -v / (m : ℝ) < r₂ := by
        rw [div_lt_iff₀ hm_pos]
        have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm_cast] at hlt
        have hmul_lt : r₁ * (m : ℝ) < r₂ * (m : ℝ) := mul_lt_mul_of_pos_right hr₁₂ hm_pos
        linarith
      exact (hdiv₂ ▸ EReal.coe_lt_coe_iff.mpr hreal_lt).trans hr₂
  · let s : ℝ := (max r₁ 0 + r₂) / 2
    have hmax_lt : max r₁ 0 < r₂ := max_lt hr₁₂ hr₂_pos
    have hr₁_lt_s : r₁ < s := by
      have hle : r₁ ≤ max r₁ 0 := le_max_left r₁ 0
      dsimp [s]; linarith
    have hs_lt_r₂ : s < r₂ := by dsimp [s]; linarith
    have hs_gt : Filter.limsup (fun l : ℕ ↦ -hahnVal (a l) / (l : EReal)) Filter.atTop <
        (s : EReal) := hr₁.trans (EReal.coe_lt_coe_iff.mpr hr₁_lt_s)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hs_gt)
    obtain ⟨N₁, hN₁⟩ := Archimedean.arch s (sub_pos.mpr hs_lt_r₂)
    filter_upwards [eventually_ge_atTop (max N₀ (N₁ + 1))] with m hm
    have hmN₁ : N₁ + 1 ≤ m := le_of_max_le_right hm
    have hm1 : 1 ≤ m := (Nat.succ_pos N₁).trans_le hmN₁
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlt := hN₀ (m + 1) ((le_of_max_le_left hm).trans (Nat.le_succ m))
    rcases eq_or_ne (a (m + 1)) 0 with h0 | ha_ne
    · rw [h0, hahnVal_zero, EReal.neg_top,
        EReal.bot_div_of_pos_ne_top (by exact_mod_cast hm1)
          (by rw [← EReal.coe_natCast]; exact EReal.coe_ne_top _)]
      exact (EReal.bot_lt_coe r₂).trans hr₂
    · obtain ⟨v, hv⟩ := exists_real_eq_hahnVal_of_ne_zero ha_ne
      rw [← hv] at hlt ⊢
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hdiv₁ : (-(v : EReal)) / ((m + 1 : ℕ) : EReal) =
          ((-v / ((m + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]
      rw [hdiv₁, EReal.coe_lt_coe_iff, div_lt_iff₀ hm1_pos] at hlt
      have hdiv₂ : (-(v : EReal)) / (m : EReal) = ((-v / (m : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]
      have hreal_lt : -v / (m : ℝ) < r₂ := by
        rw [div_lt_iff₀ hm_pos]
        have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm_cast] at hlt
        have hs_le : s < (m : ℝ) * (r₂ - s) := by
          have hN₁' : s ≤ (N₁ : ℝ) * (r₂ - s) := by simpa [nsmul_eq_mul] using hN₁
          have hN₁_lt_m : (N₁ : ℝ) < (m : ℝ) := by exact_mod_cast hmN₁
          exact hN₁'.trans_lt (mul_lt_mul_of_pos_right hN₁_lt_m (sub_pos.mpr hs_lt_r₂))
        linarith
      exact (hdiv₂ ▸ EReal.coe_lt_coe_iff.mpr hreal_lt).trans hr₂

end WithHahnVal

end ValuationHelpers

section CompletePowerSeries

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [UniformSpace 𝒩] [OrderTopology 𝒩] [IsUniformAddGroup 𝒩] [CompleteSpace 𝒩]

/-- Ultrametric root-test convergence for power series in `𝒩`: if
`limsup (-hahnVal (c j) / j) < hahnVal u`, then `hahnVal (c j * u ^ j) → ⊤` as `j → ∞` and the
power series `∑_{j=0}^∞ c j * u ^ j` converges unconditionally in `𝒩`. -/
theorem exists_hasSum_powerSeries_of_limsup_lt {c : ℕ → 𝒩} {u : 𝒩}
    (h : Filter.limsup (fun j : ℕ ↦ -hahnVal (c j) / (j : EReal)) Filter.atTop < hahnVal u) :
    Tendsto (fun j : ℕ ↦ hahnVal (c j * u ^ j)) atTop (𝓝 ⊤) ∧
      ∃ S : 𝒩, HasSum (fun j : ℕ ↦ c j * u ^ j) S := by
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂⟩ := exists_real_pair_between h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr₁)
  have htop : Tendsto (fun j : ℕ ↦ hahnVal (c j * u ^ j)) atTop (𝓝 ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro B
    obtain ⟨N₁, hN₁⟩ := Archimedean.arch (B + 1) (sub_pos.mpr hr₁₂)
    filter_upwards [eventually_ge_atTop (max N₀ (N₁ + 1))] with j hj
    have hjN₁ : N₁ + 1 ≤ j := le_of_max_le_right hj
    have hj1 : 1 ≤ j := (Nat.succ_pos N₁).trans_le hjN₁
    have hc_ge : Real.toEReal (-(j : ℝ) * r₁) ≤ hahnVal (c j) :=
      coe_neg_mul_le_hahnVal_of_div_lt hj1 (hN₀ j (le_of_max_le_left hj))
    have hu_ge : Real.toEReal ((j : ℝ) * r₂) ≤ hahnVal (u ^ j) := by
      rw [hahnVal_pow, EReal.coe_mul, EReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hr₂.le (by exact_mod_cast Nat.zero_le j)
    have hadd : Real.toEReal ((j : ℝ) * (r₂ - r₁)) ≤ hahnVal (c j * u ^ j) := by
      rw [hahnVal_mul, show (j : ℝ) * (r₂ - r₁) = -(j : ℝ) * r₁ + (j : ℝ) * r₂ by ring,
        EReal.coe_add]
      exact add_le_add hc_ge hu_ge
    have hB : Real.toEReal B < Real.toEReal ((j : ℝ) * (r₂ - r₁)) := by
      rw [EReal.coe_lt_coe_iff]
      have hN₁' : B + 1 ≤ (N₁ : ℝ) * (r₂ - r₁) := by simpa [nsmul_eq_mul] using hN₁
      have hle : (N₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_succ_le hjN₁
      calc B < B + 1 := lt_add_one B
        _ ≤ (N₁ : ℝ) * (r₂ - r₁) := hN₁'
        _ ≤ (j : ℝ) * (r₂ - r₁) := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hr₁₂).le
    exact hB.trans_le hadd
  obtain ⟨S, hS, -⟩ := exists_hasSum_of_tendsto_hahnVal_top htop
  exact ⟨htop, S, hS⟩

/-- First-order term-by-term ordered differentiation of a convergent power series on an open
interval `Set.Ioo (x₀ - δ) (x₀ + δ)` when `0 < δ` and `limsup (-hahnVal (a l) / l) < hahnVal δ`. -/
theorem hasOrderedDerivAt_powerSeries_on_Ioo {a : ℕ → 𝒩} {x₀ δ : 𝒩} {f : 𝒩 → 𝒩}
    (hδ : 0 < δ)
    (ha : Filter.limsup (fun l : ℕ ↦ -hahnVal (a l) / (l : EReal)) Filter.atTop < hahnVal δ)
    (hf : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      HasSum (fun l : ℕ ↦ a l / (l.factorial : 𝒩) * (x - x₀) ^ l) (f x))
    {x : 𝒩} (hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)) :
    ∃ S₁ : 𝒩,
      HasOrderedDerivAt f S₁ x ∧
      HasSum (fun m : ℕ ↦ a (m + 1) / (m.factorial : 𝒩) * (x - x₀) ^ m) S₁ := by
  let u : 𝒩 := x - x₀
  have hu_abs : |u| < δ := mem_Ioo_sub_add_iff.mp hx
  have hu_val : hahnVal δ ≤ hahnVal u :=
    hahnVal_le_of_abs_ge (hu_abs.le.trans_eq (abs_of_pos hδ).symm)
  have hshift_lt :
      Filter.limsup (fun m : ℕ ↦ -hahnVal (a (m + 1) / (m.factorial : 𝒩)) / (m : EReal))
        Filter.atTop < hahnVal u := by
    simp_rw [hahnVal_div_factorial]
    exact (limsup_neg_hahnVal_div_add_one_le a).trans_lt (ha.trans_le hu_val)
  obtain ⟨-, S₁, hS₁⟩ := exists_hasSum_powerSeries_of_limsup_lt hshift_lt
  refine ⟨S₁, ?_, hS₁⟩
  let c : ℕ → 𝒩 := fun l ↦ a l / (l.factorial : 𝒩)
  let g : ℕ → 𝒩 := fun l ↦ (l : 𝒩) * c l * u ^ (l - 1)
  have hg_sum : HasSum g S₁ := by
    have hg_shift : (fun m : ℕ ↦ g (m + 1)) =
        fun m : ℕ ↦ a (m + 1) / (m.factorial : 𝒩) * u ^ m := by
      ext m
      dsimp [g, c]
      have hdesc := descFactorial_mul_div_factorial_eq a 1 m
      rw [Nat.add_comm 1 m, Nat.descFactorial_one] at hdesc
      rw [hdesc]
    have hg0 : ∑ i ∈ Finset.range 1, g i = 0 := by simp [g]
    have hS₁' : HasSum (fun m : ℕ ↦ g (m + 1)) S₁ := hg_shift.symm ▸ hS₁
    have hfull := (hasSum_nat_add_iff 1).mp hS₁'
    rwa [hg0, add_zero] at hfull
  obtain ⟨v_δ, hv_δ⟩ := exists_real_eq_hahnVal_of_ne_zero hδ.ne'
  have ha_v : Filter.limsup (fun l : ℕ ↦ -hahnVal (a l) / (l : EReal)) Filter.atTop <
      (v_δ : EReal) := hv_δ ▸ ha
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂⟩ := exists_real_pair_between ha_v
  have hr₁_lt_v : r₁ < v_δ := hr₁₂.trans (EReal.coe_lt_coe_iff.mp hr₂)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr₁)
  let N : ℕ := max N₀ 2
  let R : 𝒩 → ℕ → 𝒩 := fun h l ↦
    c l * ∑ r ∈ Finset.Ico 2 (l + 1), (l.choose r : 𝒩) * h ^ (r - 2) * u ^ (l - r)
  let bFin : ℕ → ℝ := fun l ↦
    if a l = 0 then 0 else (hahnVal (a l)).toReal + ((l - 2 : ℕ) : ℝ) * v_δ
  let B₀ : ℝ :=
    (insert (-2 * v_δ) ((Finset.Ico 2 N).image bFin)).min' (Finset.insert_nonempty _ _)
  have hR_val : ∀ {h : 𝒩}, hahnVal δ ≤ hahnVal h → ∀ l : ℕ, (B₀ : EReal) ≤ hahnVal (R h l) := by
    intro h hh_val l
    rcases lt_or_ge l 2 with hl2 | hl2
    · have hemp : Finset.Ico 2 (l + 1) = ∅ :=
        Finset.Ico_eq_empty (by omega)
      dsimp [R]
      rw [hemp, Finset.sum_empty, mul_zero, hahnVal_zero]
      exact le_top
    · have hsum_ge : Real.toEReal (((l - 2 : ℕ) : ℝ) * v_δ) ≤
          hahnVal (∑ r ∈ Finset.Ico 2 (l + 1), (l.choose r : 𝒩) * h ^ (r - 2) * u ^ (l - r)) := by
        refine hahnVal_finset_sum_ge _ _ fun r hr ↦ ?_
        have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
        have hch_ne : l.choose r ≠ 0 := (Nat.choose_pos hrl).ne'
        rw [hahnVal_mul, hahnVal_mul, hahnVal_natCast_of_ne_zero hch_ne, zero_add,
          hahnVal_pow, hahnVal_pow]
        have hh_pow : Real.toEReal (((r - 2 : ℕ) : ℝ) * v_δ) ≤
            ((r - 2 : ℕ) : EReal) * hahnVal h := by
          rw [EReal.coe_mul, EReal.coe_natCast, hv_δ]
          exact mul_le_mul_of_nonneg_left hh_val (by exact_mod_cast Nat.zero_le _)
        have hu_pow : Real.toEReal (((l - r : ℕ) : ℝ) * v_δ) ≤
            ((l - r : ℕ) : EReal) * hahnVal u := by
          rw [EReal.coe_mul, EReal.coe_natCast, hv_δ]
          exact mul_le_mul_of_nonneg_left hu_val (by exact_mod_cast Nat.zero_le _)
        have hcomb : ((l - 2 : ℕ) : ℝ) * v_δ =
            ((r - 2 : ℕ) : ℝ) * v_δ + ((l - r : ℕ) : ℝ) * v_δ := by
          have h2r : 2 ≤ r := (Finset.mem_Ico.mp hr).1
          have hnat : l - 2 = (r - 2) + (l - r) := by omega
          rw [hnat, Nat.cast_add, add_mul]
        rw [hcomb, EReal.coe_add]
        exact add_le_add hh_pow hu_pow
      have hRl_ge :
          hahnVal (a l) + Real.toEReal (((l - 2 : ℕ) : ℝ) * v_δ) ≤ hahnVal (R h l) := by
        dsimp [R, c]
        rw [hahnVal_mul, hahnVal_div_factorial]
        exact add_le_add le_rfl hsum_ge
      rcases lt_or_ge l N with hlN | hlN
      · have hB₀_le : B₀ ≤ bFin l :=
          Finset.min'_le _ _
            (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem bFin (Finset.mem_Ico.mpr ⟨hl2, hlN⟩)))
        have hbFin_le : Real.toEReal (bFin l) ≤
            hahnVal (a l) + Real.toEReal (((l - 2 : ℕ) : ℝ) * v_δ) := by
          by_cases hal0 : a l = 0
          · have hb0 : bFin l = 0 := ite_eq_left hal0
            rw [hb0, hal0, hahnVal_zero, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
            exact le_top
          · have hb0 : bFin l = (hahnVal (a l)).toReal + ((l - 2 : ℕ) : ℝ) * v_δ :=
              ite_eq_right hal0
            rw [hb0, EReal.coe_add,
              EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hal0) (hahnVal_ne_bot _)]
        exact ((EReal.coe_le_coe_iff.mpr hB₀_le).trans hbFin_le).trans hRl_ge
      · have hB₀_le : B₀ ≤ -2 * v_δ :=
          Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        have hal_ge : Real.toEReal (-(l : ℝ) * r₁) ≤ hahnVal (a l) :=
          coe_neg_mul_le_hahnVal_of_div_lt (by omega) (hN₀ l ((le_max_left N₀ 2).trans hlN))
        have htail_ge : Real.toEReal (-2 * v_δ) ≤
            hahnVal (a l) + Real.toEReal (((l - 2 : ℕ) : ℝ) * v_δ) := by
          have hlin : -2 * v_δ ≤ -(l : ℝ) * r₁ + ((l - 2 : ℕ) : ℝ) * v_δ := by
            rw [Nat.cast_sub hl2, Nat.cast_ofNat]
            have hnn : 0 ≤ (l : ℝ) * (v_δ - r₁) :=
              mul_nonneg (Nat.cast_nonneg l) (sub_pos.mpr hr₁_lt_v).le
            linarith
          exact (EReal.coe_le_coe_iff.mpr hlin).trans
            (by rw [EReal.coe_add]; exact add_le_add hal_ge le_rfl)
        exact ((EReal.coe_le_coe_iff.mpr hB₀_le).trans htail_ge).trans hRl_ge
  rw [hasOrderedDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff,
    tendsto_zero_iff_tendsto_hahnVal_top, EReal.tendsto_nhds_top_iff_real]
  intro M
  have hr_x : 0 < δ - |u| := sub_pos.mpr hu_abs
  have hnhds_val : {y : 𝒩 | ((M - B₀ : ℝ) : EReal) < hahnVal (y - x)} ∈ 𝓝 x := by
    have hcont : ContinuousAt (fun y : 𝒩 ↦ y - x) x :=
      (continuous_id.sub continuous_const).continuousAt
    exact hcont.preimage_mem_nhds (by simpa only [sub_self] using hahnVal_gt_mem_nhds_zero (M - B₀))
  have hnhds_dist : {y : 𝒩 | |y - x| < δ - |u|} ∈ 𝓝 x :=
    (nhds_basis_abs_sub_lt x).mem_of_mem hr_x
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Filter.inter_mem hnhds_val hnhds_dist] with y ⟨hy_val, hy_dist⟩ hy_ne
  let h : 𝒩 := y - x
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hy_ne)
  have hy_U : y ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := by
    rw [mem_Ioo_sub_add_iff]
    have hsplit : y - x₀ = h + u := by dsimp [h, u]; ring
    rw [hsplit]
    have hy_dist' : |h| < δ - |u| := hy_dist
    calc |h + u| ≤ |h| + |u| := abs_add_le h u
      _ < (δ - |u|) + |u| := by linarith [hy_dist']
      _ = δ := sub_add_cancel δ |u|
  have hh_abs : |h| ≤ |δ| := by
    have hh_lt : |h| < δ := lt_of_lt_of_le hy_dist (sub_le_self δ (abs_nonneg u))
    exact hh_lt.le.trans_eq (abs_of_pos hδ).symm
  have hh_val : hahnVal δ ≤ hahnVal h := hahnVal_le_of_abs_ge hh_abs
  have hdiff_sum : HasSum (fun l : ℕ ↦ h * R h l) ((f y - f x) / h - S₁) := by
    have hcomb := (((hf y hy_U).sub (hf x hx)).mul_right h⁻¹).sub hg_sum
    rw [← div_eq_mul_inv] at hcomb
    refine hcomb.congr_fun fun l ↦ ?_
    have hyx₀ : y - x₀ = u + h := by dsimp [h, u]; ring
    have hquot : (c l * (y - x₀) ^ l - c l * u ^ l) * h⁻¹ - g l =
        c l * (((u + h) ^ l - u ^ l) / h - (l : 𝒩) * u ^ (l - 1)) := by
      dsimp [c, g]
      rw [hyx₀]
      field_simp [hh_ne]
    rw [hquot, pow_sub_div_sub_deriv_eq hh_ne l]
    dsimp [R]
    ring
  have hsum_bound : hahnVal h + (B₀ : EReal) ≤ hahnVal ((f y - f x) / h - S₁) :=
    hahnVal_hasSum_ge hdiff_sum fun l ↦ by
      rw [hahnVal_mul]
      exact add_le_add le_rfl (hR_val hh_val l)
  obtain ⟨vh, hvh⟩ := exists_real_eq_hahnVal_of_ne_zero hh_ne
  have hM_lt : (M : EReal) < hahnVal h + (B₀ : EReal) := by
    have hvh_gt : M - B₀ < vh := by
      have hy_val' : ((M - B₀ : ℝ) : EReal) < hahnVal h := hy_val
      rw [← hvh, EReal.coe_lt_coe_iff] at hy_val'
      exact hy_val'
    rw [← hvh, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  exact hM_lt.trans_le hsum_bound

/-- Infinite-order term-by-term ordered differentiation of a convergent power series on
`U = Set.Ioo (x₀ - δ) (x₀ + δ)`: when `0 < δ` and `limsup (-hahnVal (a l) / l) < hahnVal δ`, `f`
is infinitely often ordered-differentiable on `U` and every `j`-th iterated derivative
`iterOrderedDeriv j f x` (`x ∈ U`) is represented by the `j`-times term-by-term differentiated
power series. -/
theorem iterOrderedDeriv_powerSeries_on_Ioo {a : ℕ → 𝒩} {x₀ δ : 𝒩} {f : 𝒩 → 𝒩}
    (hδ : 0 < δ)
    (ha : Filter.limsup (fun l : ℕ ↦ -hahnVal (a l) / (l : EReal)) Filter.atTop < hahnVal δ)
    (hf : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      HasSum (fun l : ℕ ↦ a l / (l.factorial : 𝒩) * (x - x₀) ^ l) (f x)) :
    HasIterOrderedDerivInftyOn f (Set.Ioo (x₀ - δ) (x₀ + δ)) ∧
      ∀ j : ℕ, ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        HasSum (fun m : ℕ ↦
          ((j + m).descFactorial j : 𝒩) * (a (j + m) / ((j + m).factorial : 𝒩)) * (x - x₀) ^ m)
          (iterOrderedDeriv j f x) ∧
        HasSum (fun m : ℕ ↦ a (j + m) / (m.factorial : 𝒩) * (x - x₀) ^ m)
          (iterOrderedDeriv j f x) ∧
        Tendsto (fun L : ℕ ↦ ∑ l ∈ Finset.Icc j L,
          ((l.descFactorial j : 𝒩) * (a l / (l.factorial : 𝒩)) * (x - x₀) ^ (l - j)))
          atTop (𝓝 (iterOrderedDeriv j f x)) := by
  let U := Set.Ioo (x₀ - δ) (x₀ + δ)
  have hind : ∀ j : ℕ,
      HasIterOrderedDerivOn j f U ∧
      Filter.limsup (fun m : ℕ ↦ -hahnVal (a (j + m)) / (m : EReal)) Filter.atTop < hahnVal δ ∧
      ∀ x ∈ U, HasSum (fun m : ℕ ↦ a (j + m) / (m.factorial : 𝒩) * (x - x₀) ^ m)
        (iterOrderedDeriv j f x) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hasIterOrderedDerivOn_zero f U, ?_, fun x hx ↦ ?_⟩
      · simpa using ha
      · simpa using hf x hx
    | succ j ih =>
      obtain ⟨hdiff_j, hlim_j, hsum_j⟩ := ih
      have hstep : ∀ x ∈ U, IsOrderedDiffAt (iterOrderedDeriv j f) x ∧
          HasSum (fun m : ℕ ↦ a (j + 1 + m) / (m.factorial : 𝒩) * (x - x₀) ^ m)
            (iterOrderedDeriv (j + 1) f x) := by
        intro x hx
        obtain ⟨S₁, hderiv, hS₁⟩ :=
          hasOrderedDerivAt_powerSeries_on_Ioo (a := fun m ↦ a (j + m)) hδ hlim_j hsum_j hx
        have hS₁_eq : iterOrderedDeriv (j + 1) f x = S₁ := by
          rw [iterOrderedDeriv_succ]
          exact hderiv.orderedDeriv_eq
        refine ⟨hderiv.isOrderedDiffAt, ?_⟩
        rw [hS₁_eq]
        simpa only [Nat.add_assoc, Nat.add_comm 1] using hS₁
      have hlim_succ :
          Filter.limsup (fun m : ℕ ↦ -hahnVal (a (j + 1 + m)) / (m : EReal)) Filter.atTop <
            hahnVal δ := by
        have hle := limsup_neg_hahnVal_div_add_one_le (fun m ↦ a (j + m))
        have hfun : (fun m : ℕ ↦ -hahnVal (a (j + 1 + m)) / (m : EReal)) =
            fun m : ℕ ↦ -hahnVal (a (j + (m + 1))) / (m : EReal) := by
          ext m; rw [Nat.add_assoc, Nat.add_comm 1 m]
        rw [hfun]
        exact hle.trans_lt hlim_j
      exact ⟨hasIterOrderedDerivOn_succ_iff.mpr ⟨hdiff_j, fun x hx ↦ (hstep x hx).1⟩,
        hlim_succ, fun x hx ↦ (hstep x hx).2⟩
  refine ⟨(hasIterOrderedDerivInftyOn_def f U).mpr fun k ↦ (hind k).1, fun j x hx ↦ ?_⟩
  have hsum_simple := (hind j).2.2 x hx
  have hsum_desc : HasSum (fun m : ℕ ↦
      ((j + m).descFactorial j : 𝒩) * (a (j + m) / ((j + m).factorial : 𝒩)) * (x - x₀) ^ m)
      (iterOrderedDeriv j f x) := by
    refine hsum_simple.congr_fun fun m ↦ ?_
    rw [descFactorial_mul_div_factorial_eq]
  have htendsto : Tendsto (fun L : ℕ ↦ ∑ l ∈ Finset.Icc j L,
      ((l.descFactorial j : 𝒩) * (a l / (l.factorial : 𝒩)) * (x - x₀) ^ (l - j)))
      atTop (𝓝 (iterOrderedDeriv j f x)) := by
    let term : ℕ → 𝒩 := fun l ↦
      (l.descFactorial j : 𝒩) * (a l / (l.factorial : 𝒩)) * (x - x₀) ^ (l - j)
    have hinit : ∑ l ∈ Finset.range j, term l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hzero : l.descFactorial j = 0 := Nat.descFactorial_of_lt (Finset.mem_range.mp hl)
        simp [term, hzero]
    have hshift : HasSum (fun m : ℕ ↦ term (m + j)) (iterOrderedDeriv j f x) := by
      refine hsum_desc.congr_fun fun m ↦ ?_
      dsimp [term]
      rw [Nat.add_comm m j, Nat.add_sub_cancel_left]
    have hfull : HasSum term (iterOrderedDeriv j f x) := by
      have h1 := (hasSum_nat_add_iff j).mp hshift
      rwa [hinit, add_zero] at h1
    have hrange := hasSum_iff_tendsto_range_succ.mp hfull
    have hsum_eq : (fun L : ℕ ↦ ∑ l ∈ Finset.Icc j L, term l) =
        fun L : ℕ ↦ ∑ l ∈ Finset.range (L + 1), term l := by
      ext L
      by_cases hjL : j ≤ L + 1
      · rw [← Finset.sum_range_add_sum_Ico _ hjL, hinit, zero_add]
        rfl
      · have hemp : Finset.Icc j L = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, eq_comm]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlt : l < j := lt_of_lt_of_le (Finset.mem_range.mp hl) (by omega)
        simp [term, Nat.descFactorial_of_lt hlt]
    rwa [hsum_eq]
  exact ⟨hsum_desc, hsum_simple, htendsto⟩

/-! ### 2. Analyticity of One-Variable $\mathrm{WLUD}^\infty$ Functions -/

/-- Analyticity of one-variable $\mathrm{WLUD}^\infty$ functions: if `f : 𝒩 → 𝒩` satisfies
`IsWLUDOrderWithRadiusAt k f A x₀ 1 (δ k)` for every `k : ℕ` together with the valuation growth
bounds `limsup (-hahnVal (f^{(j)}(x₀)) / j) < ⊤` and `limsup (hahnVal (δ k)) < ⊤`, then there
exists an open neighborhood `U ⊆ A` of `x₀` on which `f` is infinitely often ordered-differentiable
and for all `x, y ∈ U`, the Taylor series of `f` centered at `x` converges to `f y`. -/
theorem analytic_of_isWLUDInftyAt {A : Set 𝒩} {x₀ : 𝒩} {f : 𝒩 → 𝒩} {δ : ℕ → 𝒩}
    (hδ : ∀ k : ℕ, IsWLUDOrderWithRadiusAt k f A x₀ 1 (δ k))
    (hf_limsup : Filter.limsup (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f x₀) / (j : EReal))
      Filter.atTop < ⊤)
    (hδ_limsup : Filter.limsup (fun k : ℕ ↦ hahnVal (δ k)) Filter.atTop < ⊤) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ A ∧ HasIterOrderedDerivInftyOn f U ∧
      ∀ x ∈ U, ∀ y ∈ U,
        HasSum (fun j : ℕ ↦ iterOrderedDeriv j f x / (j.factorial : 𝒩) * (y - x) ^ j) (f y) ∧
        Filter.Tendsto (fun k : ℕ ↦ taylorPoly k f x y) Filter.atTop (nhds (f y)) := by
  let lam₀ : EReal :=
    Filter.limsup (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f x₀) / (j : EReal)) Filter.atTop
  obtain ⟨t, -, ht_gt, -, -⟩ := exists_real_pair_between hδ_limsup
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ht_gt)
  have hB_lt_top : max (max lam₀ (t : EReal)) 0 < ⊤ :=
    max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hf_limsup, EReal.coe_lt_top t⟩, EReal.coe_lt_top 0⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_val⟩ := exists_pos_hahnVal_gt (𝒩 := 𝒩) hB_lt_top
  have hlam₀_lt : lam₀ < hahnVal δ₀ :=
    ((le_max_left lam₀ (t : EReal)).trans (le_max_left _ 0)).trans_lt hδ₀_val
  have ht_lt : (t : EReal) < hahnVal δ₀ :=
    ((le_max_right lam₀ (t : EReal)).trans (le_max_left _ 0)).trans_lt hδ₀_val
  have h0_lt : (0 : EReal) < hahnVal δ₀ := (le_max_right _ 0).trans_lt hδ₀_val
  let U : Set 𝒩 := Set.Ioo (x₀ - δ₀) (x₀ + δ₀)
  have hU_open : IsOpen U := isOpen_Ioo
  have hx₀U : x₀ ∈ U := mem_Ioo_sub_add_iff.mpr (by simpa using hδ₀_pos)
  have hδ₀_lt_δk : ∀ k ≥ N, δ₀ < δ k := by
    intro k hk
    obtain ⟨hδk_pos, -⟩ := (isWLUDOrderWithRadiusAt_def k f A x₀ 1 (δ k)).mp (hδ k)
    have hval_lt : hahnVal (δ k) < hahnVal δ₀ := (hN k hk).trans ht_lt
    have habs := abs_lt_abs_of_hahnVal_lt hval_lt
    rwa [abs_of_pos hδ₀_pos, abs_of_pos hδk_pos] at habs
  have hU_sub_Ioo : ∀ k ≥ N, U ⊆ Set.Ioo (x₀ - δ k) (x₀ + δ k) := fun k hk z hz ↦
    mem_Ioo_sub_add_iff.mpr ((mem_Ioo_sub_add_iff.mp hz).trans (hδ₀_lt_δk k hk))
  have hU_sub_A : U ⊆ A := by
    obtain ⟨-, ΩN, -, -, hΩNA, -, hsubN, -⟩ :=
      (isWLUDOrderWithRadiusAt_def N f A x₀ 1 (δ N)).mp (hδ N)
    exact (hU_sub_Ioo N le_rfl).trans (hsubN.trans hΩNA)
  have hcenter_x₀ : ∀ x ∈ U,
      HasSum (fun l : ℕ ↦ iterOrderedDeriv l f x₀ / (l.factorial : 𝒩) * (x - x₀) ^ l) (f x) := by
    intro x hx
    have hx_val : hahnVal δ₀ ≤ hahnVal (x - x₀) :=
      hahnVal_le_of_abs_ge ((mem_Ioo_sub_add_iff.mp hx).le.trans_eq (abs_of_pos hδ₀_pos).symm)
    have hpow_zero : Tendsto (fun k : ℕ ↦ |x - x₀| ^ k) atTop (𝓝 (0 : 𝒩)) :=
      tendsto_pow_zero_of_hahnVal_pos (h0_lt.trans_le (by simpa only [hahnVal_abs] using hx_val))
    have hrem_zero : Tendsto (fun k : ℕ ↦ f x - taylorPoly k f x₀ x) atTop (𝓝 (0 : 𝒩)) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_zero
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      obtain ⟨hδk_pos, -, -, -, -, -, -, hboundk⟩ :=
        (isWLUDOrderWithRadiusAt_def k f A x₀ 1 (δ k)).mp (hδ k)
      have hx₀_in : x₀ ∈ Set.Ioo (x₀ - δ k) (x₀ + δ k) :=
        mem_Ioo_sub_add_iff.mpr (by simpa using hδk_pos)
      simpa only [Function.comp_apply, one_mul] using hboundk x₀ hx₀_in x (hU_sub_Ioo k hk hx)
    have htaylor_tendsto : Tendsto (fun k : ℕ ↦ taylorPoly k f x₀ x) atTop (𝓝 (f x)) := by
      simpa only [sub_sub_cancel, sub_zero] using
        (tendsto_const_nhds (x := f x)).sub hrem_zero
    simp_rw [taylorPoly_def] at htaylor_tendsto
    exact hasSum_iff_tendsto_range_succ.mpr htaylor_tendsto
  obtain ⟨hdiff_infty, hderiv_series⟩ :=
    iterOrderedDeriv_powerSeries_on_Ioo hδ₀_pos hlam₀_lt hcenter_x₀
  refine ⟨U, hU_open, hx₀U, hU_sub_A, hdiff_infty, fun x hx y hy ↦ ?_⟩
  let c : ℕ → 𝒩 := fun l ↦ iterOrderedDeriv l f x₀ / (l.factorial : 𝒩)
  let Atri : ℕ → ℕ → 𝒩 := fun l j ↦
    c l * (l.choose j : 𝒩) * (y - x) ^ j * (x - x₀) ^ (l - j)
  have hx_val : hahnVal δ₀ ≤ hahnVal (x - x₀) :=
    hahnVal_le_of_abs_ge ((mem_Ioo_sub_add_iff.mp hx).le.trans_eq (abs_of_pos hδ₀_pos).symm)
  have hy_val : hahnVal δ₀ ≤ hahnVal (y - x₀) :=
    hahnVal_le_of_abs_ge ((mem_Ioo_sub_add_iff.mp hy).le.trans_eq (abs_of_pos hδ₀_pos).symm)
  have hyx_val : hahnVal δ₀ ≤ hahnVal (y - x) := by
    have hsplit : y - x = (y - x₀) - (x - x₀) := by ring
    rw [hsplit]
    exact (le_min hy_val hx_val).trans (min_hahnVal_le_hahnVal_sub _ _)
  obtain ⟨v_δ₀, hv_δ₀⟩ := exists_real_eq_hahnVal_of_ne_zero hδ₀_pos.ne'
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂⟩ :=
    exists_real_pair_between (show lam₀ < (v_δ₀ : EReal) from hv_δ₀ ▸ hlam₀_lt)
  have hr₁_lt_v : r₁ < v_δ₀ := hr₁₂.trans (EReal.coe_lt_coe_iff.mp hr₂)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr₁)
  have hAtri_unif : ∀ B : ℝ, ∃ M : ℕ, ∀ l ≥ M, ∀ j ≤ l, (B : EReal) < hahnVal (Atri l j) := by
    intro B
    obtain ⟨N₁, hN₁⟩ := Archimedean.arch (B + 1) (sub_pos.mpr hr₁_lt_v)
    refine ⟨max N₀ (N₁ + 1), fun l hl j hjl ↦ ?_⟩
    have hlN₁ : N₁ + 1 ≤ l := le_of_max_le_right hl
    have hl1 : 1 ≤ l := (Nat.succ_pos N₁).trans_le hlN₁
    have hc_ge : Real.toEReal (-(l : ℝ) * r₁) ≤ hahnVal (c l) := by
      dsimp [c]
      rw [hahnVal_div_factorial]
      exact coe_neg_mul_le_hahnVal_of_div_lt hl1 (hN₀ l (le_of_max_le_left hl))
    have hch_ne : l.choose j ≠ 0 := (Nat.choose_pos hjl).ne'
    have hpow_ge : Real.toEReal ((l : ℝ) * v_δ₀) ≤
        hahnVal ((y - x) ^ j * (x - x₀) ^ (l - j)) := by
      rw [hahnVal_mul, hahnVal_pow, hahnVal_pow]
      have h1 : Real.toEReal ((j : ℝ) * v_δ₀) ≤ (j : EReal) * hahnVal (y - x) := by
        rw [EReal.coe_mul, EReal.coe_natCast, hv_δ₀]
        exact mul_le_mul_of_nonneg_left hyx_val (by exact_mod_cast Nat.zero_le j)
      have h2 : Real.toEReal (((l - j : ℕ) : ℝ) * v_δ₀) ≤
          ((l - j : ℕ) : EReal) * hahnVal (x - x₀) := by
        rw [EReal.coe_mul, EReal.coe_natCast, hv_δ₀]
        exact mul_le_mul_of_nonneg_left hx_val (by exact_mod_cast Nat.zero_le _)
      have hcomb : (l : ℝ) * v_δ₀ = (j : ℝ) * v_δ₀ + ((l - j : ℕ) : ℝ) * v_δ₀ := by
        have hnat : l = j + (l - j) := (Nat.add_sub_of_le hjl).symm
        conv_lhs => rw [hnat]
        rw [Nat.cast_add, add_mul]
      rw [hcomb, EReal.coe_add]
      exact add_le_add h1 h2
    have hAtri_ge : Real.toEReal ((l : ℝ) * (v_δ₀ - r₁)) ≤ hahnVal (Atri l j) := by
      have hAtri_eq : Atri l j = c l * (l.choose j : 𝒩) * ((y - x) ^ j * (x - x₀) ^ (l - j)) := by
        dsimp [Atri]; ring
      rw [hAtri_eq, hahnVal_mul, hahnVal_mul,
        hahnVal_natCast_of_ne_zero hch_ne, add_zero,
        show (l : ℝ) * (v_δ₀ - r₁) = -(l : ℝ) * r₁ + (l : ℝ) * v_δ₀ by ring, EReal.coe_add]
      exact add_le_add hc_ge hpow_ge
    have hB_lt : Real.toEReal B < Real.toEReal ((l : ℝ) * (v_δ₀ - r₁)) := by
      rw [EReal.coe_lt_coe_iff]
      have hN₁' : B + 1 ≤ (N₁ : ℝ) * (v_δ₀ - r₁) := by simpa [nsmul_eq_mul] using hN₁
      have hle : (N₁ : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.le_of_succ_le hlN₁
      calc B < B + 1 := lt_add_one B
        _ ≤ (N₁ : ℝ) * (v_δ₀ - r₁) := hN₁'
        _ ≤ (l : ℝ) * (v_δ₀ - r₁) := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hr₁_lt_v).le
    exact hB_lt.trans_le hAtri_ge
  have hAtri_row_sum : HasSum (fun l : ℕ ↦ ∑ j ∈ Finset.range (l + 1), Atri l j) (f y) := by
    refine (hcenter_x₀ y hy).congr_fun fun l ↦ ?_
    have hexp : (y - x₀) ^ l =
        ∑ j ∈ Finset.range (l + 1), (y - x) ^ j * (x - x₀) ^ (l - j) * (l.choose j : 𝒩) := by
      rw [show y - x₀ = (y - x) + (x - x₀) by ring, add_pow]
    dsimp [Atri, c]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  obtain ⟨rowSum, hcol_sum, -, hrowSum_fy, -⟩ :=
    tendsto_triangular_double_sum hAtri_unif hAtri_row_sum
  have hrowSum_eq : ∀ j : ℕ,
      rowSum j = iterOrderedDeriv j f x / (j.factorial : 𝒩) * (y - x) ^ j := by
    intro j
    have hderiv_j := (hderiv_series j x hx).1
    have hscaled := hderiv_j.mul_right ((y - x) ^ j / (j.factorial : 𝒩))
    have hcongr : HasSum (fun m : ℕ ↦ Atri (j + m) j)
        (iterOrderedDeriv j f x * ((y - x) ^ j / (j.factorial : 𝒩))) := by
      refine hscaled.congr_fun fun m ↦ ?_
      dsimp [Atri, c]
      rw [choose_eq_descFactorial_div_factorial, Nat.add_sub_cancel_left]
      ring
    rw [(hcol_sum j).unique hcongr]
    ring
  have hhasSum_xy :
      HasSum (fun j : ℕ ↦ iterOrderedDeriv j f x / (j.factorial : 𝒩) * (y - x) ^ j) (f y) :=
    hrowSum_fy.congr_fun fun j ↦ (hrowSum_eq j).symm
  have htendsto_xy : Tendsto (fun k : ℕ ↦ taylorPoly k f x y) atTop (𝓝 (f y)) := by
    simp_rw [taylorPoly_def]
    exact hasSum_iff_tendsto_range_succ.mp hhasSum_xy
  exact ⟨hhasSum_xy, htendsto_xy⟩

/-! ### 3. Concrete Non-Polynomial Witness on `Lex (HahnSeries ℚ ℝ)` -/

/-- Concrete intended-domain non-vacuity witness on the canonical real-closed Hahn field
`𝒩₀ = Lex (HahnSeries ℚ ℝ)`: the non-polynomial rational function `f₀(x) = (1 - x)⁻¹` on
`A₀ = {x | |x| < 1 / 2}` is `WLUD^∞` on `A₀`, has infinitely many non-vanishing derivatives
`f₀^{(j)}(0) = j! ≠ 0`, satisfies `IsWLUDOrderWithRadiusAt k f₀ A₀ 0 1 (1 / (k + 4))` for all
`k : ℕ` with vanishing derivative and radius valuation growth `limsup`s, and admits a convergent
Taylor expansion around every point in an open neighborhood `U ⊆ A₀` of `0`. -/
theorem inv_one_sub_analytic_witness_lex_hahnSeries :
    let 𝒩₀ := Lex (HahnSeries ℚ ℝ)
    let A₀ : Set 𝒩₀ := {x | |x| < 1 / 2}
    let f₀ : 𝒩₀ → 𝒩₀ := fun x ↦ (1 - x)⁻¹
    let δ₀ : ℕ → 𝒩₀ := fun k ↦ 1 / ((k + 4 : ℕ) : 𝒩₀)
    (IsOpen A₀ ∧ (0 : 𝒩₀) ∈ A₀ ∧ IsWLUDInftyOn f₀ A₀) ∧
      (∀ j : ℕ, iterOrderedDeriv j f₀ 0 = (j.factorial : 𝒩₀) ∧ iterOrderedDeriv j f₀ 0 ≠ 0) ∧
      (∀ k : ℕ, IsWLUDOrderWithRadiusAt k f₀ A₀ 0 1 (δ₀ k)) ∧
      (Filter.limsup (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f₀ 0) / (j : EReal))
        Filter.atTop = 0 ∧
        Filter.limsup (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f₀ 0) / (j : EReal))
          Filter.atTop < ⊤) ∧
      (Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop = 0 ∧
        Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop < ⊤) ∧
      (∃ U, IsOpen U ∧ (0 : 𝒩₀) ∈ U ∧ U ⊆ A₀ ∧
        ∀ x ∈ U, ∀ y ∈ U,
          HasSum (fun j : ℕ ↦ iterOrderedDeriv j f₀ x / (j.factorial : 𝒩₀) * (y - x) ^ j)
            (f₀ y)) := by
  intro 𝒩₀ A₀ f₀ δ₀
  have hA₀_open : IsOpen A₀ := isOpen_lt continuous_abs continuous_const
  have h0_mem : (0 : 𝒩₀) ∈ A₀ := by
    change |(0 : 𝒩₀)| < 1 / 2
    rw [abs_zero]
    exact one_half_pos
  have hwlud : IsWLUDInftyOn f₀ A₀ := isWLUDInftyOn_inv_one_sub
  have hderiv : ∀ j : ℕ,
      iterOrderedDeriv j f₀ 0 = (j.factorial : 𝒩₀) ∧ iterOrderedDeriv j f₀ 0 ≠ 0 := by
    intro j
    have heq : iterOrderedDeriv j f₀ 0 = (j.factorial : 𝒩₀) := by
      have h := iterOrderedDeriv_inv_one_sub j (zero_ne_one : (0 : 𝒩₀) ≠ 1)
      simpa [f₀] using h
    exact ⟨heq, heq ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)⟩
  have hrad : ∀ k : ℕ, IsWLUDOrderWithRadiusAt k f₀ A₀ 0 1 (δ₀ k) :=
    isWLUDOrderWithRadiusAt_inv_one_sub_zero
  have hf_lim_eq :
      Filter.limsup (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f₀ 0) / (j : EReal))
        Filter.atTop = 0 := by
    have hconst :
        (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f₀ 0) / (j : EReal)) = fun _ ↦ (0 : EReal) := by
      ext j
      rw [(hderiv j).1, hahnVal_factorial, neg_zero, EReal.zero_div]
    rw [hconst, Filter.limsup_const]
  have hf_lim_lt :
      Filter.limsup (fun j : ℕ ↦ -hahnVal (iterOrderedDeriv j f₀ 0) / (j : EReal))
        Filter.atTop < ⊤ :=
    hf_lim_eq ▸ EReal.coe_lt_top 0
  have hδ_lim_eq : Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop = 0 := by
    have hconst : (fun k : ℕ ↦ hahnVal (δ₀ k)) = fun _ ↦ (0 : EReal) := by
      ext k
      have hk4 : k + 4 ≠ 0 := by omega
      dsimp [δ₀]
      rw [hahnVal_div (Nat.cast_ne_zero.mpr hk4), hahnVal_one, hahnVal_natCast_of_ne_zero hk4,
        sub_zero]
    rw [hconst, Filter.limsup_const]
  have hδ_lim_lt : Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop < ⊤ :=
    hδ_lim_eq ▸ EReal.coe_lt_top 0
  obtain ⟨U, hU_open, h0U, hUA₀, -, hanalytic⟩ :=
    analytic_of_isWLUDInftyAt hrad hf_lim_lt hδ_lim_lt
  exact ⟨⟨hA₀_open, h0_mem, hwlud⟩, hderiv, hrad, ⟨hf_lim_eq, hf_lim_lt⟩,
    ⟨hδ_lim_eq, hδ_lim_lt⟩, ⟨U, hU_open, h0U, hUA₀, fun x hx y hy ↦ (hanalytic x hx y hy).1⟩⟩

end CompletePowerSeries

end Nonarchimedean

end Papers.arxiv_2108_12933
