module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.BesselKSlit
public import Papers.arxiv_2111_09623.BesselSums

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sharp Real-Axis Exponential Decay Comparison for `besselSum*Hol`

This module proves in Lean with standard axioms Paris's sharp large-$x$ exponential decay
comparison along the positive real axis (`main.tex` Section 3, line 354):

1. `exists_norm_besselSumMinusHol_le_ofReal_exp` and
   `exists_norm_besselSumPlusHol_le_ofReal_exp`:
   $\|T_{\mu,\mathrm{hol}}(x; \lambda)\| \le C x^{-\mu} e^{-\pi x}$ and
   $\|\hat{T}_{\mu,\mathrm{hol}}(x; \lambda)\| \le C x^{-\mu} e^{-2\pi x}$ for $x \ge 1$ and all
   $\mu, \lambda \in \mathbb{R}$.
2. `exists_norm_besselSumMinusHol_le_one_sub_two_mul_exp` and
   `exists_norm_besselSumPlusHol_le_one_sub_two_mul_exp`:
   the $O(x^{1 - 2\mu} e^{-\pi x})$ and $O(x^{1 - 2\mu} e^{-2\pi x})$ bounds stated in
   `main.tex` line 354 when $\mu \le 1$.
3. `isLittleO_besselSumPlusHol_besselSumMinusScale_ofReal`:
   $\hat{T}_{\mu,\mathrm{hol}}(x; \lambda) = o(x^{-\mu} e^{-\pi x})$ as $x \to +\infty$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 3 (line 354).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Asymptotics
open scoped Topology Real

namespace Papers.arxiv_2111_09623

private lemma exists_norm_besselSumHol_le_ofReal_exp_aux (μ lam : ℝ) (d : ℕ) (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖(Real.Gamma (1 - μ) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
          (x : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∑' k : ℕ,
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (besselKSlit (1 / 2 - μ)
                  (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
                    Complex.I * (lam : ℂ) * (x : ℂ)) /
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
                  Complex.I * (lam : ℂ) * (x : ℂ)) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
            Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (besselKSlit (1 / 2 - μ)
                  (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) -
                    Complex.I * (lam : ℂ) * (x : ℂ)) /
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) -
                  Complex.I * (lam : ℂ) * (x : ℂ)) ^ ((1 / 2 - μ : ℝ) : ℂ)))‖ ≤
        C * x ^ (-μ) * Real.exp (-((d : ℝ) * Real.pi * x)) := by
  let p : ℝ := max 0 (μ - 1 / 2)
  have hp0 : 0 ≤ p := le_max_left _ _
  let C₁ : ℝ := 2 * Real.pi + |lam|
  have hC₁ : 0 < C₁ := by positivity
  let B₁ : ℝ := max 1 (C₁ ^ p)
  let K₀ : ℝ := Real.sqrt 2 * Real.exp ((1 / 2 - μ) ^ 2 / 2)
  let P₀ : ℝ := ‖(Real.Gamma (1 - μ) : ℂ) /
    ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ))‖
  have hseries_sum :
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-(2 * Real.pi) * (k : ℝ))) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p Real.pi Real.pi_pos
    have ht_nat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p *
        Real.exp (-Real.pi * ((k : ℝ) + 1))) atTop (𝓝 0) :=
      ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_nat.eventually (eventually_le_nhds zero_lt_one))
    rw [← summable_nat_add_iff N]
    have hgeom :
        Summable (fun k : ℕ ↦ Real.exp (2 * Real.pi) * (Real.exp (-Real.pi)) ^ (k + N)) :=
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))).comp_injective
        (add_left_injective N)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    have hexp : Real.exp (-(2 * Real.pi) * ((k + N : ℕ) : ℝ)) =
        Real.exp (2 * Real.pi) * Real.exp (-Real.pi * (((k + N : ℕ) : ℝ) + 1)) *
          Real.exp (-Real.pi * (((k + N : ℕ) : ℝ) + 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 := hN (k + N) (Nat.le_add_left N k)
    have h2 : Real.exp (-Real.pi * (((k + N : ℕ) : ℝ) + 1)) ≤
        Real.exp (-Real.pi * ((k + N : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) (k + N)])
    calc (((k + N : ℕ) : ℝ) + 1) ^ p * Real.exp (-(2 * Real.pi) * ((k + N : ℕ) : ℝ))
        = (Real.exp (2 * Real.pi) * ((((k + N : ℕ) : ℝ) + 1) ^ p *
            Real.exp (-Real.pi * (((k + N : ℕ) : ℝ) + 1)))) *
            Real.exp (-Real.pi * (((k + N : ℕ) : ℝ) + 1)) := by rw [hexp]; ring
      _ ≤ (Real.exp (2 * Real.pi) * 1) * Real.exp (-Real.pi * ((k + N : ℕ) : ℝ)) := by gcongr
      _ = Real.exp (2 * Real.pi) * (Real.exp (-Real.pi)) ^ (k + N) := by
          rw [mul_one, ← Real.exp_nat_mul]; congr 2; ring
  let S_const : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ p * Real.exp (-(2 * Real.pi) * (k : ℝ))
  have hS_pos : 0 < S_const :=
    hseries_sum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  let C : ℝ := max 1 (2 * P₀ * K₀ * B₁ * S_const)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  let br_bd : ℕ → ℝ := fun k ↦
    K₀ * B₁ * x ^ (μ - 1) * Real.exp (-((d : ℝ) * Real.pi * x)) *
      (((k : ℝ) + 1) ^ p * Real.exp (-(2 * Real.pi) * (k : ℝ)))
  have hbr_sum : Summable br_bd :=
    hseries_sum.mul_left (K₀ * B₁ * x ^ (μ - 1) * Real.exp (-((d : ℝ) * Real.pi * x)))
  have hsingle : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℕ),
      ‖besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
            (s : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ)) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
          (s : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ)) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤ br_bd k := by
    intro s hs k
    let c : ℂ := ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) + (s : ℂ) * Complex.I * (lam : ℂ)
    let X : ℂ := c * (x : ℂ)
    have hX_eq : X = ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
        (s : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ) := by
      dsimp [X, c]; ring
    rw [← hX_eq]
    have hX_re : X.re = ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by
      dsimp [X, c]; simp [Complex.mul_re]
    have hkd1 : (1 : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * k + d)
    have hX_re_gt : 1 ≤ X.re := by
      rw [hX_re]
      calc (1 : ℝ) ≤ 1 * Real.pi * 1 := by linarith [Real.pi_gt_three]
        _ ≤ ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by gcongr
    have hX_re_pos : 0 < X.re := by linarith
    have hc_re : c.re = ((2 * k + d : ℕ) : ℝ) * Real.pi := by dsimp [c]; simp
    have hc_ge1 : 1 ≤ ‖c‖ := by
      calc (1 : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
        _ = c.re := hc_re.symm
        _ ≤ ‖c‖ := Complex.re_le_norm c
    have hc_le : ‖c‖ ≤ C₁ * ((k : ℝ) + 1) := by
      have h1 : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ)‖ = ((2 * k + d : ℕ) : ℝ) * Real.pi := by
        have hc' : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) =
            ((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
        rw [hc', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖(s : ℂ) * Complex.I * (lam : ℂ)‖ = |lam| := by
        rcases hs with rfl | rfl <;> simp
      have htri : ‖c‖ ≤ ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| := by
        dsimp [c]; exact (norm_add_le _ _).trans_eq (by rw [h1, h2])
      have h3 : ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| ≤ C₁ * ((k : ℝ) + 1) := by
        have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
        dsimp [C₁]; push_cast; nlinarith [Real.pi_pos, abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
      exact htri.trans h3
    have hnorm_X : ‖X‖ = ‖c‖ * x := by
      dsimp [X]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hK := (Complex.norm_besselK_le (1 / 2 - μ) X).trans
      (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp (1 / 2 - μ) hX_re_pos)
    have hsqrt : Real.sqrt (2 * Real.pi / X.re) ≤ Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) := by
      rw [hX_re]
      have hdiv : 2 * Real.pi / (((2 * k + d : ℕ) : ℝ) * Real.pi * x) ≤ 2 * x⁻¹ := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        calc 2 * Real.pi / (((2 * k + d : ℕ) : ℝ) * Real.pi * x)
            = 2 / (((2 * k + d : ℕ) : ℝ) * x) := by field_simp [hpi_ne]
          _ ≤ 2 / (1 * x) := by gcongr
          _ = 2 * x⁻¹ := by rw [one_mul, div_eq_mul_inv]
      calc Real.sqrt (2 * Real.pi / (((2 * k + d : ℕ) : ℝ) * Real.pi * x))
          ≤ Real.sqrt (2 * x⁻¹) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt 2 * Real.sqrt (x⁻¹) := Real.sqrt_mul zero_le_two x⁻¹
        _ = Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow hx0.le,
              ← Real.rpow_neg hx0.le]
    have hexp : Real.exp (-X.re + (1 / 2 - μ) ^ 2 / (2 * X.re)) ≤
        Real.exp ((1 / 2 - μ) ^ 2 / 2) *
          (Real.exp (-((d : ℝ) * Real.pi * x)) * Real.exp (-(2 * Real.pi) * (k : ℝ))) := by
      have hdiv : (1 / 2 - μ) ^ 2 / (2 * X.re) ≤ (1 / 2 - μ) ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith)
      have hre_lb : (d : ℝ) * Real.pi * x + (2 * Real.pi) * (k : ℝ) ≤ X.re := by
        rw [hX_re, show ((2 * k + d : ℕ) : ℝ) * Real.pi * x =
            (d : ℝ) * Real.pi * x + (2 * Real.pi * x) * (k : ℝ) by push_cast; ring]
        have h2pik : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
        have h1 : (2 * Real.pi) * (k : ℝ) ≤ (2 * Real.pi * x) * (k : ℝ) := by
          nlinarith [hx]
        linarith
      calc Real.exp (-X.re + (1 / 2 - μ) ^ 2 / (2 * X.re))
          ≤ Real.exp ((1 / 2 - μ) ^ 2 / 2 - ((d : ℝ) * Real.pi * x + (2 * Real.pi) * (k : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp ((1 / 2 - μ) ^ 2 / 2) *
              (Real.exp (-((d : ℝ) * Real.pi * x)) * Real.exp (-(2 * Real.pi) * (k : ℝ))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hc_pow : ‖c‖ ^ (μ - 1 / 2) ≤ B₁ * ((k : ℝ) + 1) ^ p := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hc_ge1 (le_max_right _ _ : μ - 1 / 2 ≤ p)
      have h2 := Real.rpow_le_rpow (by positivity) hc_le hp0
      rw [Real.mul_rpow hC₁.le (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C₁ ^ p))
        (by positivity : 0 ≤ ((k : ℝ) + 1) ^ p)
      exact h1.trans (h2.trans h3)
    have hX_pow : ‖X ^ ((1 / 2 - μ : ℝ) : ℂ)‖⁻¹ = ‖c‖ ^ (μ - 1 / 2) * x ^ (μ - 1 / 2) := by
      rw [Complex.norm_cpow_real, hnorm_X, Real.mul_rpow (by positivity) hx0.le, mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hx0.le,
        show -(1 / 2 - μ) = μ - 1 / 2 by ring]
    rw [norm_div, besselKSlit_eq_besselK (1 / 2 - μ) hX_re_pos, div_eq_mul_inv, hX_pow]
    have hx_comb : x ^ (-(1 / 2 : ℝ)) * x ^ (μ - 1 / 2) = x ^ (μ - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc ‖Complex.besselK (1 / 2 - μ) X‖ * (‖c‖ ^ (μ - 1 / 2) * x ^ (μ - 1 / 2))
        ≤ ((Real.sqrt 2 * x ^ (-(1 / 2 : ℝ))) *
            (Real.exp ((1 / 2 - μ) ^ 2 / 2) *
              (Real.exp (-((d : ℝ) * Real.pi * x)) * Real.exp (-(2 * Real.pi) * (k : ℝ))))) *
            ((B₁ * ((k : ℝ) + 1) ^ p) * x ^ (μ - 1 / 2)) := by
          gcongr
          exact hK.trans (mul_le_mul hsqrt hexp (Real.exp_pos _).le (by positivity))
      _ = K₀ * B₁ * (x ^ (-(1 / 2 : ℝ)) * x ^ (μ - 1 / 2)) *
            Real.exp (-((d : ℝ) * Real.pi * x)) *
            (((k : ℝ) + 1) ^ p * Real.exp (-(2 * Real.pi) * (k : ℝ))) := by
          dsimp [K₀]; ring
      _ = br_bd k := by rw [hx_comb]
  let term : ℕ → ℂ := fun k ↦
    Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)) ^
          ((1 / 2 - μ : ℝ) : ℂ)) -
    Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)) ^
          ((1 / 2 - μ : ℝ) : ℂ))
  have hterm_bd : ∀ k : ℕ, ‖term k‖ ≤ 2 * br_bd k := fun k ↦ by
    have h1 := hsingle 1 (Or.inl rfl) k
    have h2 := hsingle (-1) (Or.inr rfl) k
    have h1' : ‖besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)) ^
          ((1 / 2 - μ : ℝ) : ℂ)‖ ≤ br_bd k := by
      simpa using h1
    have h2' : ‖besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)) ^
          ((1 / 2 - μ : ℝ) : ℂ)‖ ≤ br_bd k := by
      simpa [sub_eq_add_neg] using h2
    have hp1 : ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
      simp [Complex.norm_exp]
    have hp2 : ‖Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
      simp [Complex.norm_exp]
    have hsub := norm_sub_le
      (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ)
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)) ^
            ((1 / 2 - μ : ℝ) : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ)
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)) ^
            ((1 / 2 - μ : ℝ) : ℂ)))
    rw [norm_mul, hp1, one_mul, norm_mul, hp2, one_mul] at hsub
    dsimp only [term]
    linarith
  have hsum_norm : Summable (fun k : ℕ ↦ ‖term k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (hbr_sum.mul_left 2)
  have htsum_bd : ‖∑' k : ℕ, term k‖ ≤
      2 * K₀ * B₁ * S_const * x ^ (μ - 1) * Real.exp (-((d : ℝ) * Real.pi * x)) := by
    calc ‖∑' k : ℕ, term k‖
        ≤ ∑' k : ℕ, ‖term k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, 2 * br_bd k := hsum_norm.tsum_le_tsum hterm_bd (hbr_sum.mul_left 2)
      _ = 2 * K₀ * B₁ * S_const * x ^ (μ - 1) * Real.exp (-((d : ℝ) * Real.pi * x)) := by
          dsimp [br_bd, S_const]; rw [tsum_mul_left, tsum_mul_left]; ring
  have hnorm_xpow : ‖(x : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ)‖ = x ^ (1 - 2 * μ) := by
    rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hx_final : x ^ (1 - 2 * μ) * x ^ (μ - 1) = x ^ (-μ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  change ‖(Real.Gamma (1 - μ) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
      (x : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ) * ∑' k : ℕ, term k‖ ≤
    C * x ^ (-μ) * Real.exp (-((d : ℝ) * Real.pi * x))
  rw [norm_mul, norm_mul, hnorm_xpow]
  calc P₀ * x ^ (1 - 2 * μ) * ‖∑' k : ℕ, term k‖
      ≤ P₀ * x ^ (1 - 2 * μ) *
          (2 * K₀ * B₁ * S_const * x ^ (μ - 1) * Real.exp (-((d : ℝ) * Real.pi * x))) := by gcongr
    _ = (2 * P₀ * K₀ * B₁ * S_const) * (x ^ (1 - 2 * μ) * x ^ (μ - 1)) *
          Real.exp (-((d : ℝ) * Real.pi * x)) := by ring
    _ = (2 * P₀ * K₀ * B₁ * S_const) * x ^ (-μ) * Real.exp (-((d : ℝ) * Real.pi * x)) := by
          rw [hx_final]
    _ ≤ C * x ^ (-μ) * Real.exp (-((d : ℝ) * Real.pi * x)) := by
          gcongr
          exact le_max_right _ _

/-- Sharp large-$x$ exponential decay (`main.tex` line 354) of `besselSumMinusHol` along
positive reals: $\|T_{\mu,\mathrm{hol}}(x; \lambda)\| \le C x^{-\mu} e^{-\pi x}$ for all
$x \ge 1$ (and all $\mu, \lambda \in \mathbb{R}$). -/
theorem exists_norm_besselSumMinusHol_le_ofReal_exp (μ lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖besselSumMinusHol μ (x : ℂ) lam‖ ≤ C * x ^ (-μ) * Real.exp (-Real.pi * x) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_besselSumHol_le_ofReal_exp_aux μ lam 1 le_rfl (by omega)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa [besselSumMinusHol_def, besselSumMinusHolTerm_def, besselArgMinusPlus_def,
    besselArgMinusMinus_def] using hbd x hx

/-- Sharp large-$x$ exponential decay (`main.tex` line 354) of `besselSumPlusHol` along
positive reals: $\|\hat{T}_{\mu,\mathrm{hol}}(x; \lambda)\| \le C x^{-\mu} e^{-2\pi x}$ for
all $x \ge 1$ (and all $\mu, \lambda \in \mathbb{R}$). -/
theorem exists_norm_besselSumPlusHol_le_ofReal_exp (μ lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖besselSumPlusHol μ (x : ℂ) lam‖ ≤ C * x ^ (-μ) * Real.exp (-2 * Real.pi * x) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_besselSumHol_le_ofReal_exp_aux μ lam 2 (by omega) le_rfl
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 := hbd x hx
  simp only [Nat.cast_ofNat] at h1
  simpa [besselSumPlusHol_def, besselSumPlusHolTerm_def, besselArgPlusPlus_def,
    besselArgPlusMinus_def, neg_mul, mul_assoc] using h1

/-- When $\mu \le 1$ (covering $0 \le \mu < 1$), `besselSumMinusHol` satisfies Paris's
$O(x^{1 - 2\mu} e^{-\pi x})$ bound (`main.tex` Section 3, line 354). -/
theorem exists_norm_besselSumMinusHol_le_one_sub_two_mul_exp {μ : ℝ} (hμ : μ ≤ 1) (lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖besselSumMinusHol μ (x : ℂ) lam‖ ≤ C * x ^ (1 - 2 * μ) * Real.exp (-Real.pi * x) := by
  obtain ⟨C, hC, hev⟩ := exists_norm_besselSumMinusHol_le_ofReal_exp μ lam
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hpow : x ^ (-μ) ≤ x ^ (1 - 2 * μ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  calc ‖besselSumMinusHol μ (x : ℂ) lam‖ ≤ C * x ^ (-μ) * Real.exp (-Real.pi * x) := hx
    _ ≤ C * x ^ (1 - 2 * μ) * Real.exp (-Real.pi * x) := by gcongr

/-- When $\mu \le 1$ (covering $0 \le \mu < 1$), `besselSumPlusHol` satisfies Paris's
$O(x^{1 - 2\mu} e^{-2\pi x})$ bound (`main.tex` Section 3, line 354). -/
theorem exists_norm_besselSumPlusHol_le_one_sub_two_mul_exp {μ : ℝ} (hμ : μ ≤ 1) (lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖besselSumPlusHol μ (x : ℂ) lam‖ ≤ C * x ^ (1 - 2 * μ) * Real.exp (-2 * Real.pi * x) := by
  obtain ⟨C, hC, hev⟩ := exists_norm_besselSumPlusHol_le_ofReal_exp μ lam
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hpow : x ^ (-μ) ≤ x ^ (1 - 2 * μ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  calc ‖besselSumPlusHol μ (x : ℂ) lam‖ ≤ C * x ^ (-μ) * Real.exp (-2 * Real.pi * x) := hx
    _ ≤ C * x ^ (1 - 2 * μ) * Real.exp (-2 * Real.pi * x) := by gcongr

/-- Relative smallness of $\hat{T}_{\mu,\mathrm{hol}}$ compared to the alternating Bessel-sum
scale $x^{-\mu} e^{-\pi x}$ (`main.tex` Section 3, line 354):
`besselSumPlusHol μ x lam = o(x^{-μ} e^{-\pi x})` as $x \to +\infty$ (and hence also
`o(x^{1 - 2\mu} e^{-\pi x})` for $\mu \le 1$). -/
theorem isLittleO_besselSumPlusHol_besselSumMinusScale_ofReal (μ lam : ℝ) :
    (fun x : ℝ ↦ besselSumPlusHol μ (x : ℂ) lam) =o[atTop]
      (fun x : ℝ ↦ x ^ (-μ) * Real.exp (-Real.pi * x)) := by
  obtain ⟨C, hC, hev⟩ := exists_norm_besselSumPlusHol_le_ofReal_exp μ lam
  have hbig : (fun x : ℝ ↦ besselSumPlusHol μ (x : ℂ) lam) =O[atTop]
      (fun x : ℝ ↦ x ^ (-μ) * Real.exp (-2 * Real.pi * x)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hnn : 0 ≤ x ^ (-μ) * Real.exp (-2 * Real.pi * x) := by positivity
    rw [Real.norm_of_nonneg hnn, ← mul_assoc]
    exact hx
  have hsmall : (fun x : ℝ ↦ x ^ (-μ) * Real.exp (-2 * Real.pi * x)) =o[atTop]
      (fun x : ℝ ↦ x ^ (-μ) * Real.exp (-Real.pi * x)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-Real.pi * x)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) tendsto_id)
    filter_upwards [hexp.eventually (eventually_le_nhds hc), eventually_ge_atTop (1 : ℝ)] with
      x hx_exp hx1
    have hx_pos : 0 < x := by linarith
    have hsplit : Real.exp (-2 * Real.pi * x) =
        Real.exp (-Real.pi * x) * Real.exp (-Real.pi * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (-μ) * Real.exp (-2 * Real.pi * x)),
      Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (-μ) * Real.exp (-Real.pi * x)), hsplit]
    calc x ^ (-μ) * (Real.exp (-Real.pi * x) * Real.exp (-Real.pi * x))
        = Real.exp (-Real.pi * x) * (x ^ (-μ) * Real.exp (-Real.pi * x)) := by ring
      _ ≤ c * (x ^ (-μ) * Real.exp (-Real.pi * x)) := by gcongr
  exact hbig.trans_isLittleO hsmall

end Papers.arxiv_2111_09623

end
