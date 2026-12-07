module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "A note on some infinite sums of
   Hurwitz zeta functions", arXiv:2104.00957, https://arxiv.org/abs/2104.00957. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00957.LaplaceIntegrals

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Closed-Form Evaluations of Hurwitz Zeta Function Sums

This module formalizes in Lean with standard Lean axioms Section 2 of R. B. Paris, *"A note on
some infinite sums of Hurwitz zeta functions"*, arXiv:2104.00957v2, establishing closed-form
evaluations for the Marichal–Zenaidi sum $\kappa(s)$, its alternating counterpart
$\tilde{\kappa}(s)$, and their shifted generalizations with parameter $\alpha$
($\mathrm{Re}(\alpha) > 0$).

## Main declarations

- `Papers.arxiv_2104_00957.kappa`, `Papers.arxiv_2104_00957.kappa_eq_integral`,
  `Papers.arxiv_2104_00957.kappa_eq_riemannZeta_sub_one`:
  $\kappa(s) = \sum_{k=1}^{\infty} \zeta(s, k) = \zeta(s - 1)$ for $\mathrm{Re}(s) > 2$.
- `Papers.arxiv_2104_00957.kappaTilde`, `Papers.arxiv_2104_00957.tendsto_sum_range_kappaTilde`,
  `Papers.arxiv_2104_00957.kappaTilde_integral_eq`,
  `Papers.arxiv_2104_00957.kappaTilde_eq_one_sub_two_cpow_mul_riemannZeta`:
  $\tilde{\kappa}(s) = \sum_{k=1}^{\infty} (-1)^{k-1} \zeta(s, k) = (1 - 2^{-s}) \zeta(s)$,
  convergent conditionally via partial sums for $\mathrm{Re}(s) > 1$ and unconditionally
  summable for $\mathrm{Re}(s) > 2$ (where `kappaTilde s` agrees with its partial-sum limit).
- `Papers.arxiv_2104_00957.summable_hurwitzZeta_add_nat`,
  `Papers.arxiv_2104_00957.hasSum_hurwitzZeta_add_nat`,
  `Papers.arxiv_2104_00957.tsum_hurwitzZeta_add_nat`: shifted sum
  $\sum_{k=0}^{\infty} \zeta(s, k + \alpha) = \zeta(s - 1, \alpha) + (1 - \alpha) \zeta(s,
  \alpha)$ for $\mathrm{Re}(s) > 2$ and $\mathrm{Re}(\alpha) > 0$.
- `Papers.arxiv_2104_00957.tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat`,
  `Papers.arxiv_2104_00957.tsum_neg_one_pow_mul_hurwitzZeta_add_nat`: alternating shifted sum
  $\sum_{k=0}^{N-1} (-1)^k \zeta(s, k + \alpha) \to 2^{-s} \zeta(s, \alpha / 2)$ for
  $\mathrm{Re}(s) > 1$ and $\mathrm{Re}(\alpha) > 0$, together with
  `hurwitzZeta_add_nat_alt_integral_eq` for the Laplace integral evaluation.

## Source correspondence

- Section 1 Eq. (1.4) (`\label{e10}`, `main.tex` line 94) & Section 2 Eq. (2.1) (`\label{e21}`,
  `main.tex` lines 112–122): `kappa`, `kappa_def`, `summable_hurwitzZeta_natCast_succ`,
  `kappa_eq_integral`, `kappa_eq_riemannZeta_sub_one`.
- Section 2 Eq. (2.2) (`\label{e22}`, `main.tex` lines 126–135): `kappaTilde`, `kappaTilde_def`,
  `tendsto_sum_range_kappaTilde`, `kappaTilde_integral_eq`,
  `kappaTilde_eq_one_sub_two_cpow_mul_riemannZeta`.
- Section 2 Eq. (2.3) (`\label{e23}`, `main.tex` lines 141–146):
  `summable_hurwitzZeta_add_nat`, `hasSum_hurwitzZeta_add_nat`, `tsum_hurwitzZeta_add_nat`.
- Section 2 Eq. (2.4) (`\label{e24}`, `main.tex` lines 150–157):
  `tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat`,
  `hurwitzZeta_add_nat_alt_integral_eq`, `tsum_neg_one_pow_mul_hurwitzZeta_add_nat`.
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2104_00957

/-! ### Shared summability and Fubini/Tonelli integral helpers -/

private lemma ne_neg_natCast_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) : α ≠ -(n : ℂ) :=
  fun hn ↦ by
    linarith [show α.re = -(n : ℝ) by simpa using congrArg Complex.re hn,
      Nat.cast_nonneg (α := ℝ) n]

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (z s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne s 0 with rfl | hs <;> simp [zero_cpow, *]
  · have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0,
      cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hr hz,
      Complex.ofReal_log hr.le, add_mul]

/-- Double-series summability of $\sum_{(n, k) \in \mathbb{N}^2} (n + k + c)^{-\sigma}$ for
$c > 0$ and $\sigma > 2$. -/
theorem summable_shift_rpow_prod {c σ : ℝ} (hc : 0 < c) (hσ : 2 < σ) :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-σ)) := by
  have hc' : 0 < c / 2 := half_pos hc
  have hbound : ∀ p : ℕ × ℕ, ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-σ) ≤
      ((p.1 : ℝ) + c / 2) ^ (-(σ / 2)) * ((p.2 : ℝ) + c / 2) ^ (-(σ / 2)) := fun p ↦ by
    have hp1 : 0 < (p.1 : ℝ) + c / 2 := by positivity
    have hp2 : 0 < (p.2 : ℝ) + c / 2 := by positivity
    have hpow1 : ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-(σ / 2)) ≤ ((p.1 : ℝ) + c / 2) ^ (-(σ / 2)) :=
      Real.rpow_le_rpow_of_nonpos hp1 (by linarith [Nat.cast_nonneg (α := ℝ) p.2]) (by linarith)
    have hpow2 : ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-(σ / 2)) ≤ ((p.2 : ℝ) + c / 2) ^ (-(σ / 2)) :=
      Real.rpow_le_rpow_of_nonpos hp2 (by linarith [Nat.cast_nonneg (α := ℝ) p.1]) (by linarith)
    calc ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-σ)
        = ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-(σ / 2) + -(σ / 2)) := by ring_nf
      _ = ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-(σ / 2)) *
            ((p.1 : ℝ) + (p.2 : ℝ) + c) ^ (-(σ / 2)) :=
          Real.rpow_add (by linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])
            _ _
      _ ≤ ((p.1 : ℝ) + c / 2) ^ (-(σ / 2)) * ((p.2 : ℝ) + c / 2) ^ (-(σ / 2)) :=
          mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg hp1.le _)
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) hbound
    ((summable_rpow_neg_shift hc' (by linarith)).mul_of_nonneg
      (summable_rpow_neg_shift hc' (by linarith))
      (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ Real.rpow_nonneg (by positivity) _))

private lemma hurwitzAddKernel_integrable_and_sum {s α : ℂ} (hs : 2 < s.re) (hα : 0 < α.re) :
    (∀ k : ℕ, Integrable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))))
      (volume.restrict (Ioi (0 : ℝ)))) ∧
    Summable (fun k : ℕ ↦ ∫ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖) := by
  have hs1 : 1 < s.re := by linarith
  refine ⟨fun k ↦ integrableOn_hurwitzKernel hs1
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) k]), ?_⟩
  let g : ℕ × ℕ → ℝ := fun p ↦ Real.Gamma s.re * ((p.1 : ℝ) + (p.2 : ℝ) + α.re) ^ (-s.re)
  have hg_prod : Summable g := (summable_shift_rpow_prod hα hs).mul_left _
  have hrow : ∀ k : ℕ, (∫ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖) = ∑' n : ℕ, g (k, n) := fun k ↦ by
    have hpos_k : 0 < (k : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcongr : EqOn (fun x : ℝ ↦ ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖)
        (fun x : ℝ ↦ ∑' n : ℕ, x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) + α.re) * x)))
        (Ioi (0 : ℝ)) := fun x hx ↦ by
      have hxpos : 0 < x := mem_Ioi.mp hx
      have hexp_pos : 0 < 1 - Real.exp (-x) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))
      dsimp only
      rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re, Complex.norm_exp,
        show (-((k : ℂ) + α) * (x : ℂ)).re = -(((k : ℝ) + α.re) * x) by simp; ring,
        show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
      have hm := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))).mul_left
        (x ^ (s.re - 1) * Real.exp (-(((k : ℝ) + α.re) * x)))
      rw [← div_eq_mul_inv] at hm
      exact (hm.congr_fun fun n ↦ by
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring).tsum_eq.symm
    have hF_int : ∀ n : ℕ, Integrable
        (fun x : ℝ ↦ x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) + α.re) * x)))
        (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)
    have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
        ‖x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) + α.re) * x))‖) := by
      have hterm : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ),
          ‖x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) + α.re) * x))‖) = g (k, n) := fun n ↦ by
        have hpos : 0 < (n : ℝ) + (k : ℝ) + α.re := by positivity
        have hnn : EqOn
            (fun x : ℝ ↦ ‖x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) + α.re) * x))‖)
            (fun x : ℝ ↦ x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + (k : ℝ) + α.re) * x)))
            (Ioi (0 : ℝ)) := fun x hx ↦
          Real.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_nonneg _))
        rw [setIntegral_congr_fun measurableSet_Ioi hnn,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hpos, one_div,
          Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, mul_comm]
        dsimp [g]; rw [add_comm (k : ℝ) (n : ℝ)]
      simp_rw [hterm]
      exact ((summable_prod_of_nonneg (fun p ↦ mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.rpow_nonneg (by positivity) _))).mp hg_prod).1 k
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm]
    exact tsum_congr fun n ↦ by
      have hpos : 0 < (n : ℝ) + (k : ℝ) + α.re := by positivity
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hpos, one_div,
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, mul_comm]
      dsimp [g]; rw [add_comm (k : ℝ) (n : ℝ)]
  simp_rw [hrow]
  exact ((summable_prod_of_nonneg (fun p ↦ mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.rpow_nonneg (by positivity) _))).mp hg_prod).2

private lemma hurwitzAddKernel_tsum_eq {s α : ℂ} {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))))
      ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ))) ^ 2) := by
  have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, neg_re, ofReal_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hm := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
    ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ))))
  rw [← div_eq_mul_inv, div_div, ← sq] at hm
  refine hm.congr_fun fun k ↦ ?_
  rw [div_mul_eq_mul_div, mul_assoc ((x : ℂ) ^ (s - 1)), ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 3; ring

/-! ### Non-alternating sums: Eqs. (2.1) and (2.3) -/

/-- Summability of $\sum_{k=0}^{\infty} \zeta(s, k + \alpha)$ for $\mathrm{Re}(s) > 2$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem summable_hurwitzZeta_add_nat {s α : ℂ} (hs : 2 < s.re) (hα : 0 < α.re) :
    Summable (fun k : ℕ ↦ hurwitzZeta s ((k : ℂ) + α)) := by
  obtain ⟨hF_int, hF_sum⟩ := hurwitzAddKernel_integrable_and_sum hs hα
  have hterm : ∀ k : ℕ, hurwitzZeta s ((k : ℂ) + α) = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) := fun k ↦
    hurwitzZeta_eq_integral (by linarith) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  simp_rw [hterm]
  exact (hasSum_integral_of_summable_integral_norm hF_int hF_sum).summable.mul_left _

/-- Evaluation of the shifted Hurwitz zeta sum
$\sum_{k=0}^{\infty} \zeta(s, k + \alpha) = \zeta(s - 1, \alpha) + (1 - \alpha)\zeta(s, \alpha)$
for $\mathrm{Re}(s) > 2$ and $\mathrm{Re}(\alpha) > 0$. -/
theorem hasSum_hurwitzZeta_add_nat {s α : ℂ} (hs : 2 < s.re) (hα : 0 < α.re) :
    HasSum (fun k : ℕ ↦ hurwitzZeta s ((k : ℂ) + α))
      (hurwitzZeta (s - 1) α + (1 - α) * hurwitzZeta s α) := by
  obtain ⟨hF_int, hF_sum⟩ := hurwitzAddKernel_integrable_and_sum hs hα
  let F : ℕ → ℝ → ℂ := fun k x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + α) * (x : ℂ)) /
    (1 - Complex.exp (-(x : ℂ)))
  have hint_tsum : HasSum (fun k : ℕ ↦ ∫ x in Ioi (0 : ℝ), F k x)
      (∫ x in Ioi (0 : ℝ), ∑' k : ℕ, F k x) :=
    hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpw : EqOn (fun x : ℝ ↦ ∑' k : ℕ, F k x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) ^ 2) (Ioi (0 : ℝ)) :=
    fun x hx ↦ (hurwitzAddKernel_tsum_eq hx).tsum_eq
  rw [setIntegral_congr_fun measurableSet_Ioi hpw] at hint_tsum
  let G : ℕ → ℝ → ℂ := fun n x ↦
    ((n : ℂ) + 1) * ((x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ)))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
    (integrableOn_cpow_mul_exp_neg_Ioi (by linarith)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul _
  have hG_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖G n x‖) := by
    have hterm : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ), ‖G n x‖) =
        Real.Gamma s.re * (((n : ℝ) + 1) * ((n : ℝ) + α.re) ^ (-s.re)) := fun n ↦ by
      have hpos : 0 < (n : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcongr : EqOn (fun x : ℝ ↦ ‖G n x‖)
          (fun x : ℝ ↦ ((n : ℝ) + 1) * (x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + α.re) * x))))
          (Ioi (0 : ℝ)) := fun x hx ↦ by
        have hxpos : 0 < x := mem_Ioi.mp hx
        dsimp [G]
        rw [norm_mul, norm_mul,
          show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re, Complex.norm_exp,
          show (-((n : ℂ) + α) * (x : ℂ)).re = -(((n : ℝ) + α.re) * x) by simp; ring]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hpos, one_div,
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
      ring
    simp_rw [hterm]
    refine Summable.mul_left _ ?_
    have hsplit_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + α.re) ^ (-(s.re - 1)) +
        |1 - α.re| * ((n : ℝ) + α.re) ^ (-s.re)) :=
      (summable_rpow_neg_shift hα (by linarith : 1 < s.re - 1)).add
        ((summable_rpow_neg_shift hα (by linarith : 1 < s.re)).mul_left _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsplit_sum
    have hpos : 0 < (n : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlin : (n : ℝ) + 1 ≤ ((n : ℝ) + α.re) + |1 - α.re| := by
      linarith [le_abs_self (1 - α.re)]
    calc ((n : ℝ) + 1) * ((n : ℝ) + α.re) ^ (-s.re)
        ≤ (((n : ℝ) + α.re) + |1 - α.re|) * ((n : ℝ) + α.re) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hpos.le _)
      _ = ((n : ℝ) + α.re) ^ (1 : ℝ) * ((n : ℝ) + α.re) ^ (-s.re) +
            |1 - α.re| * ((n : ℝ) + α.re) ^ (-s.re) := by rw [Real.rpow_one]; ring
      _ = ((n : ℝ) + α.re) ^ (-(s.re - 1)) + |1 - α.re| * ((n : ℝ) + α.re) ^ (-s.re) := by
          rw [← Real.rpow_add hpos]; congr 2; ring
  have hG_pw : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) ^ 2)
      (fun x : ℝ ↦ ∑' n : ℕ, G n x) (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, neg_re, ofReal_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hbin := (hasSum_one_sub_cpow_neg 2 hexp_lt).mul_left
      ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)))
    rw [show (1 - Complex.exp (-(x : ℂ))) ^ (-(2 : ℂ)) =
        ((1 - Complex.exp (-(x : ℂ))) ^ 2)⁻¹ by
      rw [show (-(2 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast],
      ← div_eq_mul_inv] at hbin
    refine (hbin.congr_fun fun n ↦ ?_).tsum_eq.symm
    have hcoeff : (ascPochhammer ℂ n).eval 2 / (n.factorial : ℂ) = (n : ℂ) + 1 := by
      simpa using ascPochhammer_natCast_succ_div_factorial 1 n
    dsimp [G]; rw [hcoeff, ← Complex.exp_nat_mul]
    rw [show -((n : ℂ) + α) * (x : ℂ) = -α * (x : ℂ) + (n : ℂ) * -(x : ℂ) by ring,
      Complex.exp_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hG_pw,
    ← integral_tsum_of_summable_integral_norm hG_int hG_sum] at hint_tsum
  have hint_scaled := hint_tsum.mul_left (1 / Complex.Gamma s)
  have hLHS : (fun k : ℕ ↦ (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F k x) =
      fun k : ℕ ↦ hurwitzZeta s ((k : ℂ) + α) := funext fun k ↦
    (hurwitzZeta_eq_integral (by linarith) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])).symm
  rw [hLHS, ← tsum_mul_left] at hint_scaled
  have hRHS_term : ∀ n : ℕ, (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), G n x =
      1 / ((n : ℂ) + α) ^ (s - 1) + (1 - α) * (1 / ((n : ℂ) + α) ^ s) := fun n ↦ by
    have hne : (n : ℂ) + α ≠ 0 := fun h ↦ ne_neg_natCast_of_re_pos hα n (by linear_combination h)
    dsimp [G]; rw [integral_const_mul, mul_left_comm,
      one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi (by linarith)
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hpow : ((n : ℂ) + α) ^ (s - 1) * ((n : ℂ) + α) = ((n : ℂ) + α) ^ s := by
      nth_rw 2 [← cpow_one ((n : ℂ) + α)]
      rw [← cpow_add _ _ hne, sub_add_cancel]
    rw [show (n : ℂ) + 1 = ((n : ℂ) + α) + (1 - α) by ring, add_mul, mul_one_div,
      mul_one_div, ← mul_one_div (1 - α), ← hpow, mul_comm (((n : ℂ) + α) ^ (s - 1)),
      ← div_div, div_self hne]
  have hsum1 := hasSum_hurwitzZeta (s := s - 1) (α := α) (by simp; linarith)
    (ne_neg_natCast_of_re_pos hα)
  have hsum2 := (hasSum_hurwitzZeta (s := s) (α := α) (by linarith)
    (ne_neg_natCast_of_re_pos hα)).mul_left (1 - α)
  rwa [tsum_congr hRHS_term, (hsum1.add hsum2).tsum_eq] at hint_scaled

/-- Topological sum form of Eq. (2.3):
$\sum_{k=0}^{\infty} \zeta(s, k + \alpha) = \zeta(s - 1, \alpha) + (1 - \alpha)\zeta(s, \alpha)$
for $\mathrm{Re}(s) > 2$ and $\mathrm{Re}(\alpha) > 0$. -/
theorem tsum_hurwitzZeta_add_nat {s α : ℂ} (hs : 2 < s.re) (hα : 0 < α.re) :
    ∑' k : ℕ, hurwitzZeta s ((k : ℂ) + α) =
      hurwitzZeta (s - 1) α + (1 - α) * hurwitzZeta s α :=
  (hasSum_hurwitzZeta_add_nat hs hα).tsum_eq

/-- The Marichal–Zenaidi Hurwitz zeta sum $\kappa(s) = \sum_{k=1}^{\infty} \zeta(s, k)$. -/
noncomputable def kappa (s : ℂ) : ℂ := ∑' k : ℕ, hurwitzZeta s ((k : ℂ) + 1)

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (s : ℂ) : kappa s = ∑' k : ℕ, hurwitzZeta s ((k : ℂ) + 1) := by rfl

/-- Summability of $\sum_{k=1}^{\infty} \zeta(s, k)$ for $\mathrm{Re}(s) > 2$. -/
theorem summable_hurwitzZeta_natCast_succ {s : ℂ} (hs : 2 < s.re) :
    Summable (fun k : ℕ ↦ hurwitzZeta s ((k : ℂ) + 1)) :=
  summable_hurwitzZeta_add_nat hs one_pos

/-- Integral representation $\kappa(s) = \frac{1}{\Gamma(s)} \int_0^\infty
\frac{x^{s-1} e^{-x}}{(1 - e^{-x})^2}\,dx$ for $\mathrm{Re}(s) > 2$. -/
theorem kappa_eq_integral {s : ℂ} (hs : 2 < s.re) :
    kappa s = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) ^ 2 := by
  obtain ⟨hF_int, hF_sum⟩ := hurwitzAddKernel_integrable_and_sum (α := (1 : ℂ)) hs one_pos
  have hint_tsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hpw : EqOn (fun x : ℝ ↦ ∑' k : ℕ,
      (x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + 1) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))))
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) ^ 2) (Ioi (0 : ℝ)) := fun x hx ↦ by
    simpa using (hurwitzAddKernel_tsum_eq (s := s) (α := 1) hx).tsum_eq
  rw [setIntegral_congr_fun measurableSet_Ioi hpw] at hint_tsum
  rw [kappa_def]
  have hLHS : (fun k : ℕ ↦ hurwitzZeta s ((k : ℂ) + 1)) = fun k : ℕ ↦
      (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℂ) + 1) * (x : ℂ)) /
          (1 - Complex.exp (-(x : ℂ))) := funext fun k ↦
    hurwitzZeta_eq_integral (by linarith) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [hLHS, tsum_mul_left, hint_tsum]

/-- Closed-form evaluation $\kappa(s) = \sum_{k=1}^{\infty} \zeta(s, k) = \zeta(s - 1)$ for
$\mathrm{Re}(s) > 2$. -/
theorem kappa_eq_riemannZeta_sub_one {s : ℂ} (hs : 2 < s.re) :
    kappa s = riemannZeta (s - 1) := by
  simpa [kappa_def] using tsum_hurwitzZeta_add_nat (α := 1) hs one_pos

/-! ### Alternating sums: Eqs. (2.2) and (2.4) -/

private lemma hurwitzZeta_add_nat_norm_le {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) (k : ℕ) :
    ‖hurwitzZeta s ((k : ℂ) + α)‖ ≤
      Real.exp (π * |s.im|) *
        (((k : ℝ) + α.re) ^ (-s.re) + ((k : ℝ) + α.re) ^ (1 - s.re) / (s.re - 1)) := by
  have hno := ne_neg_natCast_of_re_pos (α := (k : ℂ) + α)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [hurwitzZeta_eq_tsum hs hno]
  have hsum := (hasSum_hurwitzZeta hs hno).summable.norm
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + ((k : ℂ) + α)) ^ s‖ ≤
      Real.exp (π * |s.im|) * ((n : ℝ) + ((k : ℝ) + α.re)) ^ (-s.re) := fun n ↦ by
    simpa [add_re, natCast_re] using norm_one_div_add_cpow_le (s := s) (w := (k : ℂ) + α)
      (zero_lt_one.trans hs) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k]) n
  have hpos_k : 0 < (k : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrpow_sum := (summable_rpow_neg_shift hpos_k hs).mul_left (Real.exp (π * |s.im|))
  have hle_sum : ∑' n : ℕ, ‖1 / ((n : ℂ) + ((k : ℂ) + α)) ^ s‖ ≤
      Real.exp (π * |s.im|) * ∑' n : ℕ, ((n : ℝ) + ((k : ℝ) + α.re)) ^ (-s.re) :=
    (hsum.tsum_le_tsum hterm hrpow_sum).trans_eq tsum_mul_left
  exact ((norm_tsum_le_tsum_norm hsum).trans hle_sum).trans
    (mul_le_mul_of_nonneg_left (tsum_rpow_neg_shift_le hs hpos_k) (Real.exp_nonneg _))

/-- Vanishing of $\zeta(s, k + \alpha)$ as $k \to \infty$ for $\mathrm{Re}(s) > 1$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem tendsto_hurwitzZeta_add_nat_zero {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) :
    Tendsto (fun k : ℕ ↦ hurwitzZeta s ((k : ℂ) + α)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + α.re) ^ (-s.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (zero_lt_one.trans hs)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + α.re) ^ (-(s.re - 1)) / (s.re - 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).div_const (s.re - 1)
  have hdom : Tendsto (fun k : ℕ ↦ Real.exp (π * |s.im|) *
      (((k : ℝ) + α.re) ^ (-s.re) + ((k : ℝ) + α.re) ^ (1 - s.re) / (s.re - 1)))
      atTop (𝓝 0) := by
    simpa [neg_sub] using (ht1.add ht2).const_mul (Real.exp (π * |s.im|))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (hurwitzZeta_add_nat_norm_le hs hα) hdom

/-- Partial-sum convergence of the alternating shifted Hurwitz zeta series
$\sum_{k=0}^{N-1} (-1)^k \zeta(s, k + \alpha) \to 2^{-s} \zeta(s, \alpha / 2)$ for all
$\mathrm{Re}(s) > 1$ and $\mathrm{Re}(\alpha) > 0$. -/
theorem tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat {s α : ℂ}
    (hs : 1 < s.re) (hα : 0 < α.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α))
      atTop (𝓝 ((2 : ℂ) ^ (-s) * hurwitzZeta s (α / 2))) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hα2 : 0 < (α / 2).re := by
    rw [show α / 2 = α * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]; linarith
  have hpair : ∀ m : ℕ, (-1 : ℂ) ^ (2 * m) * hurwitzZeta s (((2 * m : ℕ) : ℂ) + α) +
      (-1 : ℂ) ^ (2 * m + 1) * hurwitzZeta s (((2 * m + 1 : ℕ) : ℂ) + α) =
      (2 : ℂ) ^ (-s) * (1 / ((m : ℂ) + α / 2) ^ s) := fun m ↦ by
    have hre_m : 0 < (2 * (m : ℂ) + α).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hshift := hurwitzZeta_add_one hs0 hre_m
    rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      pow_one, neg_one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      show 2 * (m : ℂ) + 1 + α = (2 * (m : ℂ) + α) + 1 by ring, hshift, ← sub_eq_add_neg,
      sub_sub_cancel, show 2 * (m : ℂ) + α = ((2 : ℝ) : ℂ) * ((m : ℂ) + α / 2) by
        push_cast; ring,
      ofReal_mul_cpow two_pos, ofReal_ofNat, one_div, cpow_neg, cpow_neg]
  have hsum2m : ∀ M : ℕ, (∑ k ∈ Finset.range (2 * M),
      (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α)) =
      (2 : ℂ) ^ (-s) * ∑ m ∈ Finset.range M, 1 / ((m : ℂ) + α / 2) ^ s := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, ih,
        hpair M, Finset.sum_range_succ, mul_add]
  have hser := (hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hα2)).mul_left ((2 : ℂ) ^ (-s))
  have heven : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M),
      (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α))
      atTop (𝓝 ((2 : ℂ) ^ (-s) * hurwitzZeta s (α / 2))) := by
    have heq : (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M),
        (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α)) =
        fun M ↦ ∑ m ∈ Finset.range M, (2 : ℂ) ^ (-s) * (1 / ((m : ℂ) + α / 2) ^ s) := by
      ext M; rw [hsum2m, Finset.mul_sum]
    rw [heq]; exact hser.tendsto_sum_nat
  have hodd : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1),
      (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α))
      atTop (𝓝 ((2 : ℂ) ^ (-s) * hurwitzZeta s (α / 2))) := by
    have ht0 : Tendsto (fun M : ℕ ↦ (-1 : ℂ) ^ (2 * M) *
        hurwitzZeta s (((2 * M : ℕ) : ℂ) + α)) atTop (𝓝 0) := by
      have hterm := (tendsto_hurwitzZeta_add_nat_zero hs hα).comp
        (tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M two_pos) tendsto_id)
      simpa [Function.comp_def, pow_mul] using hterm
    have heq : (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1),
        (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α)) =
        fun M ↦ (∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α)) +
          (-1 : ℂ) ^ (2 * M) * hurwitzZeta s (((2 * M : ℕ) : ℂ) + α) :=
      funext fun M ↦ Finset.sum_range_succ _ _
    rw [heq]; simpa using heven.add ht0
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · exact hM₁ M (by omega)
  · exact hM₂ M (by omega)

/-- Integral evaluation $\frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-\alpha x}}
{1 - e^{-2x}}\,dx = 2^{-s} \zeta(s, \alpha / 2)$ for $\mathrm{Re}(s) > 1$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem hurwitzZeta_add_nat_alt_integral_eq {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-2 * (x : ℂ)))) (Ioi (0 : ℝ)) ∧
    (1 / Complex.Gamma s) *
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-2 * (x : ℂ)))) =
      (2 : ℂ) ^ (-s) * hurwitzZeta s (α / 2) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hα2 : 0 < (α / 2).re := by
    rw [show α / 2 = α * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]; linarith
  let G : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ)))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦ by
    have hre : 0 < (2 * (n : ℂ) + α).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (integrableOn_cpow_mul_exp_neg_Ioi hs0 hre).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp [G]; ring_nf
  have hG_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖G n x‖) := by
    have hnorm : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ), ‖G n x‖) =
        Real.Gamma s.re * (2 * (n : ℝ) + α.re) ^ (-s.re) := fun n ↦ by
      have hpos : 0 < 2 * (n : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcongr : EqOn (fun x : ℝ ↦ ‖G n x‖)
          (fun x : ℝ ↦ x ^ (s.re - 1) * Real.exp (-((2 * (n : ℝ) + α.re) * x)))
          (Ioi (0 : ℝ)) := fun x hx ↦ by
        dsimp [G]; rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, Complex.norm_exp,
          show (-((2 * (n : ℂ) + α) * (x : ℂ))).re = -((2 * (n : ℝ) + α.re) * x) by simp]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div,
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, mul_comm]
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_rpow_neg_shift (half_pos hα) hs).mul_left (Real.Gamma s.re))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (neg_nonpos.mpr hs0.le))
      (Real.Gamma_pos_of_pos hs0).le
  have hpw : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-2 * (x : ℂ))))
      (fun x : ℝ ↦ ∑' n : ℕ, G n x) (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-2 * (x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, show (-2 * (x : ℂ)).re = -2 * x by simp]
      exact Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hx])
    have hm := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
      ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)))
    rw [← div_eq_mul_inv] at hm
    exact (hm.congr_fun fun n ↦ by
      dsimp [G]; rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2; ring).tsum_eq.symm
  refine ⟨(integrable_tsum_of_summable_integral_norm _ hG_int hG_sum).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact (hpw hx).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi hpw,
      ← integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left]
    have hterm : ∀ n : ℕ, (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), G n x =
        (2 : ℂ) ^ (-s) * (1 / ((n : ℂ) + α / 2) ^ s) := fun n ↦ by
      dsimp [G]; rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring_nf :
        EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ))))
          (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + α) * (x : ℂ))) _),
        one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi hs0
          (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]),
        show 2 * (n : ℂ) + α = ((2 : ℝ) : ℂ) * ((n : ℂ) + α / 2) by push_cast; ring,
        ofReal_mul_cpow two_pos, ofReal_ofNat]
      simp only [one_div, cpow_neg, mul_inv]
    rw [tsum_congr hterm, tsum_mul_left,
      (hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos hα2)).tsum_eq]

/-- Topological sum form of Eq. (2.4) (conditionally convergent via partial sums in
`tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat` for all $\mathrm{Re}(s) > 1$, and
unconditionally summable when `hsum` holds, e.g. for $\mathrm{Re}(s) > 2$):
$\sum_{k=0}^{\infty} (-1)^k \zeta(s, k + \alpha) = 2^{-s} \zeta(s, \alpha / 2)$ for
$\mathrm{Re}(s) > 1$ and $\mathrm{Re}(\alpha) > 0$. -/
theorem tsum_neg_one_pow_mul_hurwitzZeta_add_nat {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α)) →
      ∑' k : ℕ, (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + α) =
        (2 : ℂ) ^ (-s) * hurwitzZeta s (α / 2) := fun hsum ↦
  tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
    (tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat hs hα)

/-- The alternating Hurwitz zeta sum $\tilde{\kappa}(s) =
\sum_{k=1}^{\infty} (-1)^{k-1} \zeta(s, k)$, defined as the unconditional topological sum `tsum`
(coinciding with the partial-sum limit `tendsto_sum_range_kappaTilde` for $\mathrm{Re}(s) > 2$; on
$1 < \mathrm{Re}(s) \le 2$ the series converges only conditionally, so use
`tendsto_sum_range_kappaTilde` directly). -/
noncomputable def kappaTilde (s : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + 1)

/-- Definitional unfolding of `kappaTilde`. -/
theorem kappaTilde_def (s : ℂ) :
    kappaTilde s = ∑' k : ℕ, (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + 1) := by rfl

/-- Partial-sum convergence of $\tilde{\kappa}(s)$ for all $\mathrm{Re}(s) > 1$ (Eq. (2.2)):
$\lim_{N \to \infty} \sum_{k=1}^N (-1)^{k-1} \zeta(s, k) = (1 - 2^{-s}) \zeta(s)$. -/
theorem tendsto_sum_range_kappaTilde {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + 1))
      atTop (𝓝 ((1 - (2 : ℂ) ^ (-s)) * riemannZeta s)) := by
  have h := tendsto_sum_range_neg_one_pow_mul_hurwitzZeta_add_nat (s := s) (α := 1) hs one_pos
  have hs1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs
  rw [hurwitzZeta_one_half_of_ne_one hs1] at h
  have hid : (2 : ℂ) ^ (-s) * (((2 : ℂ) ^ s - 1) * riemannZeta s) =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    rw [← mul_assoc, mul_sub, mul_one, ← cpow_add _ _ two_ne_zero, neg_add_cancel, cpow_zero]
  rwa [hid] at h

/-- Integral representation $\frac{1}{\Gamma(s)} \int_0^\infty
\frac{x^{s-1} e^{-x}}{1 - e^{-2x}}\,dx = (1 - 2^{-s}) \zeta(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem kappaTilde_integral_eq {s : ℂ} (hs : 1 < s.re) :
    (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) /
        (1 - Complex.exp (-2 * (x : ℂ))) =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have h := (hurwitzZeta_add_nat_alt_integral_eq (s := s) (α := 1) hs one_pos).2
  have hs1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs
  rw [hurwitzZeta_one_half_of_ne_one hs1] at h
  have hid : (2 : ℂ) ^ (-s) * (((2 : ℂ) ^ s - 1) * riemannZeta s) =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    rw [← mul_assoc, mul_sub, mul_one, ← cpow_add _ _ two_ne_zero, neg_add_cancel, cpow_zero]
  simpa [hid] using h

/-- Absolute summability of $\tilde{\kappa}(s)$ for $\mathrm{Re}(s) > 2$. -/
theorem summable_kappaTilde {s : ℂ} (hs : 2 < s.re) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * hurwitzZeta s ((k : ℂ) + 1)) := by
  refine Summable.of_norm_bounded (((summable_rpow_neg_shift one_pos (by linarith : 1 < s.re)).add
      ((summable_rpow_neg_shift one_pos
        (by linarith : 1 < s.re - 1)).div_const (s.re - 1))).mul_left
    (Real.exp (π * |s.im|))) fun k ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle := hurwitzZeta_add_nat_norm_le (s := s) (α := 1) (by linarith) one_pos k
  rw [one_re, show 1 - s.re = -(s.re - 1) by ring] at hle
  exact hle

/-- For $\mathrm{Re}(s) > 2$ (where the series converges unconditionally), `kappaTilde s` agrees
with both the integral representation and $(1 - 2^{-s}) \zeta(s)$. -/
theorem kappaTilde_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : 2 < s.re) :
    kappaTilde s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s :=
  tendsto_nhds_unique (summable_kappaTilde hs).hasSum.tendsto_sum_nat
    (tendsto_sum_range_kappaTilde (by linarith))

end Papers.arxiv_2104_00957
