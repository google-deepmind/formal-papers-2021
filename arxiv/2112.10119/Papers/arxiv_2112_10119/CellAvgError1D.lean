module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10119.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2112_10119.CellAvgPoint1D

/-!
# 1D Cell-Average Sharp Error Formula, Asymptotics, and Domain Margin

Formalizes the sharp repaired `O(h^{2m+2})` error representation and bound for 1D cell-average to
point-value reconstruction (Proposition 2.4 of `arXiv:2112.10119v1`), the `m = 5`
asymptotic rate (Example 2.1), the counterexample when outer cell half-widths `± h / 2` are
omitted, and a non-vacuity witness, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_10119.cellAvgApprox_error_eq_iteratedDeriv`:
  exact mean-value remainder formula on `[a - (m + 1/2) h, a + (m + 1/2) h] ⊆ Ω`.
* `Papers.arxiv_2112_10119.cellAvgApprox_error_bound_of_le`,
  `Papers.arxiv_2112_10119.cellAvgApprox_error_bound`,
  `Papers.arxiv_2112_10119.cellAvgApprox_isBigO`,
  `Papers.arxiv_2112_10119.cellAvgApprox_five_error`:
  sharp error bounds and `O(h^{2m+2})` / `m = 5` `O(h^{12})` asymptotics.
* `Papers.arxiv_2112_10119.exists_cellAvgApprox_erratum_counterexample`:
  counterexample when `[a - m * h, a + m * h] ⊆ Ω` omits the outer half-width `± h / 2`.
* `Papers.arxiv_2112_10119.exists_cellAvgApprox_nonvacuity`:
  non-vacuity witness on `f x = x ^ 4`.

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`, Section 2.1, lines 284–337):
Example 2.1, Equation (20), and Proposition 2.4 (Equation (21)).

## Formalization notes

Proposition 2.4 (`main.tex:298`) assumes `[a - m h, a + m h] ⊂ Ω`, omitting the
outer half-width intervals `[a ± m h - h/2, a ± m h + h/2]` required by `\bar{f}(a ± m h)`.
We provide a global `C^4(ℝ)` counterexample on `Ω = [-1, 1]` and prove the sharp error bound
under `[a - (m + 1/2) h, a + (m + 1/2) h] ⊆ Ω`.
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory Polynomial
open scoped Topology

private lemma iteratedDerivWithin_eq_of_Icc_subset {f : ℝ → ℝ} {a b : ℝ} {Ω : Set ℝ} {n : ℕ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ Ω) (hΩ : UniqueDiffOn ℝ Ω)
    (hf : ContDiffOn ℝ n f Ω) {k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin k f (Set.Icc a b) x = iteratedDerivWithin k f Ω x := by
  simp only [iteratedDerivWithin]
  congr 1
  exact iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) hΩ
    (hf.of_le (Nat.cast_le.mpr hk)) hx

private lemma exists_iteratedDerivWithin_eq_zero_of_zeros {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {ψ : ℝ → ℝ}, ContDiffOn ℝ k ψ (Set.Icc a b) →
      ∀ (z : Fin (k + 1) → ℝ), StrictMono z → (∀ i, z i ∈ Set.Icc a b) →
        (∀ i, ψ (z i) = 0) →
        ∃ ξ ∈ Set.Icc (z 0) (z (Fin.last k)), iteratedDerivWithin k ψ (Set.Icc a b) ξ = 0 := by
  intro k
  induction k with
  | zero =>
    intro ψ _ z _ _ hz_zero
    exact ⟨z 0, ⟨le_rfl, le_rfl⟩, by simpa using hz_zero 0⟩
  | @succ k ih =>
    intro ψ hψ z hz hz_mem hz_zero
    have hIoo_sub : Set.Ioo a b ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
    have hrolle : ∀ i : Fin (k + 1),
        ∃ w ∈ Set.Ioo (z i.castSucc) (z i.succ),
          derivWithin ψ (Set.Icc a b) w = 0 := by
      intro i
      have hlt : z i.castSucc < z i.succ := hz Fin.castSucc_lt_succ
      have hsub_i : Set.Icc (z i.castSucc) (z i.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hz_mem i.castSucc).1 (hz_mem i.succ).2
      refine exists_hasDerivAt_eq_zero hlt (hψ.continuousOn.mono hsub_i)
        ((hz_zero i.castSucc).trans (hz_zero i.succ).symm) fun x hx ↦ ?_
      have hxoo : x ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt (hz_mem i.castSucc).1 hx.1, lt_of_lt_of_le hx.2 (hz_mem i.succ).2⟩
      exact ((hψ.differentiableOn (by simp) x (hIoo_sub hxoo)).hasDerivWithinAt).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxoo) hIoo_sub)
    choose w hw_mem hw_zero using hrolle
    have hw_mono : StrictMono w := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hij)
      exact (hw_mem i).2.trans ((hz.monotone hle).trans_lt (hw_mem j).1)
    have hw_I : ∀ i, w i ∈ Set.Icc a b := fun i ↦
      ⟨(hz_mem i.castSucc).1.trans (hw_mem i).1.le, (hw_mem i).2.le.trans (hz_mem i.succ).2⟩
    have hcd' : ContDiffOn ℝ k (derivWithin ψ (Set.Icc a b)) (Set.Icc a b) :=
      hψ.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := ih hcd' w hw_mono hw_I hw_zero
    refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
    · exact (hw_mem 0).1.le.trans hξ_mem.1
    · exact hξ_mem.2.trans (hw_mem (Fin.last k)).2.le
    · rw [iteratedDerivWithin_succ']; exact hξ_eq

private lemma contDiff_poly_eval (P : ℝ[X]) (n : ℕ) :
    ContDiff ℝ n (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial k a =>
    simpa only [eval_monomial] using (by fun_prop : ContDiff ℝ n fun x : ℝ ↦ a * x ^ k)

private lemma iteratedDeriv_poly_eq_derivative_iter (P : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ P.eval y) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun y : ℝ ↦ P.eval y) =
        fun y ↦ (Polynomial.derivative^[k] P).eval y := funext ih
    rw [hfun, (Polynomial.derivative^[k] P).deriv]

private lemma iteratedDeriv_monic_eq_factorial {P : ℝ[X]} {n : ℕ} (hPm : P.Monic)
    (hPdeg : P.natDegree = n) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ P.eval y) x = (n.factorial : ℝ) := by
  have hsub : (P - X ^ n).natDegree < n ∨ P = X ^ n := by
    by_cases h0 : P - X ^ n = 0
    · right; exact sub_eq_zero.mp h0
    · left
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hPdeg
        have hlc : P.coeff 0 = 1 := by
          rw [Polynomial.Monic, hC, leadingCoeff_C] at hPm; exact hPm
        exact absurd (by rw [hC, hlc, map_one, pow_zero, sub_self] : P - X ^ 0 = 0) h0
      · have hdeg1 : (P - X ^ n).degree < (n : WithBot ℕ) := by
          have h := degree_sub_lt_left (p := P) (q := X ^ n)
            (by rw [degree_eq_natDegree hPm.ne_zero, hPdeg, degree_X_pow])
            hPm.ne_zero (by rw [hPm.leadingCoeff, leadingCoeff_X_pow])
          rwa [degree_eq_natDegree hPm.ne_zero, hPdeg] at h
        rw [degree_eq_natDegree h0] at hdeg1
        exact WithBot.coe_lt_coe.mp hdeg1
  have hzero : ∀ R : ℝ[X], R.natDegree < n →
      iteratedDeriv n (fun y : ℝ ↦ R.eval y) x = 0 := by
    intro R hR
    have hn1 : ∀ k : ℕ, ∀ R : ℝ[X], R.natDegree < k → (Polynomial.derivative^[k] R) = 0 := by
      intro k
      induction k with
      | zero => intro _ hk; omega
      | succ k ih =>
        intro R hk
        rw [Function.iterate_succ_apply]
        rcases Nat.eq_zero_or_pos R.natDegree with hR0 | hRpos
        · rw [eq_C_of_natDegree_eq_zero hR0, derivative_C]; simp
        · exact ih R.derivative (Nat.lt_of_lt_of_le (natDegree_derivative_lt hRpos.ne') (by omega))
    rw [iteratedDeriv_poly_eq_derivative_iter, hn1 n R hR, eval_zero]
  have hXn : iteratedDeriv n (fun y : ℝ ↦ y ^ n) x = (n.factorial : ℝ) := by
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  rcases hsub with hlt | rfl
  · have hPeq : (fun y : ℝ ↦ P.eval y) = (fun y ↦ (P - X ^ n).eval y) + (fun y ↦ y ^ n) := by
      ext y; simp
    have hcd1 : ContDiffAt ℝ n (fun y : ℝ ↦ (P - X ^ n).eval y) x :=
      (contDiff_poly_eval _ n).contDiffAt
    have hcd2 : ContDiffAt ℝ n (fun y : ℝ ↦ y ^ n) x := (contDiff_id.pow n).contDiffAt
    rw [hPeq, iteratedDeriv_add hcd1 hcd2, hzero _ hlt, zero_add, hXn]
  · simpa using hXn

private lemma neg_one_zpow_symm (r j : ℤ) :
    (-1 : ℝ) ^ (r + -j) = (-1 : ℝ) ^ (r + j) := by
  have h : r + -j = r + j + 2 * (-j) := by ring
  rw [h, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

private lemma cellAvgApprox_linear_comb {m : ℕ} {f g : ℝ → ℝ} {a h c d : ℝ}
    (hf : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      IntervalIntegrable f volume (a + (j : ℝ) * h - h / 2) (a + (j : ℝ) * h + h / 2))
    (hg : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      IntervalIntegrable g volume (a + (j : ℝ) * h - h / 2) (a + (j : ℝ) * h + h / 2)) :
    cellAvgApprox (fun x ↦ c * f x + d * g x) h m a =
      c * cellAvgApprox f h m a + d * cellAvgApprox g h m a := by
  simp only [cellAvgApprox_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hdiff :
      centralEvenDiff (BSpline.cellAverage (fun x ↦ c * f x + d * g x) h) h r a =
        c * centralEvenDiff (BSpline.cellAverage f h) h r a +
          d * centralEvenDiff (BSpline.cellAverage g h) h r a := by
    simp only [centralEvenDiff_eq_Icc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hj_m : j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have havg : BSpline.cellAverage (fun x ↦ c * f x + d * g x) h (a + (j : ℝ) * h) =
        c * BSpline.cellAverage f h (a + (j : ℝ) * h) +
          d * BSpline.cellAverage g h (a + (j : ℝ) * h) := by
      simp only [BSpline.cellAverage_apply]
      rw [intervalIntegral.integral_add ((hf j hj_m).const_mul c) ((hg j hj_m).const_mul d),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [havg]; ring
  rw [hdiff]; ring

private lemma cellAvgApprox_unit_even_symm {m : ℕ} {f : ℝ → ℝ} {a h : ℝ} (hh : 0 < h)
    (hf_cont : ContinuousOn f (Set.Icc (a - ((m : ℝ) + 1 / 2) * h)
      (a + ((m : ℝ) + 1 / 2) * h))) :
    cellAvgApprox f h m a - f a =
      cellAvgApprox (fun t ↦ (f (a + h * t) + f (a - h * t)) / 2 - f a) 1 m 0 := by
  let g : ℝ → ℝ := fun t ↦ (f (a + h * t) + f (a - h * t)) / 2 - f a
  have hint_pos : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      IntervalIntegrable (fun s ↦ f (a + h * ((j : ℝ) - s))) volume (-1 / 2) (1 / 2) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj_abs : |(j : ℝ)| ≤ (m : ℝ) := abs_le.mpr
      ⟨by exact_mod_cast hj'.1, by exact_mod_cast hj'.2⟩
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine hf_cont.comp (by fun_prop) fun s hs ↦ ?_
    have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hbd : |h * ((j : ℝ) - s)| ≤ ((m : ℝ) + 1 / 2) * h := by
      rw [abs_mul, abs_of_pos hh, mul_comm h]
      refine mul_le_mul_of_nonneg_right ?_ hh.le
      exact (abs_sub _ _).trans (add_le_add hj_abs hs_abs)
    exact ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
  have hint_neg : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      IntervalIntegrable (fun s ↦ f (a - h * ((j : ℝ) - s))) volume (-1 / 2) (1 / 2) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj_abs : |(j : ℝ)| ≤ (m : ℝ) := abs_le.mpr
      ⟨by exact_mod_cast hj'.1, by exact_mod_cast hj'.2⟩
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine hf_cont.comp (by fun_prop) fun s hs ↦ ?_
    have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hbd : |h * ((j : ℝ) - s)| ≤ ((m : ℝ) + 1 / 2) * h := by
      rw [abs_mul, abs_of_pos hh, mul_comm h]
      refine mul_le_mul_of_nonneg_right ?_ hh.le
      exact (abs_sub _ _).trans (add_le_add hj_abs hs_abs)
    exact ⟨by linarith [(abs_le.mp hbd).2], by linarith [(abs_le.mp hbd).1]⟩
  have havg_g : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      BSpline.cellAverage g 1 (j : ℝ) =
        (BSpline.cellAverage f h (a + (j : ℝ) * h) +
          BSpline.cellAverage f h (a - (j : ℝ) * h)) / 2 - f a := by
    intro j hj
    rw [BSpline.cellAverage_eq_integral_unit _ one_ne_zero,
      BSpline.cellAverage_eq_integral_unit _ hh.ne',
      BSpline.cellAverage_eq_integral_unit _ hh.ne']
    have h1 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), g ((j : ℝ) - 1 * s)) =
        ((∫ s in (-1 / 2 : ℝ)..(1 / 2), f (a + h * ((j : ℝ) - s))) +
          (∫ s in (-1 / 2 : ℝ)..(1 / 2), f (a - h * ((j : ℝ) - s)))) / 2 - f a := by
      have heq : (fun s : ℝ ↦ g ((j : ℝ) - 1 * s)) =
          fun s ↦ (1 / 2 : ℝ) *
            (f (a + h * ((j : ℝ) - s)) + f (a - h * ((j : ℝ) - s))) - f a := by
        ext s; simp only [g, one_mul]; ring
      rw [heq, intervalIntegral.integral_sub
          (((hint_pos j hj).add (hint_neg j hj)).const_mul (1 / 2))
          ((continuous_const : Continuous fun _ : ℝ ↦ f a).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint_pos j hj) (hint_neg j hj),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h2 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), f (a + h * ((j : ℝ) - s))) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), f (a + (j : ℝ) * h - h * s) :=
      intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
    have h3 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), f (a - h * ((j : ℝ) - s))) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), f (a - (j : ℝ) * h - h * s) := by
      have hn := intervalIntegral.integral_comp_neg (fun s ↦ f (a - h * ((j : ℝ) - s)))
        (a := (-1 / 2 : ℝ)) (b := 1 / 2)
      rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hn
      rw [← hn]
      exact intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
    rw [h1, h2, h3]
  have hdiff : ∀ r ∈ Finset.range (m + 1),
      centralEvenDiff (BSpline.cellAverage g 1) 1 r 0 =
        centralEvenDiff (BSpline.cellAverage f h) h r a -
          centralEvenDiff (fun _ ↦ f a) 1 r 0 := by
    intro r hr
    have hrm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [centralEvenDiff_eq_Icc, zero_add, mul_one]
    have hcon :
        (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
              BSpline.cellAverage g 1 (j : ℝ)) =
          (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((r : ℤ) + j) *
              ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
              BSpline.cellAverage f h (a + (j : ℝ) * h))) +
          (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((r : ℤ) + j) *
              ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
              BSpline.cellAverage f h (a - (j : ℝ) * h))) -
          (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) * f a) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [havg_g j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; ring
    have hsym :
        (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((r : ℤ) + j) *
              ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
              BSpline.cellAverage f h (a - (j : ℝ) * h))) =
          ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
            (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((r : ℤ) + j) *
              ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
              BSpline.cellAverage f h (a + (j : ℝ) * h)) := by
      refine Finset.sum_bij (fun j _ ↦ -j)
        (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ heq ↦ by omega)
        (fun j hj ↦ by
          have := Finset.mem_Icc.mp hj
          exact ⟨-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by
          have := Finset.mem_Icc.mp hj
          have hle : (j + (r : ℤ)).toNat ≤ 2 * r := by omega
          have hsub : (-j + (r : ℤ)).toNat = 2 * r - (j + (r : ℤ)).toNat := by omega
          rw [hsub, Nat.choose_symm hle, neg_one_zpow_symm (r : ℤ) j]
          simp only [Int.cast_neg]
          rw [show a + -(j : ℝ) * h = a - (j : ℝ) * h by ring])
    rw [hcon, hsym, ← Finset.mul_sum]
    ring
  symm
  calc
    cellAvgApprox g 1 m 0 = ∑ r ∈ Finset.range (m + 1),
        (cellAvgCoeff r : ℝ) * centralEvenDiff (BSpline.cellAverage g 1) 1 r 0 :=
      cellAvgApprox_apply g 1 m 0
    _ = ∑ r ∈ Finset.range (m + 1),
        ((cellAvgCoeff r : ℝ) * centralEvenDiff (BSpline.cellAverage f h) h r a -
          (cellAvgCoeff r : ℝ) * centralEvenDiff (fun _ ↦ f a) 1 r 0) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hdiff r hr, mul_sub]
    _ = cellAvgApprox f h m a -
        ∑ r ∈ Finset.range (m + 1),
          (cellAvgCoeff r : ℝ) * centralEvenDiff (fun _ ↦ f a) 1 r 0 := by
      rw [Finset.sum_sub_distrib, ← cellAvgApprox_apply]
    _ = cellAvgApprox f h m a - f a := by
      congr 1
      have hc : (fun _ : ℝ ↦ f a) = BSpline.cellAverage (fun _ ↦ f a) 1 := by
        ext x; rw [BSpline.cellAverage_apply, intervalIntegral.integral_const]; norm_num
      rw [hc, ← cellAvgApprox_apply]
      simpa using cellAvgApprox_poly_eq m one_ne_zero (P := C (f a)) (by simp) 0

private lemma iteratedDerivWithin_comp_affine {f : ℝ → ℝ} {s u : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hu : UniqueDiffOn ℝ u) (a c : ℝ)
    (hmap : Set.MapsTo (fun t ↦ a + c * t) u s) :
    ∀ (k : ℕ), ContDiffOn ℝ k f s → ∀ t ∈ u,
      iteratedDerivWithin k (fun y ↦ f (a + c * y)) u t =
        c ^ k * iteratedDerivWithin k f s (a + c * t) := by
  intro k
  induction k generalizing f with
  | zero =>
    intro _ t _
    simp
  | succ k ih =>
    intro hf t ht
    have hEq : Set.EqOn (derivWithin (fun y ↦ f (a + c * y)) u)
        (fun y ↦ c * derivWithin f s (a + c * y)) u := by
      intro y hy
      have hfa : HasDerivWithinAt f (derivWithin f s (a + c * y)) s (a + c * y) :=
        (hf.differentiableOn (by simp) (a + c * y) (hmap hy)).hasDerivWithinAt
      have ha : HasDerivWithinAt (fun z ↦ a + c * z) c u y := by
        simpa using ((hasDerivAt_id y).const_mul c |>.const_add a).hasDerivWithinAt
      have hcomp := hfa.comp y ha hmap
      simpa only [Function.comp_def, mul_comm] using hcomp.derivWithin (hu y hy)
    have hf' : ContDiffOn ℝ k (derivWithin f s) s := hf.derivWithin hs (by norm_cast)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hEq ht,
      iteratedDerivWithin_const_mul_field, ih hf' t ht, ← iteratedDerivWithin_succ',
      ← mul_assoc, ← pow_succ']

private noncomputable def oddNodalPoly (m : ℕ) : ℝ[X] :=
  X * ∏ k ∈ Finset.range (m + 1), (X ^ 2 - C (((k : ℝ) + 1 / 2) ^ 2))

private lemma oddNodalPoly_monic (m : ℕ) : (oddNodalPoly m).Monic := by
  refine monic_X.mul (monic_prod_of_monic _ _ fun k _ ↦ ?_)
  exact monic_X_pow_sub_C _ (by omega)

private lemma oddNodalPoly_natDegree (m : ℕ) : (oddNodalPoly m).natDegree = 2 * m + 3 := by
  have hprod_m : (∏ k ∈ Finset.range (m + 1), (X ^ 2 - C (((k : ℝ) + 1 / 2) ^ 2))).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ monic_X_pow_sub_C _ (by omega)
  have hprod_deg :
      (∏ k ∈ Finset.range (m + 1), (X ^ 2 - C (((k : ℝ) + 1 / 2) ^ 2))).natDegree =
        2 * m + 2 := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_pow_sub_C _ (by omega)]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (X ^ 2 - C (((k : ℝ) + 1 / 2) ^ 2)).natDegree = 2 :=
      fun k _ ↦ natDegree_X_pow_sub_C (((k : ℝ) + 1 / 2) ^ 2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [oddNodalPoly, natDegree_X_mul hprod_m.ne_zero, hprod_deg]

private lemma oddNodalPoly_eval_zero (m : ℕ) : (oddNodalPoly m).eval 0 = 0 := by
  simp [oddNodalPoly]

private lemma oddNodalPoly_eval_half (m k : ℕ) (hk : k < m + 1) :
    (oddNodalPoly m).eval ((k : ℝ) + 1 / 2) = 0 ∧
      (oddNodalPoly m).eval (-((k : ℝ) + 1 / 2)) = 0 := by
  have hev : ∀ x : ℝ, x ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 → (oddNodalPoly m).eval x = 0 := by
    intro x hx
    simp only [oddNodalPoly, eval_mul, eval_X, eval_prod, eval_sub, eval_pow, eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by rw [hx, sub_self]), mul_zero]
  exact ⟨hev _ rfl, hev _ (neg_sq _)⟩

private lemma oddNodalPoly_eval_int_half (m : ℕ) {j : ℤ}
    (hj1 : -(m : ℤ) ≤ j) (hj2 : j ≤ (m : ℤ)) :
    (oddNodalPoly m).eval ((j : ℝ) + 1 / 2) = 0 ∧
      (oddNodalPoly m).eval ((j : ℝ) - 1 / 2) = 0 := by
  have hpos : (oddNodalPoly m).eval ((j : ℝ) + 1 / 2) = 0 := by
    by_cases hj0 : 0 ≤ j
    · have hk : j.toNat < m + 1 := by omega
      have hjn : (j.toNat : ℤ) = j := by omega
      have hjr : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hjn
      rw [← hjr]
      exact (oddNodalPoly_eval_half m j.toNat hk).1
    · have hk : (-j - 1).toNat < m + 1 := by omega
      have hcast : -((((-j - 1).toNat : ℕ) : ℝ) + 1 / 2) = (j : ℝ) + 1 / 2 := by
        have h1 : ((((-j - 1).toNat : ℕ) : ℤ) : ℝ) = ((-j - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : ((-j - 1).toNat : ℤ) = -j - 1)
        push_cast at h1 ⊢
        linarith
      rw [← hcast]
      exact (oddNodalPoly_eval_half m (-j - 1).toNat hk).2
  have hneg : (oddNodalPoly m).eval ((j : ℝ) - 1 / 2) = 0 := by
    by_cases hj0 : 0 < j
    · have hk : (j - 1).toNat < m + 1 := by omega
      have hcast : (((j - 1).toNat : ℕ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2 := by
        have h1 : (((j - 1).toNat : ℕ) : ℤ) = j - 1 := by omega
        have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
        push_cast at h2 ⊢
        linarith
      rw [← hcast]
      exact (oddNodalPoly_eval_half m (j - 1).toNat hk).1
    · have hk : (-j).toNat < m + 1 := by omega
      have hcast : -((((-j).toNat : ℕ) : ℝ) + 1 / 2) = (j : ℝ) - 1 / 2 := by
        have h1 : (((-j).toNat : ℕ) : ℤ) = -j := by omega
        have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
        push_cast at h2 ⊢
        linarith
      rw [← hcast]
      exact (oddNodalPoly_eval_half m (-j).toNat hk).2
  exact ⟨hpos, hneg⟩

private lemma oddNodalPoly_deriv_eval_zero_ne (m : ℕ) :
    (Polynomial.derivative (oddNodalPoly m)).eval 0 ≠ 0 := by
  let E : ℝ[X] := ∏ k ∈ Finset.range (m + 1), (X ^ 2 - C (((k : ℝ) + 1 / 2) ^ 2))
  have hQ : oddNodalPoly m = X * E := rfl
  rw [hQ, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero]
  simp only [E, eval_prod, eval_sub, eval_pow, eval_C, eval_X, zero_pow two_ne_zero, zero_sub,
    neg_eq_zero, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_range, not_exists, not_and]
  intro k _
  positivity

private lemma oddNodalPoly_deriv_eval_zero_eq (m : ℕ) :
    (Polynomial.derivative (oddNodalPoly m)).eval 0 =
      ((2 * m + 3).factorial : ℝ) * (cellAvgCoeff (m + 1) : ℝ) := by
  let Q := oddNodalPoly m
  let R := Q - X ^ (2 * m + 3)
  let Qrem := Polynomial.derivative R
  have hR_deg : R.natDegree ≤ 2 * m + 2 := by
    by_cases h0 : R = 0
    · simp [h0]
    · have hQm : Q.Monic := oddNodalPoly_monic m
      have hQdeg : Q.natDegree = 2 * m + 3 := oddNodalPoly_natDegree m
      have hdeg : (Q - X ^ (2 * m + 3)).degree < Q.degree := degree_sub_lt_left
        (by rw [degree_eq_natDegree hQm.ne_zero, hQdeg, degree_X_pow])
        hQm.ne_zero (by rw [hQm.leadingCoeff, leadingCoeff_X_pow])
      rw [degree_eq_natDegree hQm.ne_zero, hQdeg] at hdeg
      change R.degree < ((2 * m + 3 : ℕ) : WithBot ℕ) at hdeg
      rw [degree_eq_natDegree h0] at hdeg
      have hlt : R.natDegree < 2 * m + 3 := WithBot.coe_lt_coe.mp hdeg
      omega
  have hQrem_deg : Qrem.natDegree ≤ 2 * m + 1 :=
    (natDegree_derivative_le (p := R)).trans (by omega)
  have hsplit : Polynomial.derivative Q =
      C ((2 * m + 3 : ℕ) : ℝ) * X ^ (2 * m + 2) + Qrem := by
    have h1 : Q = X ^ (2 * m + 3) + R := by simp [R]
    conv_lhs => rw [h1, derivative_add, derivative_X_pow]
    rfl
  have hQrem0 : Qrem.eval 0 = (Polynomial.derivative Q).eval 0 := by
    rw [hsplit, eval_add, eval_mul, eval_pow, eval_X, zero_pow (by omega), mul_zero, zero_add]
  have havg_zero : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      BSpline.cellAverage (fun t ↦ (0 : ℝ[X]).eval t) 1 (0 + (j : ℝ) * 1) =
        BSpline.cellAverage (fun t ↦ (Polynomial.derivative Q).eval t) 1 (0 + (j : ℝ) * 1) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    obtain ⟨hp, hm⟩ := oddNodalPoly_eval_int_half m hj'.1 hj'.2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Q.eval t) (f' := fun t ↦ (Polynomial.derivative Q).eval t)
      (a := (j : ℝ) - 1 / 2) (b := (j : ℝ) + 1 / 2)
      (fun t _ ↦ Q.hasDerivAt t) ((contDiff_poly_eval _ 0).continuous.intervalIntegrable _ _)
    simp only [zero_add, mul_one]
    rw [BSpline.cellAverage_apply, BSpline.cellAverage_apply, inv_one, one_mul, one_mul,
      hint, hp, hm, sub_zero]
    simp
  have hQ0 : cellAvgApprox (fun t ↦ (Polynomial.derivative Q).eval t) 1 m 0 = 0 := by
    have heq := cellAvgApprox_eq_of_cellAverage_eq m one_ne_zero (g := (0 : ℝ[X]))
      (by simp) (fun t ↦ (Polynomial.derivative Q).eval t) 0 havg_zero
    simpa using heq
  have hlin : cellAvgApprox (fun t ↦ (Polynomial.derivative Q).eval t) 1 m 0 =
      ((2 * m + 3 : ℕ) : ℝ) * cellAvgApprox (fun t ↦ t ^ (2 * m + 2)) 1 m 0 +
        cellAvgApprox (fun t ↦ Qrem.eval t) 1 m 0 := by
    have hfun : (fun t ↦ (Polynomial.derivative Q).eval t) =
        fun t ↦ ((2 * m + 3 : ℕ) : ℝ) * (t ^ (2 * m + 2)) + 1 * Qrem.eval t := by
      ext t; rw [hsplit]; simp
    rw [hfun, cellAvgApprox_linear_comb
        (fun j _ ↦ ((continuous_pow (2 * m + 2)).intervalIntegrable _ _))
        (fun j _ ↦ ((contDiff_poly_eval Qrem 0).continuous.intervalIntegrable _ _)),
      one_mul]
  rw [hQ0, cellAvgApprox_pow_two_succ_unit_zero m,
    cellAvgApprox_poly_eq m one_ne_zero hQrem_deg 0, hQrem0] at hlin
  have hfac : ((2 * m + 3).factorial : ℝ) =
      ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ) := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hlin' : 0 = -(((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ) *
      (cellAvgCoeff (m + 1) : ℝ)) + (Polynomial.derivative Q).eval 0 := by
    linarith [hlin]
  rw [← hfac] at hlin'
  linarith

/-- Exact mean-value representation of the 1D cell-average reconstruction remainder
(Proposition 2.4, repaired containment `[a - (m + 1/2) h, a + (m + 1/2) h] ⊆ Ω`). -/
theorem cellAvgApprox_error_eq_iteratedDeriv (m : ℕ) {f : ℝ → ℝ} {Ω : Set ℝ} {a h : ℝ}
    (hh : 0 < h)
    (hsub : Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω) :
    ∃ ξ ∈ Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h),
      f a - cellAvgApprox f h m a =
        (cellAvgCoeff (m + 1) : ℝ) * iteratedDerivWithin (2 * m + 2) f Ω ξ * h ^ (2 * m + 2) := by
  let I_0 : Set ℝ := Set.Icc (-((m : ℝ) + 1 / 2)) ((m : ℝ) + 1 / 2)
  let I_m : Set ℝ := Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h)
  have hI0 : -((m : ℝ) + 1 / 2) < (m : ℝ) + 1 / 2 := by
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hIm : a - ((m : ℝ) + 1 / 2) * h < a + ((m : ℝ) + 1 / 2) * h := by nlinarith
  have huI0 : UniqueDiffOn ℝ I_0 := uniqueDiffOn_Icc hI0
  have huIm : UniqueDiffOn ℝ I_m := uniqueDiffOn_Icc hIm
  have hf_Im : ContDiffOn ℝ (2 * m + 2) f I_m := hf.mono hsub
  have hf_cont : ContinuousOn f I_m := hf_Im.continuousOn
  let g : ℝ → ℝ := fun t ↦ (f (a + h * t) + f (a - h * t)) / 2 - f a
  have hmap_pos : Set.MapsTo (fun t ↦ a + h * t) I_0 I_m := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hmap_neg : Set.MapsTo (fun t ↦ a + (-h) * t) I_0 I_m := fun t ht ↦
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hg_cd : ContDiffOn ℝ (2 * m + 2) g I_0 := by
    have h1 : ContDiffOn ℝ (2 * m + 2) (fun t ↦ f (a + h * t)) I_0 :=
      hf_Im.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmap_pos
    have h2 : ContDiffOn ℝ (2 * m + 2) (fun t ↦ f (a + (-h) * t)) I_0 :=
      hf_Im.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmap_neg
    have h2' : ContDiffOn ℝ (2 * m + 2) (fun t ↦ f (a - h * t)) I_0 := by
      simpa only [neg_mul, ← sub_eq_add_neg] using h2
    exact ((h1.add h2').div_const 2).sub contDiffOn_const
  have hg_cont : ContinuousOn g I_0 := hg_cd.continuousOn
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp only [g]; rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  have hg_zero : g 0 = 0 := by simp [g]
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hF_zero : F 0 = 0 := by simp [F]
  have hF_odd : ∀ x : ℝ, F (-x) = -F x := fun x ↦ by
    simp only [F]
    rw [intervalIntegral.integral_symm (-x) 0]
    have hneg := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := x)
    rw [neg_zero] at hneg
    have heq : (fun t : ℝ ↦ g (-t)) = g := funext hg_even
    rw [heq] at hneg
    linarith
  have hF_cont : ContinuousOn F I_0 := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (a := (0 : ℝ)) (b₁ := -((m : ℝ) + 1 / 2)) (b₂ := (m : ℝ) + 1 / 2)
      (hg_cont.intervalIntegrable_of_Icc hI0.le)
      (by rw [Set.uIcc_of_le hI0.le]; exact ⟨by linarith, by linarith⟩)
    rwa [Set.uIcc_of_le hI0.le] at h
  have hF_deriv : ∀ t ∈ Set.Ioo (-((m : ℝ) + 1 / 2)) ((m : ℝ) + 1 / 2), HasDerivAt F (g t) t := by
    intro t ht
    have hI0_nhds : I_0 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hgt_cont : ContinuousAt g t := hg_cont.continuousAt hI0_nhds
    have hint_t : IntervalIntegrable g volume 0 t := by
      have hsub_u : Set.uIcc 0 t ⊆ I_0 :=
        Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨ht.1.le, ht.2.le⟩
      exact (hg_cont.mono hsub_u).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) :=
      (ContinuousAt.stronglyMeasurableAtFilter
        (s := Set.Ioo (-((m : ℝ) + 1 / 2)) ((m : ℝ) + 1 / 2))
        isOpen_Ioo (fun y hy ↦ hg_cont.continuousAt (Icc_mem_nhds hy.1 hy.2))) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint_t hsm hgt_cont
  let uPts : Fin (m + 1) → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) ^ 2
  have huInj : Set.InjOn uPts (Finset.univ : Finset (Fin (m + 1))) := fun i _ j _ hij ↦ by
    dsimp only [uPts] at hij
    have hi : 0 ≤ (i : ℝ) + 1 / 2 := by positivity
    have hj : 0 ≤ (j : ℝ) + 1 / 2 := by positivity
    have heq : (i : ℝ) + 1 / 2 = (j : ℝ) + 1 / 2 := (sq_eq_sq₀ hi hj).mp hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  let R : ℝ[X] := Lagrange.interpolate Finset.univ uPts
    (fun k ↦ F ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2))
  have hR_deg : R.natDegree ≤ m := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hdeg := Lagrange.degree_interpolate_le
        (r := fun k : Fin (m + 1) ↦ F ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) huInj
      rw [Finset.card_fin, Nat.add_sub_cancel, degree_eq_natDegree hR0] at hdeg
      exact WithBot.coe_le_coe.mp hdeg
  let G : ℝ[X] := X * R.comp (X ^ 2)
  have hG_deg : G.natDegree ≤ 2 * m + 1 := by
    have h1 : (R.comp (X ^ 2)).natDegree ≤ 2 * m := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_X_pow]
      exact (Nat.mul_le_mul_right 2 hR_deg).trans_eq (by ring)
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X]
    omega
  have hG_odd : ∀ x : ℝ, G.eval (-x) = -G.eval x := fun x ↦ by
    simp [G, eval_comp]
  have hG_half : ∀ k : Fin (m + 1), G.eval ((k : ℝ) + 1 / 2) = F ((k : ℝ) + 1 / 2) := fun k ↦ by
    simp only [G, eval_mul, eval_X, eval_comp, eval_pow]
    have hval := Lagrange.eval_interpolate_at_node
      (r := fun k : Fin (m + 1) ↦ F ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2))
      huInj (Finset.mem_univ k)
    change ((k : ℝ) + 1 / 2) * R.eval (uPts k) = _
    rw [hval]
    have hk0 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp
  have hG_int_half : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      G.eval ((j : ℝ) + 1 / 2) = F ((j : ℝ) + 1 / 2) ∧
        G.eval ((j : ℝ) - 1 / 2) = F ((j : ℝ) - 1 / 2) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    constructor
    · by_cases hj0 : 0 ≤ j
      · let k : Fin (m + 1) := ⟨j.toNat, by omega⟩
        have hk : ((k : ℝ) + 1 / 2) = (j : ℝ) + 1 / 2 := by
          have h1 : (k.1 : ℤ) = j := by dsimp [k]; omega
          have h2 : (k.1 : ℝ) = (j : ℝ) := by exact_mod_cast h1
          linarith
        rw [← hk, hG_half k]
      · let k : Fin (m + 1) := ⟨(-j - 1).toNat, by omega⟩
        have hk : -((k : ℝ) + 1 / 2) = (j : ℝ) + 1 / 2 := by
          have h1 : (k.1 : ℤ) = -j - 1 := by dsimp [k]; omega
          have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
          push_cast at h2 ⊢; linarith
        rw [← hk, hG_odd, hG_half k, hF_odd]
    · by_cases hj0 : 0 < j
      · let k : Fin (m + 1) := ⟨(j - 1).toNat, by omega⟩
        have hk : ((k : ℝ) + 1 / 2) = (j : ℝ) - 1 / 2 := by
          have h1 : (k.1 : ℤ) = j - 1 := by dsimp [k]; omega
          have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
          push_cast at h2 ⊢; linarith
        rw [← hk, hG_half k]
      · let k : Fin (m + 1) := ⟨(-j).toNat, by omega⟩
        have hk : -((k : ℝ) + 1 / 2) = (j : ℝ) - 1 / 2 := by
          have h1 : (k.1 : ℤ) = -j := by dsimp [k]; omega
          have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h1
          push_cast at h2 ⊢; linarith
        rw [← hk, hG_odd, hG_half k, hF_odd]
  have havg_g_G : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      BSpline.cellAverage (fun t ↦ (Polynomial.derivative G).eval t) 1 (0 + (j : ℝ) * 1) =
        BSpline.cellAverage g 1 (0 + (j : ℝ) * 1) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hm_lo : -((m : ℝ)) ≤ (j : ℝ) := by exact_mod_cast hj'.1
    have hm_hi : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj'.2
    have hsub_j : Set.Icc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) ⊆ I_0 := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint_g := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (hF_cont.mono hsub_j)
      (fun t ht ↦ hF_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ((hg_cont.mono hsub_j).intervalIntegrable_of_Icc (by linarith))
    have hint_G := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ G.eval t) (f' := fun t ↦ (Polynomial.derivative G).eval t)
      (a := (j : ℝ) - 1 / 2) (b := (j : ℝ) + 1 / 2)
      (fun t _ ↦ G.hasDerivAt t) ((contDiff_poly_eval _ 0).continuous.intervalIntegrable _ _)
    simp only [zero_add, mul_one]
    rw [BSpline.cellAverage_apply, BSpline.cellAverage_apply, inv_one, one_mul, one_mul,
      hint_g, hint_G, (hG_int_half j hj).1, (hG_int_half j hj).2]
  have hG_deriv_deg : (Polynomial.derivative G).natDegree ≤ 2 * m + 1 :=
    (natDegree_derivative_le (p := G)).trans (by omega)
  have hg_approx : cellAvgApprox g 1 m 0 = (Polynomial.derivative G).eval 0 :=
    cellAvgApprox_eq_of_cellAverage_eq m one_ne_zero hG_deriv_deg g 0 havg_g_G
  have hG0_err : -(Polynomial.derivative G).eval 0 = f a - cellAvgApprox f h m a := by
    rw [← hg_approx, ← cellAvgApprox_unit_even_symm hh hf_cont]; ring
  let Q := oddNodalPoly m
  let c : ℝ := (f a - cellAvgApprox f h m a) / (Polynomial.derivative Q).eval 0
  let ψ : ℝ → ℝ := fun t ↦ F t - G.eval t - c * Q.eval t
  let ψd : ℝ → ℝ :=
    fun t ↦ g t - (Polynomial.derivative G).eval t - c * (Polynomial.derivative Q).eval t
  have hψ_cont : ContinuousOn ψ I_0 :=
    hF_cont.sub (contDiff_poly_eval G 0).continuous.continuousOn |>.sub
      (continuous_const.mul (contDiff_poly_eval Q 0).continuous).continuousOn
  have hψ_deriv :
      ∀ t ∈ Set.Ioo (-((m : ℝ) + 1 / 2)) ((m : ℝ) + 1 / 2), HasDerivAt ψ (ψd t) t :=
    fun t ht ↦ ((hF_deriv t ht).sub (G.hasDerivAt t)).sub ((Q.hasDerivAt t).const_mul c)
  have hψd_zero0 : ψd 0 = 0 := by
    have hne : (Polynomial.derivative Q).eval 0 ≠ 0 := oddNodalPoly_deriv_eval_zero_ne m
    simp only [ψd, hg_zero, zero_sub, c, div_mul_cancel₀ _ hne]
    linarith [hG0_err]
  let z : Fin (2 * m + 3) → ℝ := fun i ↦
    if i.1 < m + 1 then (i.1 : ℝ) - ((m : ℝ) + 1 / 2)
    else if i.1 = m + 1 then 0
    else (i.1 : ℝ) - ((m : ℝ) + 3 / 2)
  have hz_mono : StrictMono z := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [z]
    split_ifs with h1 h2 h3 h4
    all_goals try omega
    · have : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr hij'; linarith
    · have : (i.1 : ℝ) ≤ m := by exact_mod_cast (by omega : i.1 ≤ m)
      linarith
    · have : (i.1 : ℝ) + 2 ≤ j.1 := by exact_mod_cast (by omega : i.1 + 2 ≤ j.1)
      linarith
    · have : ((m + 2 : ℕ) : ℝ) ≤ j.1 := by exact_mod_cast (by omega : m + 2 ≤ j.1)
      push_cast at this; linarith
    · have : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr hij'; linarith
  have hz_mem : ∀ i, z i ∈ I_0 := by
    intro i
    simp only [z]
    split_ifs with h1 h2
    · have : (i.1 : ℝ) ≤ m := by exact_mod_cast (by omega : i.1 ≤ m)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · have hlo : ((m + 2 : ℕ) : ℝ) ≤ i.1 := by exact_mod_cast (by omega : m + 2 ≤ i.1)
      have hhi : (i.1 : ℝ) ≤ 2 * m + 2 := by exact_mod_cast (by omega : i.1 ≤ 2 * m + 2)
      push_cast at hlo hhi
      exact ⟨by linarith, by linarith⟩
  have hz_zero : ∀ i, ψ (z i) = 0 := by
    intro i
    simp only [ψ, z]
    split_ifs with h1 h2
    · let k : Fin (m + 1) := ⟨m - i.1, by omega⟩
      have hk : -((k : ℝ) + 1 / 2) = (i.1 : ℝ) - ((m : ℝ) + 1 / 2) := by
        have hcast : (k.1 : ℝ) = (m : ℝ) - (i.1 : ℝ) := by
          exact_mod_cast (by dsimp [k]; omega : (k.1 : ℤ) = m - i.1)
        linarith
      rw [← hk, hF_odd, hG_odd, ← hG_half k, (oddNodalPoly_eval_half m k.1 k.2).2]
      ring
    · rw [hF_zero, show G.eval 0 = 0 by simp [G], oddNodalPoly_eval_zero]; ring
    · let k : Fin (m + 1) := ⟨i.1 - (m + 2), by omega⟩
      have hk : (k : ℝ) + 1 / 2 = (i.1 : ℝ) - ((m : ℝ) + 3 / 2) := by
        have hcast : (k.1 : ℝ) = (i.1 : ℝ) - ((m : ℝ) + 2) := by
          exact_mod_cast (by dsimp [k]; omega : (k.1 : ℤ) = i.1 - (m + 2))
        linarith
      rw [← hk, ← hG_half k, (oddNodalPoly_eval_half m k.1 k.2).1]
      ring
  have hrolle : ∀ i : Fin (2 * m + 2),
      ∃ w ∈ Set.Ioo (z i.castSucc) (z i.succ), ψd w = 0 := by
    intro i
    have hlt : z i.castSucc < z i.succ := hz_mono Fin.castSucc_lt_succ
    have hsub_i : Set.Icc (z i.castSucc) (z i.succ) ⊆ I_0 :=
      Set.Icc_subset_Icc (hz_mem i.castSucc).1 (hz_mem i.succ).2
    refine exists_hasDerivAt_eq_zero hlt (hψ_cont.mono hsub_i)
      ((hz_zero i.castSucc).trans (hz_zero i.succ).symm) fun x hx ↦ ?_
    exact hψ_deriv x ⟨lt_of_le_of_lt (hz_mem i.castSucc).1 hx.1,
      lt_of_lt_of_le hx.2 (hz_mem i.succ).2⟩
  choose w hw_mem hw_zero using hrolle
  have hw_mono : StrictMono w := fun i j hij ↦ by
    have hle : i.succ ≤ j.castSucc := Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hij)
    exact (hw_mem i).2.trans ((hz_mono.monotone hle).trans_lt (hw_mem j).1)
  have hwm_neg : w ⟨m, by omega⟩ < 0 := by
    have h1 := (hw_mem ⟨m, by omega⟩).2
    have hz_m1 : z ⟨m + 1, by omega⟩ = 0 := by simp [z]
    simpa [hz_m1] using h1
  have hwm_pos : 0 < w ⟨m + 1, by omega⟩ := by
    have h1 := (hw_mem ⟨m + 1, by omega⟩).1
    have hz_m1 : z ⟨m + 1, by omega⟩ = 0 := by simp [z]
    simpa [hz_m1] using h1
  let w' : Fin (2 * m + 3) → ℝ := fun i ↦
    if hi1 : i.1 < m + 1 then w ⟨i.1, by omega⟩
    else if hi2 : i.1 = m + 1 then 0
    else w ⟨i.1 - 1, by omega⟩
  have hw'_mono : StrictMono w' := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [w']
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hw_mono (Fin.mk_lt_mk.mpr hij')
    · exact (hw_mono.monotone (Fin.mk_le_mk.mpr (by omega : i.1 ≤ m))).trans_lt hwm_neg
    · exact ((hw_mono.monotone (Fin.mk_le_mk.mpr (by omega : i.1 ≤ m))).trans_lt
        hwm_neg).trans hwm_pos |>.trans_le
        (hw_mono.monotone (Fin.mk_le_mk.mpr (by omega : m + 1 ≤ j.1 - 1)))
    · omega
    · omega
    · exact hwm_pos.trans_le (hw_mono.monotone (Fin.mk_le_mk.mpr (by omega : m + 1 ≤ j.1 - 1)))
    · omega
    · omega
    · exact hw_mono (Fin.mk_lt_mk.mpr (by omega))
  have hw'_mem : ∀ i, w' i ∈ I_0 := fun i ↦ by
    simp only [w']
    split_ifs with h1 h2
    · exact ⟨(hz_mem _).1.trans (hw_mem _).1.le, (hw_mem _).2.le.trans (hz_mem _).2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨(hz_mem _).1.trans (hw_mem _).1.le, (hw_mem _).2.le.trans (hz_mem _).2⟩
  have hw'_zero : ∀ i, ψd (w' i) = 0 := fun i ↦ by
    simp only [w']
    split_ifs with h1 h2
    · exact hw_zero _
    · exact hψd_zero0
    · exact hw_zero _
  have hψd_cd : ContDiffOn ℝ (2 * m + 2) ψd I_0 :=
    (hg_cd.sub (contDiff_poly_eval _ _).contDiffOn).sub
      (contDiffOn_const.mul (contDiff_poly_eval _ _).contDiffOn)
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_iteratedDerivWithin_eq_zero_of_zeros hI0 (2 * m + 2)
    hψd_cd w' hw'_mono hw'_mem hw'_zero
  have ht₀_I0 : t₀ ∈ I_0 := Set.Icc_subset_Icc (hw'_mem 0).1 (hw'_mem (Fin.last _)).2 ht₀_mem
  have hcd_poly_G : ContDiffOn ℝ (2 * m + 2) (fun t ↦ (Polynomial.derivative G).eval t) I_0 :=
    (contDiff_poly_eval _ _).contDiffOn
  have hcd_poly_Q :
      ContDiffOn ℝ (2 * m + 2) (fun t ↦ c * (Polynomial.derivative Q).eval t) I_0 :=
    contDiffOn_const.mul (contDiff_poly_eval _ _).contDiffOn
  have hG_der0 :
      iteratedDerivWithin (2 * m + 2) (fun t ↦ (Polynomial.derivative G).eval t) I_0 t₀ = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huI0 ((contDiff_poly_eval _ _).contDiffAt) ht₀_I0]
    have hn1 : ∀ k : ℕ, ∀ P : ℝ[X], P.natDegree < k → (Polynomial.derivative^[k] P) = 0 := by
      intro k; induction k with
      | zero => intro _ hk; omega
      | succ k ih =>
        intro P hk; rw [Function.iterate_succ_apply]
        rcases Nat.eq_zero_or_pos P.natDegree with hP0 | hPpos
        · rw [eq_C_of_natDegree_eq_zero hP0, derivative_C]; simp
        · exact ih P.derivative (Nat.lt_of_lt_of_le (natDegree_derivative_lt hPpos.ne') (by omega))
    rw [iteratedDeriv_poly_eq_derivative_iter,
      hn1 _ _ (by omega : (Polynomial.derivative G).natDegree < 2 * m + 2), eval_zero]
  have hQ_der :
      iteratedDerivWithin (2 * m + 2) (fun t ↦ (Polynomial.derivative Q).eval t) I_0 t₀ =
        ((2 * m + 3).factorial : ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huI0 ((contDiff_poly_eval _ _).contDiffAt) ht₀_I0]
    let dQ_monic : ℝ[X] := X ^ (2 * m + 2) +
      C (((2 * m + 3 : ℕ) : ℝ)⁻¹) * Polynomial.derivative (Q - X ^ (2 * m + 3))
    have hdQ_eq : (fun t ↦ (Polynomial.derivative Q).eval t) =
        fun t ↦ ((2 * m + 3 : ℕ) : ℝ) * dQ_monic.eval t := by
      ext t
      have h1 : Q = X ^ (2 * m + 3) + (Q - X ^ (2 * m + 3)) := by ring
      conv_lhs => rw [h1, derivative_add, derivative_X_pow]
      simp only [dQ_monic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have hne : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 * m + 3 - 1 = 2 * m + 2 by omega]; field_simp
    have hQm : Q.Monic := oddNodalPoly_monic m
    have hQdeg : Q.natDegree = 2 * m + 3 := oddNodalPoly_natDegree m
    have hR_deg : (Q - X ^ (2 * m + 3)).natDegree ≤ 2 * m + 2 := by
      by_cases h0 : Q - X ^ (2 * m + 3) = 0
      · simp [h0]
      · have hdeg : (Q - X ^ (2 * m + 3)).degree < Q.degree := degree_sub_lt_left
          (by rw [degree_eq_natDegree hQm.ne_zero, hQdeg, degree_X_pow])
          hQm.ne_zero (by rw [hQm.leadingCoeff, leadingCoeff_X_pow])
        rw [degree_eq_natDegree hQm.ne_zero, hQdeg, degree_eq_natDegree h0] at hdeg
        have hlt : (Q - X ^ (2 * m + 3)).natDegree < 2 * m + 3 := WithBot.coe_lt_coe.mp hdeg
        omega
    have hrem_deg : (C (((2 * m + 3 : ℕ) : ℝ)⁻¹) *
        Polynomial.derivative (Q - X ^ (2 * m + 3))).natDegree < 2 * m + 2 :=
      natDegree_mul_le.trans_lt
        (by rw [natDegree_C, zero_add]; exact (natDegree_derivative_le _).trans_lt (by omega))
    have hdQm : dQ_monic.Monic :=
      monic_X_pow_add (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hrem_deg))
    have hdQdeg : dQ_monic.natDegree = 2 * m + 2 := by
      dsimp only [dQ_monic]
      rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hrem_deg),
        natDegree_X_pow]
    have hfac : ((2 * m + 3).factorial : ℝ) =
        ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ (2 * m + 2)]
      push_cast; ring
    rw [hdQ_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_monic_eq_factorial hdQm hdQdeg t₀, hfac]
  have hg_der : iteratedDerivWithin (2 * m + 2) g I_0 t₀ =
      h ^ (2 * m + 2) *
        ((iteratedDerivWithin (2 * m + 2) f Ω (a + h * t₀) +
          iteratedDerivWithin (2 * m + 2) f Ω (a - h * t₀)) / 2) := by
    have h1_cd : ContDiffOn ℝ (2 * m + 2) (fun t ↦ f (a + h * t)) I_0 :=
      hf_Im.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmap_pos
    have h2_cd : ContDiffOn ℝ (2 * m + 2) (fun t ↦ f (a + (-h) * t)) I_0 :=
      hf_Im.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmap_neg
    have h1_der :=
      iteratedDerivWithin_comp_affine huIm huI0 a h hmap_pos (2 * m + 2) hf_Im t₀ ht₀_I0
    have h2_der :=
      iteratedDerivWithin_comp_affine huIm huI0 a (-h) hmap_neg (2 * m + 2) hf_Im t₀ ht₀_I0
    have hneg_pow : (-h) ^ (2 * m + 2) = h ^ (2 * m + 2) :=
      Even.neg_pow ⟨m + 1, by ring⟩ h
    have hsub1 : iteratedDerivWithin (2 * m + 2) f I_m (a + h * t₀) =
        iteratedDerivWithin (2 * m + 2) f Ω (a + h * t₀) :=
      iteratedDerivWithin_eq_of_Icc_subset hIm hsub hΩ hf le_rfl (hmap_pos ht₀_I0)
    have hsub2 : iteratedDerivWithin (2 * m + 2) f I_m (a - h * t₀) =
        iteratedDerivWithin (2 * m + 2) f Ω (a - h * t₀) := by
      simpa only [neg_mul, ← sub_eq_add_neg] using
        iteratedDerivWithin_eq_of_Icc_subset hIm hsub hΩ hf le_rfl (hmap_neg ht₀_I0)
    have hsplit_g : iteratedDerivWithin (2 * m + 2) g I_0 t₀ =
        iteratedDerivWithin (2 * m + 2)
          (fun t ↦ (f (a + h * t) + f (a + (-h) * t)) / 2) I_0 t₀ := by
      have hge : g = fun t ↦ (f (a + h * t) + f (a + (-h) * t)) / 2 - f a := by
        ext t; simp only [g, neg_mul, ← sub_eq_add_neg]
      conv_lhs => rw [hge]
      rw [show (fun t ↦ (f (a + h * t) + f (a + (-h) * t)) / 2 - f a) =
          (fun t ↦ (f (a + h * t) + f (a + (-h) * t)) / 2) - fun _ ↦ f a from rfl,
        iteratedDerivWithin_sub ht₀_I0 huI0
          (((h1_cd.add h2_cd).div_const 2) t₀ ht₀_I0) (contDiffOn_const t₀ ht₀_I0),
        iteratedDerivWithin_const]
      rw [ite_eq_right (show (2 * m + 2 : ℕ) ≠ 0 by omega), sub_zero]
    rw [hsplit_g, show (fun t ↦ (f (a + h * t) + f (a + (-h) * t)) / 2) =
        fun t ↦ (1 / 2 : ℝ) * (f (a + h * t) + f (a + (-h) * t)) from funext fun t ↦ by ring,
      iteratedDerivWithin_const_mul_field,
      show (fun t ↦ f (a + h * t) + f (a + (-h) * t)) =
        (fun t ↦ f (a + h * t)) + (fun t ↦ f (a + (-h) * t)) from rfl,
      iteratedDerivWithin_add ht₀_I0 huI0 (h1_cd t₀ ht₀_I0) (h2_cd t₀ ht₀_I0),
      h1_der, h2_der, hneg_pow, hsub1]
    rw [show a + -h * t₀ = a - h * t₀ by ring, hsub2]
    ring
  have hψd_split : iteratedDerivWithin (2 * m + 2) ψd I_0 t₀ =
      iteratedDerivWithin (2 * m + 2) g I_0 t₀ -
        c * ((2 * m + 3).factorial : ℝ) := by
    have h1 : iteratedDerivWithin (2 * m + 2) ψd I_0 t₀ =
        iteratedDerivWithin (2 * m + 2) (fun t ↦ g t - (Polynomial.derivative G).eval t) I_0 t₀ -
          iteratedDerivWithin (2 * m + 2)
            (fun t ↦ c * (Polynomial.derivative Q).eval t) I_0 t₀ := by
      rw [show ψd = (fun t ↦ g t - (Polynomial.derivative G).eval t) -
          (fun t ↦ c * (Polynomial.derivative Q).eval t) from rfl]
      exact iteratedDerivWithin_sub ht₀_I0 huI0 ((hg_cd.sub hcd_poly_G) t₀ ht₀_I0)
        (hcd_poly_Q t₀ ht₀_I0)
    have h2 : iteratedDerivWithin (2 * m + 2)
          (fun t ↦ g t - (Polynomial.derivative G).eval t) I_0 t₀ =
        iteratedDerivWithin (2 * m + 2) g I_0 t₀ -
          iteratedDerivWithin (2 * m + 2) (fun t ↦ (Polynomial.derivative G).eval t) I_0 t₀ := by
      rw [show (fun t ↦ g t - (Polynomial.derivative G).eval t) =
          g - (fun t ↦ (Polynomial.derivative G).eval t) from rfl]
      exact iteratedDerivWithin_sub ht₀_I0 huI0 (hg_cd t₀ ht₀_I0) (hcd_poly_G t₀ ht₀_I0)
    rw [h1, h2, hG_der0, sub_zero, iteratedDerivWithin_const_mul_field, hQ_der]
  have hcomb : f a - cellAvgApprox f h m a = (cellAvgCoeff (m + 1) : ℝ) *
      ((iteratedDerivWithin (2 * m + 2) f Ω (a + h * t₀) +
        iteratedDerivWithin (2 * m + 2) f Ω (a - h * t₀)) / 2) * h ^ (2 * m + 2) := by
    have h0 : iteratedDerivWithin (2 * m + 2) g I_0 t₀ = c * ((2 * m + 3).factorial : ℝ) := by
      linarith [ht₀_eq, hψd_split]
    rw [hg_der] at h0
    have hQc : (Polynomial.derivative Q).eval 0 =
        ((2 * m + 3).factorial : ℝ) * (cellAvgCoeff (m + 1) : ℝ) :=
      oddNodalPoly_deriv_eval_zero_eq m
    have hQne : (Polynomial.derivative Q).eval 0 ≠ 0 := oddNodalPoly_deriv_eval_zero_ne m
    have hca : f a - cellAvgApprox f h m a = c * (Polynomial.derivative Q).eval 0 := by
      simp only [c]; field_simp
    have hca_mul : f a - cellAvgApprox f h m a =
        (cellAvgCoeff (m + 1) : ℝ) * (c * ((2 * m + 3).factorial : ℝ)) := by
      rw [hca, hQc]; ring
    rw [hca_mul, ← h0]
    ring
  let D2 : ℝ → ℝ := iteratedDerivWithin (2 * m + 2) f Ω
  have hD2_cont : ContinuousOn D2 I_m := (hf.continuousOn_iteratedDerivWithin le_rfl hΩ).mono hsub
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, ⟨by nlinarith, by nlinarith⟩⟩ hD2_cont
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, ⟨by nlinarith, by nlinarith⟩⟩ hD2_cont
  have havg_mem : (D2 (a + h * t₀) + D2 (a - h * t₀)) / 2 ∈ Set.Icc (D2 x_min) (D2 x_max) := by
    have hp : a + h * t₀ ∈ I_m := hmap_pos ht₀_I0
    have hn : a - h * t₀ ∈ I_m := by simpa only [neg_mul, ← sub_eq_add_neg] using hmap_neg ht₀_I0
    have hmin_p : D2 x_min ≤ D2 (a + h * t₀) := hx_min hp
    have hmin_n : D2 x_min ≤ D2 (a - h * t₀) := hx_min hn
    have hmax_p : D2 (a + h * t₀) ≤ D2 x_max := hx_max hp
    have hmax_n : D2 (a - h * t₀) ≤ D2 x_max := hx_max hn
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := isPreconnected_Icc.intermediate_value hx_min_mem hx_max_mem
    hD2_cont havg_mem
  exact ⟨ξ, hξ_mem, by rw [hcomb, ← hξ_eq]⟩

/-- Sharp 1D cell-average reconstruction error bound given an explicit derivative bound on the
cell neighborhood. -/
theorem cellAvgApprox_error_bound_of_le (m : ℕ) {f : ℝ → ℝ} {Ω : Set ℝ} {a h C : ℝ}
    (hh : 0 < h)
    (hsub : Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω)
    (hC : ∀ y ∈ Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h),
      |iteratedDerivWithin (2 * m + 2) f Ω y| ≤ C) :
    |f a - cellAvgApprox f h m a| ≤
      |(cellAvgCoeff (m + 1) : ℝ)| * C * h ^ (2 * m + 2) := by
  obtain ⟨ξ, hξ, heq⟩ := cellAvgApprox_error_eq_iteratedDeriv m hh hsub hΩ hf
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hC ξ hξ) (abs_nonneg _)) (pow_nonneg hh.le _)

/-- Repaired 1D cell-average error formula (Proposition 2.4):
replaces `[a - m * h, a + m * h] ⊆ Ω` with `[a - (m + 1/2) * h, a + (m + 1/2) * h] ⊆ Ω`. -/
theorem cellAvgApprox_error_bound (m : ℕ) {f : ℝ → ℝ} {c d a h : ℝ}
    (hh : 0 < h)
    (hsub : Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h) ⊆ Set.Icc c d)
    (hf : ContDiffOn ℝ (2 * m + 2) f (Set.Icc c d)) :
    |f a - cellAvgApprox f h m a| ≤
      |(cellAvgCoeff (m + 1) : ℝ)| *
        sSup ((fun x ↦ |iteratedDerivWithin (2 * m + 2) f (Set.Icc c d) x|) '' Set.Icc c d) *
        h ^ (2 * m + 2) := by
  have hcd : c < d := by
    have h1 := hsub ⟨le_rfl, by nlinarith⟩
    have h2 := hsub ⟨by nlinarith, le_rfl⟩
    nlinarith [h1.1, h2.2]
  have hΩ : UniqueDiffOn ℝ (Set.Icc c d) := uniqueDiffOn_Icc hcd
  have hcont : ContinuousOn (fun x ↦ |iteratedDerivWithin (2 * m + 2) f (Set.Icc c d) x|)
      (Set.Icc c d) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl hΩ).abs
  have hbdd : BddAbove ((fun x ↦ |iteratedDerivWithin (2 * m + 2) f (Set.Icc c d) x|) ''
      Set.Icc c d) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine cellAvgApprox_error_bound_of_le m hh hsub hΩ hf fun y hy ↦ ?_
  exact le_csSup hbdd ⟨y, hsub hy, rfl⟩

/-- Asymptotic `O(h^{2m+2})` convergence of `cellAvgApprox` (Eq. (20)). -/
theorem cellAvgApprox_isBigO (m : ℕ) {f : ℝ → ℝ} {Ω : Set ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hsub : Set.Icc (a - ((m : ℝ) + 1 / 2) * δ) (a + ((m : ℝ) + 1 / 2) * δ) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω) :
    (fun h ↦ f a - cellAvgApprox f h m a) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * m + 2)) := by
  let I_δ : Set ℝ := Set.Icc (a - ((m : ℝ) + 1 / 2) * δ) (a + ((m : ℝ) + 1 / 2) * δ)
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨by nlinarith, by nlinarith⟩⟩
    ((hf.continuousOn_iteratedDerivWithin le_rfl hΩ).abs.mono hsub)
  let K : ℝ := |(cellAvgCoeff (m + 1) : ℝ)| * |iteratedDerivWithin (2 * m + 2) f Ω x_max|
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hsub_h : Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h) ⊆ I_δ :=
    fun y hy ↦ ⟨by nlinarith [hh.2, hy.1], by nlinarith [hh.2, hy.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.1.le (2 * m + 2)), K] using
    cellAvgApprox_error_bound_of_le m hh.1 (hsub_h.trans hsub) hΩ hf fun y hy ↦ hx_max (hsub_h hy)

/-- Order `O(h^{12})` approximation for the `m = 5` example (Example 2.1). -/
theorem cellAvgApprox_five_error {f : ℝ → ℝ} {Ω : Set ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hsub : Set.Icc (a - (11 / 2 : ℝ) * δ) (a + (11 / 2 : ℝ) * δ) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ 12 f Ω) :
    (fun h ↦ f a - cellAvgApprox f h 5 a) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 12) := by
  have hsub' : Set.Icc (a - (((5 : ℕ) : ℝ) + 1 / 2) * δ)
      (a + (((5 : ℕ) : ℝ) + 1 / 2) * δ) ⊆ Ω := by
    simpa only [Nat.cast_ofNat, show (5 : ℝ) + 1 / 2 = 11 / 2 by norm_num] using hsub
  simpa using cellAvgApprox_isBigO 5 hδ hsub' hΩ hf

private lemma hasDerivAt_posPart_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ (k + 2)) ((k + 2 : ℝ) * (max 0 x) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEq : (fun t : ℝ ↦ (max 0 t) ^ (k + 2)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      rw [max_eq_left ht.le, zero_pow (by omega)]
    rw [max_eq_left hx.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq hEq
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ,
        ‖t⁻¹ • ((max 0 (0 + t)) ^ (k + 2) - (max 0 (0 : ℝ)) ^ (k + 2))‖ ≤ |t| ^ (k + 1) := by
      intro t
      rw [zero_add, max_self, zero_pow (by omega), sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv]
      by_cases ht : t = 0
      · subst ht; simp
      · have hm : |max 0 t| ≤ |t| := abs_le.mpr ⟨by linarith [le_max_left 0 t, abs_nonneg t],
          max_le (abs_nonneg t) (le_abs_self t)⟩
        calc
          |t|⁻¹ * |(max 0 t) ^ (k + 2)| = |t|⁻¹ * |max 0 t| ^ (k + 2) := by rw [abs_pow]
          _ ≤ |t|⁻¹ * |t| ^ (k + 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hm _) (inv_nonneg.mpr (abs_nonneg _))
          _ = |t| ^ (k + 1) := by
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    have htend : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ |t| ^ (k + 1) := continuous_abs.pow (k + 1)
      simpa only [abs_zero, zero_pow (by omega : k + 1 ≠ 0)] using
        (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbd htend)
  · have hEq : (fun t : ℝ ↦ (max 0 t) ^ (k + 2)) =ᶠ[𝓝 x] fun t ↦ t ^ (k + 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [max_eq_right ht.le]
    rw [max_eq_right hx.le]
    simpa [Nat.cast_add, Nat.cast_ofNat] using
      (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq hEq

private lemma contDiff_posPart_pow : ∀ k : ℕ, ContDiff ℝ k (fun x : ℝ ↦ (max 0 x) ^ (k + 1))
  | 0 => by
    rw [Nat.cast_zero, contDiff_zero]
    fun_prop
  | k + 1 => by
    have ih := contDiff_posPart_pow k
    have hdiff : Differentiable ℝ (fun x : ℝ ↦ (max 0 x) ^ (k + 2)) :=
      fun x ↦ (hasDerivAt_posPart_pow k x).differentiableAt
    have hder : deriv (fun x : ℝ ↦ (max 0 x) ^ (k + 2)) =
        fun x ↦ ((k + 2 : ℕ) : ℝ) * (max 0 x) ^ (k + 1) := by
      ext x; simpa [Nat.cast_add, Nat.cast_ofNat] using (hasDerivAt_posPart_pow k x).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun hk ↦ absurd hk (by simp), ?_⟩
    rw [hder]
    exact contDiff_const.mul ih

/-- Discrepancy #1 counterexample (Proposition 2.4, line 298): under the paper's literal
condition `[a - m * h, a + m * h] ⊆ Ω` (here `[-1, 1] ⊆ [-1, 1]` for `m = 1, a = 0, h = 1`),
`f(x) = (max 0 (x - 1))^5 + (max 0 (-x - 1))^5` is globally `C^4` and vanishes identically on `Ω`,
giving a zero RHS bound while `|f 0 - cellAvgApprox f 1 1 0| = 1 / 4608 > 0`. -/
theorem exists_cellAvgApprox_erratum_counterexample :
    ∃ (m : ℕ) (a h c d : ℝ) (f : ℝ → ℝ),
      1 ≤ m ∧ 0 < h ∧ c < d ∧
      Set.Icc (a - (m : ℝ) * h) (a + (m : ℝ) * h) ⊆ Set.Icc c d ∧
      ContDiff ℝ (2 * m + 2) f ∧
      ContDiffOn ℝ (2 * m + 2) f (Set.Icc c d) ∧
      (∀ x ∈ Set.Icc c d, iteratedDerivWithin (2 * m + 2) f (Set.Icc c d) x = 0) ∧
      |(cellAvgCoeff (m + 1) : ℝ)| *
          sSup ((fun x ↦ |iteratedDerivWithin (2 * m + 2) f (Set.Icc c d) x|) '' Set.Icc c d) *
          h ^ (2 * m + 2) <
        |f a - cellAvgApprox f h m a| := by
  let f : ℝ → ℝ := fun x ↦ (max 0 (x - 1)) ^ 5 + (max 0 (-x - 1)) ^ 5
  have hf_cd : ContDiff ℝ 4 f := by
    have h5 := contDiff_posPart_pow 4
    have h1 : ContDiff ℝ 4 (fun x : ℝ ↦ (max 0 (x - 1)) ^ 5) :=
      h5.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ 4 (fun x : ℝ ↦ (max 0 (-x - 1)) ^ 5) :=
      h5.comp (contDiff_id.neg.sub contDiff_const)
    exact h1.add h2
  have hf_zero_Icc : Set.EqOn f (fun _ ↦ 0) (Set.Icc (-1 : ℝ) 1) := by
    intro x hx
    simp only [f, max_eq_left (by linarith [hx.2] : x - 1 ≤ 0),
      max_eq_left (by linarith [hx.1] : -x - 1 ≤ 0)]
    norm_num
  have hder_zero : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      iteratedDerivWithin 4 f (Set.Icc (-1 : ℝ) 1) x = 0 := fun x hx ↦ by
    rw [iteratedDerivWithin_congr hf_zero_Icc hx, iteratedDerivWithin_const,
      ite_eq_right fun h ↦ absurd h (by norm_num)]
  have hsSup_zero :
      sSup ((fun x ↦ |iteratedDerivWithin 4 f (Set.Icc (-1 : ℝ) 1) x|) ''
        Set.Icc (-1 : ℝ) 1) = 0 := by
    have himg : (fun x ↦ |iteratedDerivWithin 4 f (Set.Icc (-1 : ℝ) 1) x|) ''
        Set.Icc (-1 : ℝ) 1 = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hder_zero x hx, abs_zero]
      · rintro rfl
        exact ⟨0, ⟨by norm_num, by norm_num⟩,
          by rw [hder_zero 0 ⟨by norm_num, by norm_num⟩, abs_zero]⟩
    rw [himg, csSup_singleton]
  have hf_cont : Continuous f := hf_cd.continuous
  have havg0 : BSpline.cellAverage f 1 0 = 0 := by
    rw [BSpline.cellAverage_apply, inv_one, one_mul, zero_sub, zero_add]
    have hcon :
        ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x = ∫ _ in (-(1 / 2) : ℝ)..(1 / 2), (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact hf_zero_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hcon, intervalIntegral.integral_zero]
  have havg1 : BSpline.cellAverage f 1 1 = 1 / 384 := by
    rw [BSpline.cellAverage_apply, inv_one, one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (1 - 1 / 2) 1) (hf_cont.intervalIntegrable 1 (1 + 1 / 2))]
    have hi1 : ∫ x in (1 - 1 / 2 : ℝ)..1, f x = 0 := by
      have hcon : ∫ x in (1 - 1 / 2 : ℝ)..1, f x = ∫ _ in (1 - 1 / 2 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          exact hf_zero_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hcon, intervalIntegral.integral_zero]
    have hi2 :
        ∫ x in (1 : ℝ)..(1 + 1 / 2), f x = ∫ x in (1 : ℝ)..(1 + 1 / 2), (x - 1) ^ 5 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [f, max_eq_right (by linarith [hx.1] : 0 ≤ x - 1),
        max_eq_left (by linarith [hx.1] : -x - 1 ≤ 0)]
      norm_num
    rw [hi1, zero_add, hi2, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 5) 1,
      integral_pow]
    norm_num
  have havg_neg1 : BSpline.cellAverage f 1 (-1) = 1 / 384 := by
    rw [BSpline.cellAverage_apply, inv_one, one_mul]
    have hn := intervalIntegral.integral_comp_neg f (a := (-1 - 1 / 2 : ℝ)) (b := -1 + 1 / 2)
    have hsym : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
      simp only [f, neg_neg, add_comm]
    simp_rw [hsym] at hn
    rw [show -(-1 + 1 / 2 : ℝ) = 1 - 1 / 2 by ring,
      show -(-1 - 1 / 2 : ℝ) = 1 + 1 / 2 by ring] at hn
    rw [hn]
    simpa [BSpline.cellAverage_apply] using havg1
  have hdiff0 : centralEvenDiff (BSpline.cellAverage f 1) 1 0 0 = 0 := by
    rw [centralEvenDiff_zero_order, havg0]
  have hdiff1 : centralEvenDiff (BSpline.cellAverage f 1) 1 1 0 = 1 / 192 := by
    rw [centralEvenDiff_eq_Icc]
    simp only [zero_add, mul_one, Nat.cast_one]
    have hIcc : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
    rw [havg_neg1, havg0, havg1]
    norm_num
  have happrox : cellAvgApprox f 1 1 0 = -1 / 4608 := by
    rw [cellAvgApprox_apply, Finset.sum_range_succ, Finset.sum_range_one,
      cellAvgCoeff_zero, hdiff0, hdiff1, cellAvgCoeff_one_to_five.1]
    norm_num
  refine ⟨1, 0, 1, -1, 1, f, le_rfl, one_pos, by norm_num, ?_, hf_cd, hf_cd.contDiffOn,
    hder_zero, ?_⟩
  · intro x hx; simpa using hx
  · rw [hsSup_zero, mul_zero, zero_mul, happrox]
    have hf0 : f 0 = 0 := hf_zero_Icc ⟨by norm_num, by norm_num⟩
    rw [hf0]
    norm_num

/-- Non-vacuity witness verifying that all standing and repaired containment hypotheses of
`cellAvgApprox_error_bound` hold jointly on `f(x) = x ^ 4` over `Ω = [-2, 2]`. -/
theorem exists_cellAvgApprox_nonvacuity :
    ∃ (m : ℕ) (a h c d : ℝ) (f : ℝ → ℝ),
      1 ≤ m ∧ 0 < h ∧ c < d ∧
      Set.Icc (a - ((m : ℝ) + 1 / 2) * h) (a + ((m : ℝ) + 1 / 2) * h) ⊆ Set.Icc c d ∧
      ContDiffOn ℝ (2 * m + 2) f (Set.Icc c d) ∧
      |f a - cellAvgApprox f h m a| ≤
        |(cellAvgCoeff (m + 1) : ℝ)| *
          sSup ((fun x ↦ |iteratedDerivWithin (2 * m + 2) f (Set.Icc c d) x|) '' Set.Icc c d) *
          h ^ (2 * m + 2) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 4
  have hsub : Set.Icc ((0 : ℝ) - (((1 : ℕ) : ℝ) + 1 / 2) * 1)
      ((0 : ℝ) + (((1 : ℕ) : ℝ) + 1 / 2) * 1) ⊆ Set.Icc (-2 : ℝ) 2 := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf : ContDiffOn ℝ (2 * 1 + 2 : ℕ) f (Set.Icc (-2 : ℝ) 2) := by fun_prop
  refine ⟨1, 0, 1, -2, 2, f, le_rfl, one_pos, by norm_num, hsub, hf, ?_⟩
  exact cellAvgApprox_error_bound 1 one_pos hsub hf

end Papers.arxiv_2112_10119
