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
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2112_10119.CellAvgPoint1D

/-!
# 1D Cell-Average Taylor Expansions and Truncated Central Differences

Formalizes the univariate Taylor-expansion remainder identities of Section 2.1 of
Amat–Levin–Ruiz-Alvarez–Yáñez (`arXiv:2112.10119`): cell-average Taylor expansions
(Eq. (5)) and truncated central-difference error bounds and `O(h^{2m+2})` asymptotics
(Eq. (12), Eq. (13)), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_10119.cellAverage_taylor`: cell-average Taylor expansion (Equation (5)).
* `Papers.arxiv_2112_10119.centralEvenDiff_cellAverage_taylor_bound`,
  `Papers.arxiv_2112_10119.centralEvenDiff_cellAverage_taylor`:
  truncated difference bound and `O(h^{2m+2})` expansion (Equations (12)–(13)).

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`, Section 2.1, lines 140–225):
Equations (5), (12), and (13).
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory Polynomial
open scoped Topology

private lemma neg_one_pow_sub_eq {R : Type*} [Ring R] {r s : ℕ} (hs : s ≤ 2 * r) :
    (-1 : R) ^ (2 * r - s) = (-1 : R) ^ s := by
  have h1 : (-1 : R) ^ (2 * r - s) * (-1 : R) ^ s = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hs, pow_mul]; simp
  have h2 : (-1 : R) ^ s * (-1 : R) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc
    (-1 : R) ^ (2 * r - s) = (-1 : R) ^ (2 * r - s) * ((-1 : R) ^ s * (-1 : R) ^ s) := by
      rw [h2, mul_one]
    _ = ((-1 : R) ^ (2 * r - s) * (-1 : R) ^ s) * (-1 : R) ^ s := by rw [mul_assoc]
    _ = (-1 : R) ^ s := by rw [h1, one_mul]

private lemma sum_central_even_symm {R : Type*} [CommRing R] (r : ℕ) (f : ℤ → R)
    (hf : ∀ j : ℤ, f (-j) = f j) :
    ∑ s ∈ Finset.range (2 * r + 1),
        (-1 : R) ^ s * ((2 * r).choose s : R) * f ((s : ℤ) - (r : ℤ)) =
      (-1 : R) ^ r * ((2 * r).choose r : R) * f 0 +
        2 * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : R) ^ j * ((2 * r).choose j : R) * f ((j : ℤ) - (r : ℤ)) := by
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) (2 * r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  have hunion :
      Finset.range (2 * r + 1) = Finset.range (r + 1) ∪ Finset.Icc (r + 1) (2 * r) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, sub_self]
  have hsymm :
      ∑ s ∈ Finset.range r,
          (-1 : R) ^ s * ((2 * r).choose s : R) * f ((s : ℤ) - (r : ℤ)) =
        ∑ j ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : R) ^ j * ((2 * r).choose j : R) * f ((j : ℤ) - (r : ℤ)) := by
    refine Finset.sum_bij (fun s _ ↦ 2 * r - s)
      (fun s hs ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hs; omega, by omega⟩)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂; omega)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        exact ⟨2 * r - j, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun s hs ↦ by
        have hs' := Finset.mem_range.mp hs
        rw [Nat.choose_symm (by omega), neg_one_pow_sub_eq (by omega)]
        have hsub : (((2 * r - s : ℕ) : ℤ) - (r : ℤ)) = -((s : ℤ) - (r : ℤ)) := by omega
        rw [hsub, hf])
  rw [hsymm]
  ring

private lemma centralEvenDiff_eq_zero_of_odd {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x)
    (h : ℝ) (r : ℕ) : centralEvenDiff g h r 0 = 0 := by
  rw [centralEvenDiff_eq_Icc]
  have hneg :
      ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
            g (0 + (j : ℝ) * h) =
        -(∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
            g (0 + (j : ℝ) * h)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ -j)
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; exact ⟨-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        have hle : (j + (r : ℤ)).toNat ≤ 2 * r := by omega
        have hsub : (-j + (r : ℤ)).toNat = 2 * r - (j + (r : ℤ)).toNat := by omega
        have hp1 : (-1 : ℝ) ^ ((r : ℤ) + (-j)) = (-1 : ℝ) ^ (2 * r - (j + (r : ℤ)).toNat) := by
          rw [show (r : ℤ) + -j = ((2 * r - (j + (r : ℤ)).toNat : ℕ) : ℤ) by omega, zpow_natCast]
        have hp2 : (-1 : ℝ) ^ ((r : ℤ) + j) = (-1 : ℝ) ^ (j + (r : ℤ)).toNat := by
          rw [show (r : ℤ) + j = (((j + (r : ℤ)).toNat : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hsub, Nat.choose_symm hle, hp1, hp2, neg_one_pow_sub_eq hle]
        simp only [zero_add, Int.cast_neg]
        rw [show -(j : ℝ) * h = -((j : ℝ) * h) by ring, hg]; ring)
  linarith

private lemma centralEvenDiff_pow_even_zero (r k : ℕ) (hk : 1 ≤ k) (h : ℝ) :
    centralEvenDiff (fun y ↦ y ^ (2 * k)) h r 0 =
      2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
        (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k) := by
  rw [centralEvenDiff_apply]
  have hsym := sum_central_even_symm (R := ℝ) r (fun j : ℤ ↦ ((j : ℝ) * h) ^ (2 * k))
    (fun j ↦ by simp only [Int.cast_neg, neg_mul, pow_mul, neg_sq])
  simp only [zero_add, Int.cast_sub, Int.cast_natCast, Int.cast_zero, zero_mul,
    zero_pow (by omega : 2 * k ≠ 0), mul_zero] at hsym ⊢
  rw [hsym, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]; ring

private lemma iteratedDerivWithin_eq_of_Icc_subset {f : ℝ → ℝ} {a b : ℝ} {Ω : Set ℝ} {n : ℕ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ Ω) (hΩ : UniqueDiffOn ℝ Ω)
    (hf : ContDiffOn ℝ n f Ω) {k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin k f (Set.Icc a b) x = iteratedDerivWithin k f Ω x := by
  simp only [iteratedDerivWithin]
  congr 1
  exact iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) hΩ
    (hf.of_le (Nat.cast_le.mpr hk)) hx

private lemma iteratedDerivWithin_add_order (l m : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin l (iteratedDerivWithin m f s) s x =
      iteratedDerivWithin (l + m) f s x := by
  rw [iteratedDerivWithin_eq_iterate, show iteratedDerivWithin m f s =
      (fun g ↦ derivWithin g s)^[m] f from funext fun _ ↦ iteratedDerivWithin_eq_iterate,
    ← Function.iterate_add_apply, iteratedDerivWithin_eq_iterate]

private lemma contDiffOn_iteratedDerivWithin {f : ℝ → ℝ} {Ω : Set ℝ} {k q : ℕ}
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (k + q : ℕ) f Ω) :
    ContDiffOn ℝ k (iteratedDerivWithin q f Ω) Ω := by
  induction q generalizing k f with
  | zero => simpa [iteratedDerivWithin_zero] using hf
  | succ q ih =>
    rw [iteratedDerivWithin_succ']
    have hf' : ContDiffOn ℝ ((k + q : ℕ) + 1 : ℕ) f Ω := by
      simpa [Nat.add_assoc] using hf
    exact ih (hf'.derivWithin (m := (k + q : ℕ)) hΩ (by norm_cast))

private lemma cellAverage_sub_pow (a h : ℝ) (hh : 0 < h) (k : ℕ) :
    h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2), (x - a) ^ k =
      if Even k then ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) * h ^ k else 0 := by
  have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) a
    (a := a - h / 2) (b := a + h / 2)
  rw [show a - h / 2 - a = -(h / 2) by ring, show a + h / 2 - a = h / 2 by ring] at hsub
  rw [hsub, integral_pow]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨t, rfl⟩ hnot),
      Odd.neg_pow ⟨t, by omega⟩, sub_neg_eq_add]
    have : h ≠ 0 := hh.ne'
    have : ((t + t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_succ']; push_cast; field_simp; ring
  · rw [ite_eq_right_iff.mpr (fun ⟨u, hu⟩ ↦ by omega), Even.neg_pow ⟨t + 1, by omega⟩,
      sub_self, zero_div, mul_zero]

/-- Cell-average Taylor expansion with integral mean-value remainder (Eq. (5)). -/
theorem cellAverage_taylor {f : ℝ → ℝ} {Ω : Set ℝ} {m : ℕ} {a h : ℝ}
    (hh : 0 < h) (hsub : Set.Icc (a - h / 2) (a + h / 2) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω) :
    ∃ ξ ∈ Set.Icc (a - h / 2) (a + h / 2),
      BSpline.cellAverage f h a =
        ∑ t ∈ Finset.range (m + 1),
          ((1 : ℝ) / (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t))) * h ^ (2 * t) *
            iteratedDerivWithin (2 * t) f Ω a +
          ((1 : ℝ) / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))) * h ^ (2 * m + 2) *
            iteratedDerivWithin (2 * m + 2) f Ω ξ := by
  let I : Set ℝ := Set.Icc (a - h / 2) (a + h / 2)
  have hlt : a - h / 2 < a + h / 2 := by linarith
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hfI : ContDiffOn ℝ (2 * m + 2) f I := hf.mono hsub
  let T : ℝ → ℝ := fun x ↦ taylorWithinEval f (2 * m + 1) I a x
  let R : ℝ → ℝ := fun x ↦ f x - T x
  have hT_eq : ∀ x : ℝ, T x = ∑ k ∈ Finset.range (2 * m + 2),
      ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f I a) * (x - a) ^ k := fun x ↦ by
    simp only [T, taylor_within_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hT_cont : Continuous T := by
    rw [funext hT_eq]; fun_prop
  have hT_int : h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2), T x =
      ∑ t ∈ Finset.range (m + 1),
        ((1 : ℝ) / (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t))) * h ^ (2 * t) *
          iteratedDerivWithin (2 * t) f Ω a := by
    simp_rw [hT_eq]
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦
        (Continuous.intervalIntegrable (by fun_prop) _ _)),
      Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (2 * m + 2),
        h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2),
            ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f I a) * (x - a) ^ k =
          if Even k then
            ((1 : ℝ) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ k)) * h ^ k *
              iteratedDerivWithin k f Ω a
          else 0 := fun k hk ↦ by
      have hk_le : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [intervalIntegral.integral_const_mul, mul_left_comm, cellAverage_sub_pow a h hh k]
      split_ifs
      · rw [iteratedDerivWithin_eq_of_Icc_subset hlt hsub hΩ hf (n := 2 * m + 2) (by omega)
            (x := a) ⟨by linarith, by linarith⟩, Nat.factorial_succ]
        have : (k.factorial : ℝ) ≠ 0 := by positivity
        have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have : (2 : ℝ) ^ k ≠ 0 := by positivity
        push_cast; field_simp
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hbij : (∑ t ∈ Finset.range (m + 1),
          ((1 : ℝ) / (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t))) * h ^ (2 * t) *
            iteratedDerivWithin (2 * t) f Ω a) =
        ∑ k ∈ (Finset.range (2 * m + 2)).filter Even,
          ((1 : ℝ) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ k)) * h ^ k *
            iteratedDerivWithin k f Ω a := by
      refine Finset.sum_bij (fun t _ ↦ 2 * t)
        (fun t ht ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), ⟨t, by ring⟩⟩)
        (fun _ _ _ _ heq ↦ by omega)
        (fun k hk ↦ by
          obtain ⟨hk1, ⟨t, rfl⟩⟩ := Finset.mem_filter.mp hk
          rw [Finset.mem_range] at hk1; exact ⟨t, Finset.mem_range.mpr (by omega), by ring⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_filter]
  let g : ℝ → ℝ := iteratedDerivWithin (2 * m + 2) f Ω
  have hg_cont : ContinuousOn g I := (hf.continuousOn_iteratedDerivWithin le_rfl hΩ).mono hsub
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, ⟨by linarith, by linarith⟩⟩ hg_cont
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, ⟨by linarith, by linarith⟩⟩ hg_cont
  have hR_bound : ∀ x ∈ I,
      g x_min * ((x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) ≤ R x ∧
        R x ≤ g x_max * ((x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) := by
    intro x hx
    by_cases hxa : a = x
    · subst hxa; simp [R, T]
    · have hu_sub : Set.uIcc a x ⊆ I := Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx
      obtain ⟨x', hx'mem, hx'eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
        (x := x) (x₀ := a) (n := 2 * m + 1) hxa (hfI.mono hu_sub)
      have hx'I : x' ∈ I := hu_sub ⟨hx'mem.1.le, hx'mem.2.le⟩
      have hIoo_sub : Set.Ioo (a - h / 2) (a + h / 2) ⊆ Ω := Set.Ioo_subset_Icc_self.trans hsub
      have hΩ_nhds : Ω ∈ 𝓝 x' := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨
        lt_of_le_of_lt (le_min (by linarith) hx.1) hx'mem.1,
        lt_of_lt_of_le hx'mem.2 (max_le (by linarith) hx.2)⟩) hIoo_sub
      have hg_eq : iteratedDeriv (2 * m + 2) f x' = g x' :=
        (iteratedDerivWithin_eq_iteratedDeriv hΩ (hf.contDiffAt hΩ_nhds) (hsub hx'I)).symm
      have hT_same : taylorWithinEval f (2 * m + 1) (Set.uIcc a x) a x = T x := by
        simp only [T, taylor_within_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        congr 1; simp only [iteratedDerivWithin]; congr 1
        exact iteratedFDerivWithin_subset hu_sub (uniqueDiffOn_uIcc hxa) huI
          (hfI.of_le (by norm_cast; exact (Finset.mem_range.mp hk).le))
          Set.left_mem_uIcc
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hx'eq
      have hReq : R x = g x' * ((x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) := by
        change f x - T x = _; rw [← hT_same, hx'eq, hg_eq]; ring
      have hpow_nonneg : 0 ≤ (x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) := by
        rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; positivity
      rw [hReq]
      exact ⟨mul_le_mul_of_nonneg_right (hx_min hx'I) hpow_nonneg,
        mul_le_mul_of_nonneg_right (hx_max hx'I) hpow_nonneg⟩
  let w : ℝ := h ^ (2 * m + 2) / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))
  have hw_eq : h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2),
      (x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) = w := by
    rw [intervalIntegral.integral_div, mul_div_assoc',
      cellAverage_sub_pow a h hh (2 * m + 2),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨m + 1, by ring⟩ hnot)]
    have hfac : ((2 * m + 3).factorial : ℝ) =
        ((2 * m + 2 + 1 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have : ((2 * m + 2).factorial : ℝ) ≠ 0 := by positivity
    have : ((2 * m + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : (2 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
    simp only [w, hfac]; field_simp
  have hR_cont : ContinuousOn R I := hfI.continuousOn.sub hT_cont.continuousOn
  have hmono : ∀ c : ℝ,
      (∀ x ∈ I, c * ((x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) ≤ R x) →
        c * w ≤ h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2), R x := by
    intro c hc
    have hc_int : IntervalIntegrable
        (fun x ↦ c * ((x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ))) volume
        (a - h / 2) (a + h / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on hlt.le hc_int
      (hR_cont.intervalIntegrable_of_Icc hlt.le) hc
    rw [intervalIntegral.integral_const_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)
    rw [mul_left_comm, hw_eq] at hmul
    exact hmul
  have hmono_hi :
      h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2), R x ≤ g x_max * w := by
    have hmax_int : IntervalIntegrable
        (fun x ↦ g x_max * ((x - a) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ))) volume
        (a - h / 2) (a + h / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on hlt.le
      (hR_cont.intervalIntegrable_of_Icc hlt.le) hmax_int fun x hx ↦ (hR_bound x hx).2
    rw [intervalIntegral.integral_const_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)
    rwa [mul_left_comm, hw_eq] at hmul
  have hwpos : 0 < w := by positivity
  obtain ⟨ξ, hξI, hξeq⟩ := isPreconnected_Icc.intermediate_value hx_min_mem hx_max_mem hg_cont
    ⟨(le_div_iff₀ hwpos).mpr (hmono (g x_min) fun x hx ↦ (hR_bound x hx).1),
      (div_le_iff₀ hwpos).mpr hmono_hi⟩
  refine ⟨ξ, hξI, ?_⟩
  have hsplit_int : BSpline.cellAverage f h a =
      (h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2), T x) +
        (h⁻¹ * ∫ x in (a - h / 2)..(a + h / 2), R x) := by
    rw [BSpline.cellAverage_apply, ← mul_add,
      ← intervalIntegral.integral_add (hT_cont.intervalIntegrable _ _)
        (hR_cont.intervalIntegrable_of_Icc hlt.le)]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by simp [R]
  have hw_coeff :
      (1 : ℝ) / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2)) * h ^ (2 * m + 2) = w := by
    simp only [w]; ring
  rw [hsplit_int, hT_int, show iteratedDerivWithin (2 * m + 2) f Ω ξ = g ξ from rfl,
    hξeq, hw_coeff, mul_div_cancel₀ _ hwpos.ne']

private lemma taylor_iteratedDerivWithin_bound {f : ℝ → ℝ} {Ω : Set ℝ} {m r t : ℕ}
    (htm : t ≤ m) {a x h C : ℝ} (hh : 0 < h) (hC0 : 0 ≤ C)
    (hdist : |x - a| ≤ (r : ℝ) * h)
    (haI : a ∈ Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h))
    (hxI : x ∈ Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h))
    (hsub : Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω)
    (hC : ∀ y ∈ Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h),
      |iteratedDerivWithin (2 * m + 2) f Ω y| ≤ C) :
    |iteratedDerivWithin (2 * t) f Ω x -
        ∑ l ∈ Finset.range (2 * (m - t) + 2),
          ((l.factorial : ℝ)⁻¹ * (x - a) ^ l) * iteratedDerivWithin (l + 2 * t) f Ω a| ≤
      ((r : ℝ) ^ (2 * (m - t) + 2) / ((2 * (m - t) + 2).factorial : ℝ)) *
        C * h ^ (2 * (m - t) + 2) := by
  by_cases hxa : a = x
  · subst hxa; rw [sub_self, Finset.sum_eq_single 0]
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, zero_add,
        one_mul, sub_self, abs_zero]
      positivity
    · intro l _ hl0; rw [zero_pow hl0, mul_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  · have huI : Set.uIcc a x ⊆ Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h) :=
      Set.uIcc_subset_Icc haI hxI
    have hf_le : ContDiffOn ℝ (2 * (m - t) + 2 + 2 * t : ℕ) f Ω :=
      hf.of_le (by norm_cast; omega)
    have hg_om : ContDiffOn ℝ (2 * (m - t) + 2 : ℕ) (iteratedDerivWithin (2 * t) f Ω) Ω :=
      contDiffOn_iteratedDerivWithin hΩ hf_le
    obtain ⟨x', hx'mem, hx'eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := iteratedDerivWithin (2 * t) f Ω)
        (x := x) (x₀ := a) (n := 2 * (m - t) + 1) hxa
        ((hg_om.mono (huI.trans hsub)).of_le (by norm_cast))
    have hx'I : x' ∈ Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h) :=
      huI ⟨hx'mem.1.le, hx'mem.2.le⟩
    have hIoo_sub : Set.Ioo (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h) ⊆ Ω :=
      Set.Ioo_subset_Icc_self.trans hsub
    have hx'nhds : Ω ∈ 𝓝 x' := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨
      lt_of_le_of_lt (le_min haI.1 hxI.1) hx'mem.1,
      lt_of_lt_of_le hx'mem.2 (max_le haI.2 hxI.2)⟩) hIoo_sub
    rw [show 2 * (m - t) + 1 + 1 = 2 * (m - t) + 2 by omega] at hx'eq
    have hrem_eq : iteratedDeriv (2 * (m - t) + 2) (iteratedDerivWithin (2 * t) f Ω) x' =
        iteratedDerivWithin (2 * m + 2) f Ω x' := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hΩ (hg_om.contDiffAt hx'nhds) (hsub hx'I),
        iteratedDerivWithin_add_order, show 2 * (m - t) + 2 + 2 * t = 2 * m + 2 by omega]
    have hT_eq : taylorWithinEval (iteratedDerivWithin (2 * t) f Ω) (2 * (m - t) + 1)
          (Set.uIcc a x) a x =
        ∑ l ∈ Finset.range (2 * (m - t) + 2),
          ((l.factorial : ℝ)⁻¹ * (x - a) ^ l) * iteratedDerivWithin (l + 2 * t) f Ω a := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [smul_eq_mul]; congr 1; simp only [iteratedDerivWithin]
      rw [iteratedFDerivWithin_subset (huI.trans hsub) (uniqueDiffOn_uIcc hxa) hΩ
        (hg_om.of_le (Nat.cast_le.mpr (by have := Finset.mem_range.mp hl; omega)))
        Set.left_mem_uIcc]
      exact iteratedDerivWithin_add_order l (2 * t) f Ω a
    rw [← hT_eq, hx'eq, hrem_eq, abs_div, abs_mul, abs_pow,
      Nat.abs_cast (2 * (m - t) + 2).factorial]
    have hmul_le : |iteratedDerivWithin (2 * m + 2) f Ω x'| * |x - a| ^ (2 * (m - t) + 2) ≤
        C * ((r : ℝ) * h) ^ (2 * (m - t) + 2) :=
      mul_le_mul (hC x' hx'I) (pow_le_pow_left₀ (abs_nonneg _) hdist _)
        (pow_nonneg (abs_nonneg _) _) hC0
    refine (div_le_div_of_nonneg_right hmul_le (by positivity)).trans_eq ?_
    rw [mul_pow]; ring

private lemma centralEvenDiff_taylor_sum_eq_truncated (f : ℝ → ℝ) (Ω : Set ℝ)
    (a h : ℝ) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ s ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) *
        (∑ t ∈ Finset.range (m + 1),
          ((1 : ℝ) / (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t))) * h ^ (2 * t) *
            ∑ l ∈ Finset.range (2 * (m - t) + 2),
              ((l.factorial : ℝ)⁻¹ * ((((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h) ^ l) *
                iteratedDerivWithin (l + 2 * t) f Ω a) =
      truncatedCellDiff f Ω h m r a := by
  let c_t (t : ℕ) : ℝ := (1 : ℝ) / (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t))
  have hswap1 :
      (∑ s ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) *
          (∑ t ∈ Finset.range (m + 1), c_t t * h ^ (2 * t) *
            ∑ l ∈ Finset.range (2 * (m - t) + 2),
              ((l.factorial : ℝ)⁻¹ * ((((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h) ^ l) *
                iteratedDerivWithin (l + 2 * t) f Ω a)) =
        ∑ t ∈ Finset.range (m + 1), c_t t * h ^ (2 * t) *
          ∑ l ∈ Finset.range (2 * (m - t) + 2),
            ((l.factorial : ℝ)⁻¹ * iteratedDerivWithin (l + 2 * t) f Ω a) *
              centralEvenDiff (fun y ↦ y ^ l) h r 0 := by
    rw [Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpull : ∀ s ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) *
          (c_t t * h ^ (2 * t) * ∑ l ∈ Finset.range (2 * (m - t) + 2),
            ((l.factorial : ℝ)⁻¹ * ((((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h) ^ l) *
              iteratedDerivWithin (l + 2 * t) f Ω a) =
          ∑ l ∈ Finset.range (2 * (m - t) + 2),
            (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * (c_t t * h ^ (2 * t) *
              (((l.factorial : ℝ)⁻¹ * ((((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h) ^ l) *
                iteratedDerivWithin (l + 2 * t) f Ω a)) := fun s _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [centralEvenDiff_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [zero_add]; ring
  rw [hswap1]
  have hinner : ∀ t ∈ Finset.range (m + 1),
      (∑ l ∈ Finset.range (2 * (m - t) + 2),
          ((l.factorial : ℝ)⁻¹ * iteratedDerivWithin (l + 2 * t) f Ω a) *
            centralEvenDiff (fun y ↦ y ^ l) h r 0) =
        ∑ k ∈ Finset.range (m - t + 1),
          if r ≤ k then
            (((2 * k).factorial : ℝ)⁻¹ * iteratedDerivWithin (2 * k + 2 * t) f Ω a) *
              (2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
                (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k))
          else 0 := by
    intro t _
    have hterm : ∀ l ∈ Finset.range (2 * (m - t) + 2),
        ((l.factorial : ℝ)⁻¹ * iteratedDerivWithin (l + 2 * t) f Ω a) *
          centralEvenDiff (fun y ↦ y ^ l) h r 0 =
          if Even l then
            if r ≤ l / 2 then
              ((l.factorial : ℝ)⁻¹ * iteratedDerivWithin (l + 2 * t) f Ω a) *
                (2 * h ^ l * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
                  (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ l)
            else 0
          else 0 := by
      intro l _
      rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨k, rfl⟩ hnot), show (k + k) / 2 = k by omega]
        split_ifs with hrk
        · rw [show k + k = 2 * k by ring, centralEvenDiff_pow_even_zero r k (by omega) h]
        · rw [centralEvenDiff_pow_eval_zero (by omega), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun ⟨u, hu⟩ ↦ by omega),
          centralEvenDiff_eq_zero_of_odd (fun y ↦ Odd.neg_pow ⟨k, rfl⟩ y) h r, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hbij : (∑ k ∈ Finset.range (m - t + 1),
          if r ≤ k then
            (((2 * k).factorial : ℝ)⁻¹ * iteratedDerivWithin (2 * k + 2 * t) f Ω a) *
              (2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
                (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k))
          else 0) =
        ∑ l ∈ (Finset.range (2 * (m - t) + 2)).filter Even,
          if r ≤ l / 2 then
            ((l.factorial : ℝ)⁻¹ * iteratedDerivWithin (l + 2 * t) f Ω a) *
              (2 * h ^ l * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
                (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ l)
          else 0 := by
      refine Finset.sum_bij (fun k _ ↦ 2 * k)
        (fun k hk ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ⟨k, by ring⟩⟩)
        (fun _ _ _ _ heq ↦ by omega)
        (fun l hl ↦ by
          obtain ⟨hl1, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hl
          rw [Finset.mem_range] at hl1; exact ⟨k, Finset.mem_range.mpr (by omega), by ring⟩)
        (fun k _ ↦ by rw [show (2 * k) / 2 = k by omega])
    rw [hbij, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun t ht ↦ by rw [hinner t ht]), truncatedCellDiff_def]
  have hpush : ∀ t ∈ Finset.range (m + 1), c_t t * h ^ (2 * t) *
      ∑ k ∈ Finset.range (m - t + 1), (if r ≤ k then
        (((2 * k).factorial : ℝ)⁻¹ * iteratedDerivWithin (2 * k + 2 * t) f Ω a) *
          (2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
            (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k))
      else 0) =
      ∑ k ∈ Finset.range (m - t + 1), if r ≤ k then c_t t * h ^ (2 * t) *
        ((((2 * k).factorial : ℝ)⁻¹ * iteratedDerivWithin (2 * k + 2 * t) f Ω a) *
          (2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
            (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k)))
      else 0 := fun t _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hpush]
  split_ifs with hrm
  · let F_term (t k : ℕ) : ℝ := c_t t * h ^ (2 * t) *
      ((((2 * k).factorial : ℝ)⁻¹ * iteratedDerivWithin (2 * k + 2 * t) f Ω a) *
        (2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k)))
    have hLHS :
        (∑ t ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - t + 1),
            if r ≤ k then F_term t k else 0) =
          ∑ p ∈ (Finset.range (m + 1)).sigma (fun t ↦ Finset.Icc r (m - t)), F_term p.1 p.2 := by
      have hset : ∀ t, (Finset.range (m - t + 1)).filter (r ≤ ·) = Finset.Icc r (m - t) :=
        fun t ↦ by ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      calc
        (∑ t ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - t + 1),
            if r ≤ k then F_term t k else 0)
          = ∑ t ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc r (m - t), F_term t k := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_filter, hset]
        _ = ∑ p ∈ (Finset.range (m + 1)).sigma (fun t ↦ Finset.Icc r (m - t)),
              F_term p.1 p.2 := Finset.sum_sigma' _ _ _
    change (∑ t ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - t + 1),
        if r ≤ k then F_term t k else 0) = _
    rw [hLHS]
    let G_term (i t : ℕ) : ℝ :=
      (((2 : ℝ) / ((2 : ℝ) ^ (2 * t) * (((2 * t + 1).factorial : ℝ)) *
          (((2 * (i - t)).factorial : ℝ)))) *
        ∑ s ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * ((s : ℝ) - (r : ℝ)) ^ (2 * (i - t))) *
        h ^ (2 * i) * iteratedDerivWithin (2 * i) f Ω a
    calc
      (∑ p ∈ (Finset.range (m + 1)).sigma (fun t ↦ Finset.Icc r (m - t)), F_term p.1 p.2)
        = ∑ q ∈ (Finset.Icc r m).sigma (fun i ↦ Finset.range (i - r + 1)), G_term q.1 q.2 := by
          refine Finset.sum_bij (fun p _ ↦ ⟨p.2 + p.1, p.1⟩)
            (fun p hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega)
            (fun p₁ _ p₂ _ heq ↦ by
              rcases p₁ with ⟨t₁, k₁⟩; rcases p₂ with ⟨t₂, k₂⟩
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
              obtain ⟨hsum, rfl⟩ := heq
              exact ⟨rfl, by omega⟩)
            (fun q hq ↦ by
              rcases q with ⟨i, t⟩
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
              refine ⟨⟨t, i - t⟩,
                by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega, ?_⟩
              dsimp; rw [show i - t + t = i by omega])
            (fun p _ ↦ by
              dsimp only [F_term, G_term, c_t]
              rw [show p.2 + p.1 - p.1 = p.2 by omega,
                show 2 * p.2 + 2 * p.1 = 2 * (p.2 + p.1) by ring,
                show h ^ (2 * (p.2 + p.1)) = h ^ (2 * p.1) * h ^ (2 * p.2) by
                  rw [← pow_add]; ring_nf]
              ring)
      _ = ∑ i ∈ Finset.Icc r m, ∑ t ∈ Finset.range (i - r + 1), G_term i t :=
          (Finset.sum_sigma' _ _ _).symm
      _ = ∑ i ∈ Finset.Icc r m,
            (cellAvgMatEntry i r : ℝ) * h ^ (2 * i) * iteratedDerivWithin (2 * i) f Ω a := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [cellAvgMatEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hi).1 h)]
          push_cast; simp only [Finset.sum_mul, G_term]
  · exact Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun hrk ↦ by
        have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega

/-- Remainder bound between `Δ^{2r} \bar{f}(a)` and `truncatedCellDiff f Ω h m r a`
(Eq. (12)). -/
theorem centralEvenDiff_cellAverage_taylor_bound {f : ℝ → ℝ} {Ω : Set ℝ} {m r : ℕ}
    (hr : 1 ≤ r) {a h C : ℝ} (hh : 0 < h) (hC0 : 0 ≤ C)
    (hsub : Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω)
    (hC : ∀ y ∈ Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h),
      |iteratedDerivWithin (2 * m + 2) f Ω y| ≤ C) :
    |centralEvenDiff (BSpline.cellAverage f h) h r a - truncatedCellDiff f Ω h m r a| ≤
      (2 : ℝ) ^ (2 * r) *
        ((1 / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))) +
          ∑ t ∈ Finset.range (m + 1),
            ((r : ℝ) ^ (2 * (m - t) + 2)) /
              (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t) *
                ((2 * (m - t) + 2).factorial : ℝ))) * C * h ^ (2 * m + 2) := by
  let I_r : Set ℝ := Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h)
  let c_t (t : ℕ) : ℝ := (1 : ℝ) / (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t))
  let pts (s : ℕ) : ℝ := a + (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h
  have hpts_sub : ∀ s ∈ Finset.range (2 * r + 1), Set.Icc (pts s - h / 2) (pts s + h / 2) ⊆ I_r :=
    fun s hs x hx ↦ by
      have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hlo : -((r : ℝ)) ≤ (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) :=
        by exact_mod_cast (by omega : -(r : ℤ) ≤ (s : ℤ) - (r : ℤ))
      have hhi : (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) ≤ (r : ℝ) :=
        by exact_mod_cast (by omega : (s : ℤ) - (r : ℤ) ≤ (r : ℤ))
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  let D : ℕ → ℝ := fun s ↦ ∑ t ∈ Finset.range (m + 1), c_t t * h ^ (2 * t) *
    ∑ l ∈ Finset.range (2 * (m - t) + 2),
      ((l.factorial : ℝ)⁻¹ * (pts s - a) ^ l) * iteratedDerivWithin (l + 2 * t) f Ω a
  have hD_eq : ∑ s ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * D s =
      truncatedCellDiff f Ω h m r a := by
    simpa only [D, pts, add_sub_cancel_left] using
      centralEvenDiff_taylor_sum_eq_truncated f Ω a h m hr
  have hpoint : ∀ s ∈ Finset.range (2 * r + 1),
      |BSpline.cellAverage f h (pts s) - D s| ≤
        ((1 / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))) +
          ∑ t ∈ Finset.range (m + 1), ((r : ℝ) ^ (2 * (m - t) + 2)) /
            (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t) *
              ((2 * (m - t) + 2).factorial : ℝ))) * C * h ^ (2 * m + 2) := by
    intro s hs
    have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    obtain ⟨ξ, hξ, heq⟩ := cellAverage_taylor hh ((hpts_sub s hs).trans hsub) hΩ hf
    have hc_pos : 0 ≤ (1 : ℝ) / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2)) := by
      positivity
    have ha_bd :
        |BSpline.cellAverage f h (pts s) - ∑ t ∈ Finset.range (m + 1),
            c_t t * h ^ (2 * t) * iteratedDerivWithin (2 * t) f Ω (pts s)| ≤
          (1 / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))) * C * h ^ (2 * m + 2) := by
      rw [heq, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg hc_pos,
        abs_of_nonneg (pow_nonneg hh.le _)]
      exact (mul_le_mul_of_nonneg_left (hC ξ (hpts_sub s hs hξ)) (by positivity)).trans_eq
        (by ring)
    have hsum_bd :
        |(∑ t ∈ Finset.range (m + 1), c_t t * h ^ (2 * t) *
            iteratedDerivWithin (2 * t) f Ω (pts s)) - D s| ≤
          (∑ t ∈ Finset.range (m + 1), ((r : ℝ) ^ (2 * (m - t) + 2)) /
            (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t) *
              ((2 * (m - t) + 2).factorial : ℝ))) * C * h ^ (2 * m + 2) := by
      simp only [D, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have htm := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hdist : |pts s - a| ≤ (r : ℝ) * h := by
        have habs : |(((s : ℤ) - (r : ℤ) : ℤ) : ℝ)| ≤ (r : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast (by omega : -(r : ℤ) ≤ (s : ℤ) - (r : ℤ)),
            by exact_mod_cast (by omega : (s : ℤ) - (r : ℤ) ≤ (r : ℤ))⟩
        rw [show pts s - a = (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h by simp [pts], abs_mul,
          abs_of_pos hh]
        exact mul_le_mul_of_nonneg_right habs hh.le
      have hdt := taylor_iteratedDerivWithin_bound htm hh hC0 hdist ⟨by nlinarith, by nlinarith⟩
        (hpts_sub s hs ⟨by linarith, by linarith⟩) hsub hΩ hf hC
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c_t t),
        abs_of_nonneg (pow_nonneg hh.le _)]
      refine (mul_le_mul_of_nonneg_left hdt (by positivity)).trans_eq ?_
      simp only [c_t]
      rw [show h ^ (2 * m + 2) = h ^ (2 * t) * h ^ (2 * (m - t) + 2) by
        rw [← pow_add]; congr 1; omega]; ring
    have hsplit : BSpline.cellAverage f h (pts s) - D s =
        (BSpline.cellAverage f h (pts s) - ∑ t ∈ Finset.range (m + 1),
            c_t t * h ^ (2 * t) * iteratedDerivWithin (2 * t) f Ω (pts s)) +
          ((∑ t ∈ Finset.range (m + 1), c_t t * h ^ (2 * t) *
            iteratedDerivWithin (2 * t) f Ω (pts s)) - D s) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add ha_bd hsum_bd).trans_eq (by ring))
  rw [centralEvenDiff_apply, ← hD_eq, ← Finset.sum_sub_distrib]
  let K0 : ℝ := ((1 / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))) +
    ∑ t ∈ Finset.range (m + 1), ((r : ℝ) ^ (2 * (m - t) + 2)) /
      (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t) *
        ((2 * (m - t) + 2).factorial : ℝ))) * C * h ^ (2 * m + 2)
  calc
    |∑ s ∈ Finset.range (2 * r + 1),
        ((-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * BSpline.cellAverage f h (pts s) -
          (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * D s)|
      ≤ ∑ s ∈ Finset.range (2 * r + 1),
          |(-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * BSpline.cellAverage f h (pts s) -
            (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * D s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range (2 * r + 1), ((2 * r).choose s : ℝ) * K0 := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hpoint s hs) (Nat.cast_nonneg _)
    _ = _ := by
      have hsum_ch :
          ∑ s ∈ Finset.range (2 * r + 1), ((2 * r).choose s : ℝ) = (2 : ℝ) ^ (2 * r) := by
        exact_mod_cast Nat.sum_range_choose (2 * r)
      rw [← Finset.sum_mul, hsum_ch]; simp only [K0]; ring

/-- Asymptotic Taylor expansion of `Δ^{2r} \bar{f}(a)` (Eq. (12), Eq. (13)). -/
theorem centralEvenDiff_cellAverage_taylor {f : ℝ → ℝ} {Ω : Set ℝ} {m r : ℕ}
    (hr : 1 ≤ r) {a δ : ℝ} (hδ : 0 < δ)
    (hsub : Set.Icc (a - ((r : ℝ) + 1 / 2) * δ) (a + ((r : ℝ) + 1 / 2) * δ) ⊆ Ω)
    (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ (2 * m + 2) f Ω) :
    (fun h ↦ centralEvenDiff (BSpline.cellAverage f h) h r a - truncatedCellDiff f Ω h m r a)
      =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * m + 2)) := by
  let I_δ : Set ℝ := Set.Icc (a - ((r : ℝ) + 1 / 2) * δ) (a + ((r : ℝ) + 1 / 2) * δ)
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨by nlinarith, by nlinarith⟩⟩
    ((hf.continuousOn_iteratedDerivWithin le_rfl hΩ).abs.mono hsub)
  let C : ℝ := |iteratedDerivWithin (2 * m + 2) f Ω x_max|
  let K : ℝ := (2 : ℝ) ^ (2 * r) *
    ((1 / (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m + 2))) +
      ∑ t ∈ Finset.range (m + 1), ((r : ℝ) ^ (2 * (m - t) + 2)) /
        (((2 * t + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * t) *
          ((2 * (m - t) + 2).factorial : ℝ))) * C
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hsub_h : Set.Icc (a - ((r : ℝ) + 1 / 2) * h) (a + ((r : ℝ) + 1 / 2) * h) ⊆ I_δ :=
    fun y hy ↦ ⟨by nlinarith [hh.2, hy.1], by nlinarith [hh.2, hy.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.1.le (2 * m + 2)), K] using
    centralEvenDiff_cellAverage_taylor_bound hr hh.1 (abs_nonneg _) (hsub_h.trans hsub) hΩ hf
      fun y hy ↦ hx_max (hsub_h hy)

end Papers.arxiv_2112_10119
