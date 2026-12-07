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
public import Papers.arxiv_2112_10119.CellAvgMultiD
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2112_10119.CellAvgPoint1D
import Papers.arxiv_2112_10119.CellAvgError1D

/-!
# Multivariate Cell-Average Error Bounds, Asymptotics, and Stencil Examples

Formalizes the sharp $k$D and 2D error bounds (Eq. (27), Eq. (66)), `IsBigO` convergence rates,
and the explicit 2D (Eq. (67), Eq. (76)) and 3D (Section 2.2) stencil formulas from
Amat–Levin–Ruiz-Alvarez–Yáñez (`arXiv:2112.10119v1`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_10119.multiCellAvgApprox_error_bound_of_le`,
  `Papers.arxiv_2112_10119.multiCellAvgApprox_isBigO`,
  `Papers.arxiv_2112_10119.cellAvgApprox2D_isBigO`,
  `Papers.arxiv_2112_10119.multiCellAvgApprox_isBigO_uniform`,
  `Papers.arxiv_2112_10119.cellAvgApprox2D_isBigO_uniform`:
  sharp `2 * m l + 2` coordinate error bounds and `IsBigO` asymptotics (Section 2.2 and
  Appendix A).
* `Papers.arxiv_2112_10119.cellAvgApprox2D_ex11_eq`,
  `Papers.arxiv_2112_10119.cellAvgApprox2D_ex21_eq`,
  `Papers.arxiv_2112_10119.cellAvgApprox3D_ex111_eq`:
  explicit 2D (Appendix A) and 3D (Example 2.2) stencil formulas.
* `Papers.arxiv_2112_10119.exists_multiCellAvgApprox_nonvacuity`:
  non-vacuity witness on `f(x, y) = x^4 + y^4`.

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`):
Section 2.2 (lines 374–407, Equation (27) and Example 2.2) and Appendix A (lines 860–1021).

## Formalization notes

In Section 2.2 (lines 377–378) and Appendix A, we supply the normalized `(∏ l, h l)⁻¹` cell
average, the repaired outer half-width box `[s l - (m l + 1/2) h l, s l + (m l + 1/2) h l] ⊆ Ω`,
and the sharp error exponents `2 * m l + 2` (correcting the printed `2m+1` typo in Appendix A).
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory
open scoped Topology

/-! ### 1. Multivariate Error Bounds and Asymptotics (Eq. (27), Eq. (66)) -/

private lemma multiCellAvgApprox_norm_le {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {s h : Fin k → ℝ} {m : Fin k → ℕ} {C : ℝ} (hC : 0 ≤ C) (hh : ∀ l, 0 < h l)
    (hbd : ∀ x ∈ stencilBox s h m, |f x| ≤ C) :
    |multiCellAvgApprox f h m s| ≤
      (∏ l : Fin k, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) * C := by
  have havg_bd : ∀ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (-(m l : ℤ)) (m l : ℤ)),
      |multiCellAverage f h (fun l ↦ s l + (j l : ℝ) * h l)| ≤ C := by
    intro j hj
    let s' := fun l ↦ s l + (j l : ℝ) * h l
    have hsub : cellBox s' h ⊆ stencilBox s h m :=
      shifted_cellBox_subset_stencilBox (fun l ↦ (hh l).le) fun l ↦
        Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj l)
    rw [multiCellAverage_apply, abs_mul]
    have hprod_pos : 0 < ∏ l : Fin k, h l := Finset.prod_pos fun l _ ↦ hh l
    rw [abs_of_pos (inv_pos.mpr hprod_pos)]
    have hvol : (volume (cellBox s' h)).toReal = ∏ l : Fin k, h l := by
      rw [cellBox_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal (fun l ↦ by linarith [hh l])]
      refine Finset.prod_congr rfl fun l _ ↦ by ring
    have hnorm : ‖∫ x in cellBox s' h, f x‖ ≤ C * (volume.real (cellBox s' h)) := by
      refine norm_setIntegral_le_of_norm_le_const (isCompact_cellBox _ _).measure_lt_top
        fun x hx ↦ ?_
      simpa only [Real.norm_eq_abs] using hbd x (hsub hx)
    rw [Real.norm_eq_abs, measureReal_def, hvol] at hnorm
    rw [← cellBox_def s' h]
    calc
      (∏ l : Fin k, h l)⁻¹ * |∫ x in cellBox s' h, f x|
        ≤ (∏ l : Fin k, h l)⁻¹ * (C * ∏ l : Fin k, h l) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hprod_pos.le)
      _ = C := by field_simp [hprod_pos.ne']
  rw [multiCellAvgApprox_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ r ∈ Fintype.piFinset (fun l ↦ Finset.range (m l + 1)),
      |(∏ l : Fin k, (cellAvgCoeff (r l) : ℝ)) *
          iterateAxisEvenDiff (multiCellAverage f h) h r s| ≤
        (∏ l : Fin k, |(cellAvgCoeff (r l) : ℝ)| * 4 ^ r l) * C := by
    intro r hr
    rw [abs_mul, iterateAxisEvenDiff_apply]
    have hiter :
        |∑ j ∈ Fintype.piFinset (fun l ↦ Finset.range (2 * r l + 1)),
            (∏ l : Fin k, (-1 : ℝ) ^ j l * ((2 * r l).choose (j l) : ℝ)) *
              multiCellAverage f h (fun l ↦ s l + (((j l : ℤ) - (r l : ℤ) : ℤ) : ℝ) * h l)| ≤
          (∏ l : Fin k, (4 : ℝ) ^ r l) * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hitem : ∀ j ∈ Fintype.piFinset (fun l ↦ Finset.range (2 * r l + 1)),
          |(∏ l : Fin k, (-1 : ℝ) ^ j l * ((2 * r l).choose (j l) : ℝ)) *
              multiCellAverage f h (fun l ↦ s l + (((j l : ℤ) - (r l : ℤ) : ℤ) : ℝ) * h l)| ≤
            (∏ l : Fin k, ((2 * r l).choose (j l) : ℝ)) * C := by
        intro j hj
        rw [abs_mul, Finset.abs_prod]
        have hch_abs :
            ∏ l : Fin k, |(-1 : ℝ) ^ j l * ((2 * r l).choose (j l) : ℝ)| =
              ∏ l : Fin k, ((2 * r l).choose (j l) : ℝ) := by
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        rw [hch_abs]
        refine mul_le_mul_of_nonneg_left (havg_bd _ (Fintype.mem_piFinset.mpr fun l ↦ ?_))
          (Finset.prod_nonneg fun l _ ↦ Nat.cast_nonneg _)
        have hrl := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr l))
        have hjl := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj l)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine (Finset.sum_le_sum hitem).trans ?_
      rw [← Finset.sum_mul, sum_piFinset_const (fun l ↦ Finset.range (2 * r l + 1))
        (fun l a ↦ ((2 * r l).choose a : ℝ))]
      refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun l _ ↦ Finset.sum_nonneg
        fun _ _ ↦ Nat.cast_nonneg _) fun l _ ↦ ?_) hC
      have hsum_ch : ∑ a ∈ Finset.range (2 * r l + 1), ((2 * r l).choose a : ℝ) =
          (2 : ℝ) ^ (2 * r l) := by
        exact_mod_cast Nat.sum_range_choose (2 * r l)
      rw [hsum_ch, pow_mul]; norm_num
    rw [Finset.abs_prod]
    calc
      (∏ l : Fin k, |(cellAvgCoeff (r l) : ℝ)|) * |∑ j ∈ _, _|
        ≤ (∏ l : Fin k, |(cellAvgCoeff (r l) : ℝ)|) * ((∏ l : Fin k, (4 : ℝ) ^ r l) * C) :=
          mul_le_mul_of_nonneg_left hiter (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = (∏ l : Fin k, |(cellAvgCoeff (r l) : ℝ)| * (4 : ℝ) ^ r l) * C := by
          rw [← mul_assoc, ← Finset.prod_mul_distrib]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_mul, sum_piFinset_const (fun l ↦ Finset.range (m l + 1))
    (fun l r ↦ |(cellAvgCoeff r : ℝ)| * 4 ^ r)]

private lemma iteratedDerivWithin_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {Ω : Set E} {x₀ v : E} {I : Set ℝ} {n : ℕ}
    (huI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω)
    (hmaps : Set.MapsTo (fun t : ℝ ↦ x₀ + t • v) I Ω)
    (hf : ContDiffOn ℝ n f Ω) :
    ∀ k ≤ n, ∀ t ∈ I,
      iteratedDerivWithin k (fun u ↦ f (x₀ + u • v)) I t =
        iteratedFDerivWithin ℝ k f Ω (x₀ + t • v) (fun _ ↦ v) := by
  intro k hk
  induction k with
  | zero =>
    intro t _
    simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro t ht
    have hk_le : k ≤ n := by omega
    have hcongr : Set.EqOn (iteratedDerivWithin k (fun u ↦ f (x₀ + u • v)) I)
        (fun u ↦ iteratedFDerivWithin ℝ k f Ω (x₀ + u • v) (fun _ ↦ v)) I :=
      fun u hu ↦ ih hk_le u hu
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (ih hk_le t ht)]
    have hft : HasFTaylorSeriesUpToOn n f (ftaylorSeriesWithin ℝ f Ω) Ω :=
      hf.ftaylorSeriesWithin hΩ
    have hfderiv : HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ k f Ω y)
        (iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v)).curryLeft Ω (x₀ + t • v) :=
      hft.fderivWithin k (by exact_mod_cast (by omega : k < n)) _ (hmaps ht)
    have hline : HasDerivWithinAt (fun u : ℝ ↦ x₀ + u • v) v I t := by
      have h0 : HasDerivWithinAt (fun u : ℝ ↦ x₀ + id u • v) ((1 : ℝ) • v) I t :=
        HasFDerivAtFilter.const_add x₀ ((hasDerivWithinAt_id t I).smul_const v)
      simpa only [id_eq, one_smul] using h0
    have hcomp : HasDerivWithinAt (fun u ↦ iteratedFDerivWithin ℝ k f Ω (x₀ + u • v))
        ((iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v)).curryLeft v) I t :=
      hfderiv.comp_hasDerivWithinAt t hline hmaps
    let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      { toFun := fun L ↦ L (fun _ ↦ v)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (LinearMap.mkContinuous
          ({ toFun := fun L : E [×k]→L[ℝ] ℝ ↦ L (fun _ ↦ v)
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ by simp } : (E [×k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (‖v‖ ^ k) fun L ↦ by
            change ‖L (fun _ ↦ v)‖ ≤ ‖v‖ ^ k * ‖L‖
            simpa only [Finset.prod_const, Finset.card_fin,
              mul_comm (‖v‖ ^ k)] using L.le_opNorm (fun _ ↦ v)).continuous }
    have hev : HasDerivWithinAt (fun u ↦ iteratedFDerivWithin ℝ k f Ω (x₀ + u • v) (fun _ ↦ v))
        (iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v) (fun _ ↦ v)) I t := by
      have h1 : HasDerivWithinAt (fun u ↦ iteratedFDerivWithin ℝ k f Ω (x₀ + u • v) (fun _ ↦ v))
          (ev ((iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v)).curryLeft v)) I t :=
        ev.hasFDerivAt.comp_hasDerivWithinAt t hcomp
      have hev_eq : (ev ((iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v)).curryLeft v)) =
          iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v) (fun _ ↦ v) := by
        change iteratedFDerivWithin ℝ (k + 1) f Ω (x₀ + t • v) (Fin.cons v (fun _ ↦ v)) = _
        congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rwa [hev_eq] at h1
    exact hev.derivWithin (huI t ht)

private lemma iteratedDerivWithin_update_le_opNorm {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {Ω : Set (Fin k → ℝ)} {s : Fin k → ℝ} (l : Fin k) {a b : ℝ} (hab : a < b)
    (hΩ : UniqueDiffOn ℝ Ω)
    (hmaps : Set.MapsTo (fun t : ℝ ↦ Function.update s l t) (Set.Icc a b) Ω)
    {p : ℕ} (hf : ContDiffOn ℝ p f Ω) {n : ℕ} (hn : n ≤ p)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |iteratedDerivWithin n (fun u ↦ f (Function.update s l u)) (Set.Icc a b) t| ≤
      ‖iteratedFDerivWithin ℝ n f Ω (Function.update s l t)‖ := by
  have hline : ∀ u, Function.update s l u = Function.update s l 0 + u • Pi.single l (1 : ℝ) := by
    intro u; ext j
    by_cases hj : j = l
    · subst hj; simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hmaps' : Set.MapsTo (fun u : ℝ ↦ Function.update s l 0 + u • Pi.single l (1 : ℝ))
      (Set.Icc a b) Ω := fun u hu ↦ by dsimp only; rw [← hline u]; exact hmaps hu
  have hder := iteratedDerivWithin_affine_line (uniqueDiffOn_Icc hab) hΩ hmaps'
    (hf.of_le (Nat.cast_le.mpr hn)) n le_rfl t ht
  have hfn : (fun u ↦ f (Function.update s l u)) =
      fun u ↦ f (Function.update s l 0 + u • Pi.single l (1 : ℝ)) :=
    funext fun u ↦ congrArg f (hline u)
  rw [hfn, hder, ← hline t, ← Real.norm_eq_abs]
  have hnorm_single : ‖(Pi.single l (1 : ℝ) : Fin k → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases hj : j = l <;> simp [hj]
  calc
    ‖iteratedFDerivWithin ℝ n f Ω (Function.update s l t) (fun _ ↦ Pi.single l (1 : ℝ))‖
      ≤ ‖iteratedFDerivWithin ℝ n f Ω (Function.update s l t)‖ *
          ∏ _i : Fin n, ‖(Pi.single l (1 : ℝ) : Fin k → ℝ)‖ :=
        (iteratedFDerivWithin ℝ n f Ω (Function.update s l t)).le_opNorm _
    _ ≤ ‖iteratedFDerivWithin ℝ n f Ω (Function.update s l t)‖ * ∏ _i : Fin n, (1 : ℝ) := by
        gcongr
    _ = ‖iteratedFDerivWithin ℝ n f Ω (Function.update s l t)‖ := by simp

private lemma iteratedFDerivWithin_cons_tail_le {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {Ω : Set (Fin (k + 1) → ℝ)} {Ω_tail : Set (Fin k → ℝ)} {s₀ : ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ_tail : UniqueDiffOn ℝ Ω_tail)
    (hmaps : Set.MapsTo (Fin.cons s₀) Ω_tail Ω)
    {n : ℕ} (hf : ContDiffOn ℝ n f Ω) {w : Fin k → ℝ} (hw : w ∈ Ω_tail) :
    ‖iteratedFDerivWithin ℝ n (fun w' ↦ f (Fin.cons s₀ w')) Ω_tail w‖ ≤
      ‖iteratedFDerivWithin ℝ n f Ω (Fin.cons s₀ w)‖ := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    LinearMap.mkContinuous
      ({ toFun := fun u ↦ Fin.cons (0 : ℝ) u
         map_add' := fun u v ↦ by ext l; refine Fin.cases (by simp) (fun _ ↦ by simp) l
         map_smul' := fun c u ↦ by ext l; refine Fin.cases (by simp) (fun _ ↦ by simp) l } :
        (Fin k → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))
      1 fun u ↦ by
        change ‖(Fin.cons (0 : ℝ) u : Fin (k + 1) → ℝ)‖ ≤ 1 * ‖u‖
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
        intro l
        refine Fin.cases (by simp [norm_nonneg]) (fun j ↦ ?_) l
        simpa using norm_le_pi_norm u j
  have hL_norm : ‖L‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hL_apply : ∀ u : Fin k → ℝ, L u = Fin.cons (0 : ℝ) u := fun _ ↦ rfl
  let c : Fin (k + 1) → ℝ := Fin.cons s₀ 0
  let A : (Fin k → ℝ) →ᴬ[ℝ] (Fin (k + 1) → ℝ) :=
    L.toContinuousAffineMap +ᵥ ContinuousAffineMap.const ℝ (Fin k → ℝ) c
  have hA_apply : ∀ u : Fin k → ℝ, A u = Fin.cons s₀ u := fun u ↦ by
    ext l
    refine Fin.cases (by simp [A, c, hL_apply]) (fun _ ↦ by simp [A, c, hL_apply]) l
  have hA_lin : A.contLinear = L := by simp [A]
  have hcomp_eq : (fun w' ↦ f (Fin.cons s₀ w')) = f ∘ A :=
    funext fun u ↦ congrArg f (hA_apply u).symm
  have hsubA : Ω_tail ⊆ A ⁻¹' Ω := fun u hu ↦ by
    change A u ∈ Ω
    rw [hA_apply u]
    exact hmaps hu
  have hder :=
    (((hf.ftaylorSeriesWithin hΩ).comp_continuousAffineMap A).mono
      hsubA).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hΩ_tail hw
  change (iteratedFDerivWithin ℝ n f Ω (A w)).compContinuousLinearMap (fun _ ↦ A.contLinear) =
      iteratedFDerivWithin ℝ n (f ∘ A) Ω_tail w at hder
  rw [hcomp_eq, ← hder, hA_apply w, hA_lin]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  calc
    ‖(iteratedFDerivWithin ℝ n f Ω (Fin.cons s₀ w)).compContinuousLinearMap (fun _ ↦ L) v‖
      ≤ ‖iteratedFDerivWithin ℝ n f Ω (Fin.cons s₀ w)‖ * ∏ i : Fin n, ‖L (v i)‖ :=
        (iteratedFDerivWithin ℝ n f Ω (Fin.cons s₀ w)).le_opNorm _
    _ ≤ ‖iteratedFDerivWithin ℝ n f Ω (Fin.cons s₀ w)‖ * ∏ i : Fin n, ‖v i‖ := by
        gcongr with i
        calc
          ‖L (v i)‖ ≤ ‖L‖ * ‖v i‖ := L.le_opNorm (v i)
          _ ≤ 1 * ‖v i‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
          _ = ‖v i‖ := one_mul _

private lemma cellAvgMultiConst_ge_one (m : ℕ) :
    (1 : ℝ) ≤ ∑ r ∈ Finset.range (m + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r := by
  have h0 : (1 : ℝ) = |(cellAvgCoeff 0 : ℝ)| * 4 ^ 0 := by simp
  rw [h0]
  exact Finset.single_le_sum (f := fun r ↦ |(cellAvgCoeff r : ℝ)| * 4 ^ r)
    (fun r _ ↦ by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ m))

/-- Sharp $k$D cell-average reconstruction error bound (Section 2.2, Eq. (27)):
for `f ∈ C^p(Ω)` with `2 * m l + 2 ≤ p` and `stencilBox s h m ⊆ Ω`,
`|f s - multiCellAvgApprox f h m s|` is bounded with sharp coordinate orders `2 * m l + 2`. -/
theorem multiCellAvgApprox_error_bound_of_le :
    ∀ {k : ℕ} {f : (Fin k → ℝ) → ℝ} {Ω : Set (Fin k → ℝ)}
      {s h : Fin k → ℝ} {m : Fin k → ℕ} {M : Fin k → ℝ} {p : ℕ},
      (∀ l, 0 < h l) → stencilBox s h m ⊆ Ω → UniqueDiffOn ℝ Ω →
      (∀ l, 2 * m l + 2 ≤ p) → ContDiffOn ℝ p f Ω →
      (∀ l, 0 ≤ M l) →
      (∀ l, ∀ x ∈ stencilBox s h m, ‖iteratedFDerivWithin ℝ (2 * m l + 2) f Ω x‖ ≤ M l) →
      |f s - multiCellAvgApprox f h m s| ≤
        (∏ l : Fin k, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) *
          ∑ l : Fin k, |(cellAvgCoeff (m l + 1) : ℝ)| * M l * h l ^ (2 * m l + 2) := by
  intro k
  induction k with
  | zero =>
    intro f Ω s h m M p _ _ _ _ _ _ _
    rw [multiCellAvgApprox_zero_dim, sub_self, abs_zero]
    simp
  | @succ k ih =>
    intro f Ω s h m M p hh hsub hΩ hmp hf hM0 hMbd
    have hcont_st : ContinuousOn f (stencilBox s h m) := hf.continuousOn.mono hsub
    rw [multiCellAvgApprox_succ_inner (fun l ↦ (hh l).le) hcont_st]
    let g₀ : (Fin k → ℝ) → ℝ := fun w ↦ f (Fin.cons (s 0) w)
    let g₁ : (Fin k → ℝ) → ℝ := fun w ↦ cellAvgApprox (fun t ↦ f (Fin.cons t w)) (h 0) (m 0) (s 0)
    let Ω' : Set (Fin k → ℝ) := stencilBox (Fin.tail s) (Fin.tail h) (Fin.tail m)
    have hΩ' : UniqueDiffOn ℝ Ω' := uniqueDiffOn_stencilBox (fun l ↦ hh l.succ) (Fin.tail m)
    have hmaps_tail : Set.MapsTo (Fin.cons (s 0)) Ω' (stencilBox s h m) := by
      intro w hw
      rw [mem_stencilBox]
      intro l
      refine Fin.cases ?_ (fun l' ↦ (mem_stencilBox _ _ _ _).mp hw l') l
      rw [Fin.cons_zero]
      exact ⟨by nlinarith [hh 0], by nlinarith [hh 0]⟩
    let Ltail : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      LinearMap.mkContinuous
        ({ toFun := fun u ↦ Fin.cons (0 : ℝ) u
           map_add' := fun u v ↦ by ext l; refine Fin.cases (by simp) (fun _ ↦ by simp) l
           map_smul' := fun c u ↦ by ext l; refine Fin.cases (by simp) (fun _ ↦ by simp) l } :
          (Fin k → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))
        1 fun u ↦ by
          change ‖(Fin.cons (0 : ℝ) u : Fin (k + 1) → ℝ)‖ ≤ 1 * ‖u‖
          rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
          intro l; refine Fin.cases (by simp [norm_nonneg]) (fun j ↦ ?_) l
          simpa using norm_le_pi_norm u j
    have hLtail_apply : ∀ u : Fin k → ℝ, Ltail u = Fin.cons (0 : ℝ) u := fun _ ↦ rfl
    have hg₀_cd : ContDiffOn ℝ p g₀ Ω' := by
      have hg₀_eq : g₀ = fun w ↦ f ((Fin.cons (s 0) 0 : Fin (k + 1) → ℝ) + Ltail w) := by
        refine funext fun w ↦ congrArg f ?_
        ext l
        refine Fin.cases (by simp [hLtail_apply]) (fun _ ↦ by simp [hLtail_apply]) l
      rw [hg₀_eq]
      exact hf.comp (contDiff_const.add Ltail.contDiff).contDiffOn fun w hw ↦ by
        have hcons : (Fin.cons (s 0) 0 : Fin (k + 1) → ℝ) + Ltail w = Fin.cons (s 0) w := by
          ext l; refine Fin.cases (by simp [hLtail_apply]) (fun _ ↦ by simp [hLtail_apply]) l
        change (Fin.cons (s 0) 0 : Fin (k + 1) → ℝ) + Ltail w ∈ Ω
        rw [hcons]
        exact hsub (hmaps_tail hw)
    have htail_bd : ∀ l : Fin k, ∀ w ∈ Ω',
        ‖iteratedFDerivWithin ℝ (2 * m l.succ + 2) g₀ Ω' w‖ ≤ M l.succ := by
      intro l w hw
      have hle := iteratedFDerivWithin_cons_tail_le hΩ hΩ' (fun u hu ↦ hsub (hmaps_tail hu))
        (hf.of_le (Nat.cast_le.mpr (hmp l.succ))) hw
      exact hle.trans (hMbd l.succ _ (hmaps_tail hw))
    have h1 := ih (fun l ↦ hh l.succ) subset_rfl hΩ' (fun l ↦ hmp l.succ) hg₀_cd
      (fun l ↦ hM0 l.succ) htail_bd
    let I₀ := Set.Icc (s 0 - ((m 0 : ℝ) + 1 / 2) * h 0) (s 0 + ((m 0 : ℝ) + 1 / 2) * h 0)
    have hI₀ : s 0 - ((m 0 : ℝ) + 1 / 2) * h 0 < s 0 + ((m 0 : ℝ) + 1 / 2) * h 0 := by
      nlinarith [hh 0]
    have hcont_g₀ : ContinuousOn g₀ Ω' := hg₀_cd.continuousOn
    have hcont_g₁ : ContinuousOn g₁ Ω' := by
      have hf_prod : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.cons p.1 p.2)) (I₀ ×ˢ Ω') := by
        refine hcont_st.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_
        rw [mem_stencilBox]
        exact fun l ↦ Fin.cases hp.1 (fun l' ↦ (mem_stencilBox _ _ _ _).mp hp.2 l') l
      dsimp only [g₁]
      simp_rw [cellAvgApprox_apply, centralEvenDiff_apply]
      refine continuousOn_finsetSum _ fun r hr ↦ ContinuousOn.const_mul ?_ _
      refine continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.const_mul ?_ _
      have hsubI : Set.Icc (s 0 + (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * h 0 - h 0 / 2)
          (s 0 + (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * h 0 + h 0 / 2) ×ˢ Ω' ⊆ I₀ ×ˢ Ω' := by
        intro p hp
        have hr_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hj_lt := Finset.mem_range.mp hj
        have hl : -((m 0 : ℝ)) ≤ (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using
            Int.cast_le (R := ℝ).mpr (by omega : -(m 0 : ℤ) ≤ (j : ℤ) - (r : ℤ))
        have hu : (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) ≤ (m 0 : ℝ) := by
          simpa only [Int.cast_natCast] using
            Int.cast_le (R := ℝ).mpr (by omega : (j : ℤ) - (r : ℤ) ≤ m 0)
        exact ⟨⟨by nlinarith [hh 0, hp.1.1], by nlinarith [hh 0, hp.1.2]⟩, hp.2⟩
      exact continuousOn_cellAverage_param hsubI (hh 0).le (isCompact_stencilBox _ _ _) hf_prod
    have herr_pt : ∀ w ∈ Ω',
        |g₀ w - g₁ w| ≤ |(cellAvgCoeff (m 0 + 1) : ℝ)| * M 0 * h 0 ^ (2 * m 0 + 2) := by
      intro w hw
      have hmaps_w : Set.MapsTo (fun t : ℝ ↦ Fin.cons t w) I₀ (stencilBox s h m) := by
        intro t ht
        rw [mem_stencilBox]
        exact fun l ↦ Fin.cases ht (fun l' ↦ (mem_stencilBox _ _ _ _).mp hw l') l
      have hfw_cd : ContDiffOn ℝ (2 * m 0 + 2) (fun t ↦ f (Fin.cons t w)) I₀ := by
        have hline_cd :
            ContDiff ℝ (2 * m 0 + 2) (fun t : ℝ ↦ (Fin.cons t w : Fin (k + 1) → ℝ)) := by
          rw [contDiff_pi]
          intro l
          refine Fin.cases ?_ ?_ l
          · rw [show (fun t : ℝ ↦ (Fin.cons t w : Fin (k + 1) → ℝ) 0) = id from
              funext fun _ ↦ Fin.cons_zero _ _]
            exact contDiff_id
          · intro j
            rw [show (fun t : ℝ ↦ (Fin.cons t w : Fin (k + 1) → ℝ) j.succ) = fun _ ↦ w j from
              funext fun _ ↦ Fin.cons_succ _ _ _]
            exact contDiff_const
        exact (hf.of_le (Nat.cast_le.mpr (hmp 0))).comp hline_cd.contDiffOn
          fun t ht ↦ hsub (hmaps_w ht)
      have hC_w : ∀ t ∈ I₀,
          |iteratedDerivWithin (2 * m 0 + 2) (fun u ↦ f (Fin.cons u w)) I₀ t| ≤ M 0 := by
        intro t ht
        have hfun_upd : (fun u ↦ f (Fin.cons u w)) =
            fun u ↦ f (Function.update (Fin.cons (s 0) w : Fin (k + 1) → ℝ) 0 u) := by
          ext u; congr 1; ext l; refine Fin.cases (by simp) (fun j ↦ by simp) l
        have hmaps_upd :
            Set.MapsTo (fun u ↦ Function.update (Fin.cons (s 0) w : Fin (k + 1) → ℝ) 0 u)
              I₀ Ω := by
          intro u hu
          have hupd_eq :
              Function.update (Fin.cons (s 0) w : Fin (k + 1) → ℝ) 0 u =
                (Fin.cons u w : Fin (k + 1) → ℝ) := by
            ext l; refine Fin.cases (by simp) (fun j ↦ by simp) l
          change Function.update (Fin.cons (s 0) w : Fin (k + 1) → ℝ) 0 u ∈ Ω
          rw [hupd_eq]
          exact hsub (hmaps_w hu)
        rw [hfun_upd]
        refine (iteratedDerivWithin_update_le_opNorm 0 hI₀ hΩ hmaps_upd hf (hmp 0) ht).trans ?_
        have hupd_mem :
            Function.update (Fin.cons (s 0) w : Fin (k + 1) → ℝ) 0 t ∈ stencilBox s h m := by
          have hupd_eq :
              Function.update (Fin.cons (s 0) w : Fin (k + 1) → ℝ) 0 t =
                (Fin.cons t w : Fin (k + 1) → ℝ) := by
            ext l; refine Fin.cases (by simp) (fun j ↦ by simp) l
          rw [hupd_eq]; exact hmaps_w ht
        exact hMbd 0 _ hupd_mem
      exact cellAvgApprox_error_bound_of_le (m 0) (hh 0) subset_rfl (uniqueDiffOn_Icc hI₀)
        hfw_cd hC_w
    have h2 : |multiCellAvgApprox (fun w ↦ g₀ w - g₁ w) (Fin.tail h) (Fin.tail m) (Fin.tail s)| ≤
        (∏ j : Fin k, ∑ r ∈ Finset.range (m j.succ + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) *
          (|(cellAvgCoeff (m 0 + 1) : ℝ)| * M 0 * h 0 ^ (2 * m 0 + 2)) :=
      multiCellAvgApprox_norm_le
        (mul_nonneg (mul_nonneg (abs_nonneg _) (hM0 0)) (pow_nonneg (hh 0).le _))
        (fun l ↦ hh l.succ) herr_pt
    have hlin : multiCellAvgApprox g₁ (Fin.tail h) (Fin.tail m) (Fin.tail s) =
        multiCellAvgApprox g₀ (Fin.tail h) (Fin.tail m) (Fin.tail s) -
          multiCellAvgApprox (fun w ↦ g₀ w - g₁ w) (Fin.tail h) (Fin.tail m) (Fin.tail s) := by
      have hs_box : ∀ j ∈ Fintype.piFinset fun l : Fin k ↦ Finset.Icc (-(m l.succ : ℤ)) (m l.succ),
          cellBox (fun l ↦ s l.succ + (j l : ℝ) * h l.succ) (Fin.tail h) ⊆ Ω' :=
        fun j hj ↦ shifted_cellBox_subset_stencilBox (fun l ↦ (hh l.succ).le) fun l ↦
          Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj l)
      have hlin' := multiCellAvgApprox_linear_comb 1 (-1) g₀ g₁ (Fin.tail h) (Fin.tail m)
        (Fin.tail s) (fun j hj ↦ hcont_g₀.mono (hs_box j hj))
        (fun j hj ↦ hcont_g₁.mono (hs_box j hj))
      have hfun_sub : (fun w ↦ g₀ w - g₁ w) = fun w ↦ 1 * g₀ w + -1 * g₁ w := by
        ext w; ring
      rw [hfun_sub, hlin']; ring
    have hsplit_err : f s - multiCellAvgApprox g₁ (Fin.tail h) (Fin.tail m) (Fin.tail s) =
        (g₀ (Fin.tail s) - multiCellAvgApprox g₀ (Fin.tail h) (Fin.tail m) (Fin.tail s)) +
          multiCellAvgApprox (fun w ↦ g₀ w - g₁ w) (Fin.tail h) (Fin.tail m) (Fin.tail s) := by
      have hg0_s : g₀ (Fin.tail s) = f s := by
        dsimp [g₀]; congr 1; ext l; refine Fin.cases rfl (fun _ ↦ rfl) l
      rw [hlin, hg0_s]; ring
    let Ktail : ℝ :=
      ∏ j : Fin k, ∑ r ∈ Finset.range (m j.succ + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r
    have hK0_ge : (1 : ℝ) ≤ ∑ r ∈ Finset.range (m 0 + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r :=
      cellAvgMultiConst_ge_one (m 0)
    have hKtail_nn : 0 ≤ Ktail :=
      Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hprod_eq :
        (∏ l : Fin (k + 1), ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) =
          (∑ r ∈ Finset.range (m 0 + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) * Ktail :=
      Fin.prod_univ_succ _
    calc
      |f s - multiCellAvgApprox g₁ (Fin.tail h) (Fin.tail m) (Fin.tail s)|
        ≤ |g₀ (Fin.tail s) - multiCellAvgApprox g₀ (Fin.tail h) (Fin.tail m) (Fin.tail s)| +
            |multiCellAvgApprox (fun w ↦ g₀ w - g₁ w) (Fin.tail h) (Fin.tail m) (Fin.tail s)| := by
          rw [hsplit_err]; exact abs_add_le _ _
      _ ≤ Ktail * (∑ l : Fin k, |(cellAvgCoeff (m l.succ + 1) : ℝ)| * M l.succ *
            h l.succ ^ (2 * m l.succ + 2)) +
          Ktail * (|(cellAvgCoeff (m 0 + 1) : ℝ)| * M 0 * h 0 ^ (2 * m 0 + 2)) :=
          add_le_add h1 h2
      _ = Ktail * ∑ l : Fin (k + 1),
            |(cellAvgCoeff (m l + 1) : ℝ)| * M l * h l ^ (2 * m l + 2) := by
          rw [← mul_add, Fin.sum_univ_succ]; ring
      _ ≤ ((∑ r ∈ Finset.range (m 0 + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) * Ktail) *
            ∑ l : Fin (k + 1), |(cellAvgCoeff (m l + 1) : ℝ)| * M l * h l ^ (2 * m l + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg (abs_nonneg _) (hM0 l)) (pow_nonneg (hh l).le _))
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hK0_ge hKtail_nn
      _ = _ := by rw [← hprod_eq]

/-- $k$D asymptotic convergence `|f s - multiCellAvgApprox f h m s| = O(∑ l, h l ^ (2 * m l + 2))`
(Section 2.2, Eq. (27)) for independent coordinate step sizes `h : Fin k → ℝ`. -/
theorem multiCellAvgApprox_isBigO {k : ℕ} (m : Fin k → ℕ) {f : (Fin k → ℝ) → ℝ}
    {Ω : Set (Fin k → ℝ)} {s : Fin k → ℝ} {δ : Fin k → ℝ} (hδ : ∀ l, 0 < δ l)
    (hsub : stencilBox s δ m ⊆ Ω) (hΩ : UniqueDiffOn ℝ Ω)
    {p : ℕ} (hmp : ∀ l, 2 * m l + 2 ≤ p) (hf : ContDiffOn ℝ p f Ω) :
    (fun h : Fin k → ℝ ↦ f s - multiCellAvgApprox f h m s)
      =O[𝓝[{h : Fin k → ℝ | ∀ l, 0 < h l}] (0 : Fin k → ℝ)]
      (fun h : Fin k → ℝ ↦ ∑ l : Fin k, h l ^ (2 * m l + 2)) := by
  let B_δ := stencilBox s δ m
  have hM : ∀ l : Fin k, ∃ M_l : ℝ, 0 ≤ M_l ∧
      ∀ x ∈ B_δ, ‖iteratedFDerivWithin ℝ (2 * m l + 2) f Ω x‖ ≤ M_l := by
    intro l
    have hcont_l : ContinuousOn (fun x ↦ ‖iteratedFDerivWithin ℝ (2 * m l + 2) f Ω x‖) B_δ :=
      ((hf.of_le (Nat.cast_le.mpr (hmp l))).continuousOn_iteratedFDerivWithin le_rfl hΩ).norm.mono
        hsub
    obtain ⟨x_max, _, hx_max⟩ :=
      (isCompact_stencilBox _ _ _).exists_isMaxOn ⟨s, self_mem_stencilBox s hδ m⟩ hcont_l
    exact ⟨‖iteratedFDerivWithin ℝ (2 * m l + 2) f Ω x_max‖, norm_nonneg _, hx_max⟩
  choose M hM0 hMbd using hM
  by_cases hk : k = 0
  · subst hk
    rw [Asymptotics.isBigO_iff]
    refine ⟨0, Filter.Eventually.of_forall fun h ↦ ?_⟩
    rw [multiCellAvgApprox_zero_dim, sub_self, norm_zero, zero_mul]
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
    let Msup : ℝ := Finset.univ.sup' hne fun l : Fin k ↦ |(cellAvgCoeff (m l + 1) : ℝ)| * M l
    let K₀ : ℝ :=
      (∏ l : Fin k, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) * Msup
    let δmin : ℝ := Finset.univ.inf' hne δ
    have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hne).mpr fun l _ ↦ hδ l
    have hball_mem : Metric.ball (0 : Fin k → ℝ) δmin ∈
        𝓝[{h : Fin k → ℝ | ∀ l, 0 < h l}] (0 : Fin k → ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδmin_pos)
    rw [Asymptotics.isBigO_iff]
    refine ⟨K₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hball_mem] with h hh_pos hh_ball
    have hh_lt : ∀ l, h l < δ l := fun l ↦ by
      have hl_norm : ‖h l‖ ≤ ‖h‖ := norm_le_pi_norm h l
      have hnorm : ‖h‖ < δmin := by simpa [Metric.mem_ball, dist_zero_right] using hh_ball
      have hδ_le : δmin ≤ δ l := Finset.inf'_le δ (Finset.mem_univ l)
      exact (le_abs_self (h l)).trans_lt ((hl_norm.trans_lt hnorm).trans_le hδ_le)
    have hsub_h : stencilBox s h m ⊆ B_δ := fun x hx ↦
      (mem_stencilBox _ _ _ _).mpr fun l ↦ by
        have hxl := (mem_stencilBox _ _ _ _).mp hx l
        exact ⟨by nlinarith [hh_lt l, hxl.1], by nlinarith [hh_lt l, hxl.2]⟩
    have hbd_h := multiCellAvgApprox_error_bound_of_le hh_pos (hsub_h.trans hsub) hΩ
      hmp hf hM0 fun l x hx ↦ hMbd l x (hsub_h hx)
    have hsum_le :
        (∑ l : Fin k, |(cellAvgCoeff (m l + 1) : ℝ)| * M l * h l ^ (2 * m l + 2)) ≤
          Msup * ∑ l : Fin k, h l ^ (2 * m l + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i : Fin k ↦ |(cellAvgCoeff (m i + 1) : ℝ)| * M i) (Finset.mem_univ l))
        (pow_nonneg (hh_pos l).le _)
    have hK_prod_nn :
        0 ≤ ∏ l : Fin k, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r :=
      Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hrhs_nn : 0 ≤ ∑ l : Fin k, h l ^ (2 * m l + 2) :=
      Finset.sum_nonneg fun l _ ↦ pow_nonneg (hh_pos l).le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
    calc
      |f s - multiCellAvgApprox f h m s|
        ≤ (∏ l : Fin k, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) *
            ∑ l : Fin k, |(cellAvgCoeff (m l + 1) : ℝ)| * M l * h l ^ (2 * m l + 2) := hbd_h
      _ ≤ (∏ l : Fin k, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) *
            (Msup * ∑ l : Fin k, h l ^ (2 * m l + 2)) :=
          mul_le_mul_of_nonneg_left hsum_le hK_prod_nn
      _ = K₀ * ∑ l : Fin k, h l ^ (2 * m l + 2) := by dsimp [K₀]; ring

/-- Uniform-step specialization of `multiCellAvgApprox_isBigO`. -/
theorem multiCellAvgApprox_isBigO_uniform {k : ℕ} (m : Fin k → ℕ) {f : (Fin k → ℝ) → ℝ}
    {Ω : Set (Fin k → ℝ)} {s : Fin k → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsub : stencilBox s (fun _ ↦ δ) m ⊆ Ω) (hΩ : UniqueDiffOn ℝ Ω)
    {p : ℕ} (hmp : ∀ l, 2 * m l + 2 ≤ p) (hf : ContDiffOn ℝ p f Ω) :
    (fun h₀ : ℝ ↦ f s - multiCellAvgApprox f (fun _ ↦ h₀) m s) =O[𝓝[>] (0 : ℝ)]
      (fun h₀ : ℝ ↦ ∑ l : Fin k, h₀ ^ (2 * m l + 2)) := by
  have htend : Filter.Tendsto (fun h₀ : ℝ ↦ (fun _ : Fin k ↦ h₀)) (𝓝[>] (0 : ℝ))
      (𝓝[{h : Fin k → ℝ | ∀ l, 0 < h l}] (0 : Fin k → ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_pi fun _ ↦ continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ h₀ _ ↦ h₀⟩
  exact (multiCellAvgApprox_isBigO m (fun _ ↦ hδ) hsub hΩ hmp hf).comp_tendsto htend

/-- 2D anisotropic specialization of `multiCellAvgApprox_isBigO` (Eq. (66),
Appendix A). -/
theorem cellAvgApprox2D_isBigO (m₀ m₁ : ℕ) {f : (Fin 2 → ℝ) → ℝ}
    {Ω : Set (Fin 2 → ℝ)} {s : Fin 2 → ℝ} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hsub : stencilBox s ![δ₀, δ₁] ![m₀, m₁] ⊆ Ω) (hΩ : UniqueDiffOn ℝ Ω)
    {p : ℕ} (hm0 : 2 * m₀ + 2 ≤ p) (hm1 : 2 * m₁ + 2 ≤ p) (hf : ContDiffOn ℝ p f Ω) :
    (fun h : ℝ × ℝ ↦ f s - multiCellAvgApprox f ![h.1, h.2] ![m₀, m₁] s)
      =O[𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)] (0, 0)]
      (fun h : ℝ × ℝ ↦ h.1 ^ (2 * m₀ + 2) + h.2 ^ (2 * m₁ + 2)) := by
  have hδ : ∀ l : Fin 2, 0 < ![δ₀, δ₁] l := fun l ↦ by
    fin_cases l
    · exact hδ₀
    · exact hδ₁
  have hmp : ∀ l : Fin 2, 2 * (![m₀, m₁] l) + 2 ≤ p := fun l ↦ by
    fin_cases l
    · exact hm0
    · exact hm1
  have htend : Filter.Tendsto (fun h : ℝ × ℝ ↦ ![h.1, h.2])
      (𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)] (0, 0))
      (𝓝[{h : Fin 2 → ℝ | ∀ l, 0 < h l}] (0 : Fin 2 → ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun h : ℝ × ℝ ↦ (![h.1, h.2] : Fin 2 → ℝ)) :=
        continuous_pi fun l ↦ by fin_cases l <;> [exact continuous_fst; exact continuous_snd]
      have hz : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext l; fin_cases l <;> rfl
      simpa only [hz] using (hcont.tendsto ((0 : ℝ), (0 : ℝ))).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun h hh l ↦ by
        fin_cases l
        · exact hh.1
        · exact hh.2
  have hres := (multiCellAvgApprox_isBigO ![m₀, m₁] hδ hsub hΩ hmp hf).comp_tendsto htend
  simpa only [Function.comp_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using hres

/-- Uniform-step 2D specialization of `cellAvgApprox2D_isBigO` (Eq. (66),
Appendix A). -/
theorem cellAvgApprox2D_isBigO_uniform (m₀ m₁ : ℕ) {f : (Fin 2 → ℝ) → ℝ}
    {Ω : Set (Fin 2 → ℝ)} {s : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsub : stencilBox s (fun _ ↦ δ) ![m₀, m₁] ⊆ Ω) (hΩ : UniqueDiffOn ℝ Ω)
    {p : ℕ} (hm0 : 2 * m₀ + 2 ≤ p) (hm1 : 2 * m₁ + 2 ≤ p) (hf : ContDiffOn ℝ p f Ω) :
    (fun h₀ : ℝ ↦ f s - multiCellAvgApprox f (fun _ ↦ h₀) ![m₀, m₁] s) =O[𝓝[>] (0 : ℝ)]
      (fun h₀ : ℝ ↦ h₀ ^ (2 * m₀ + 2) + h₀ ^ (2 * m₁ + 2)) := by
  have hsub' : stencilBox s ![δ, δ] ![m₀, m₁] ⊆ Ω := by
    convert hsub using 2
    ext l
    fin_cases l <;> rfl
  have htend : Filter.Tendsto (fun h₀ : ℝ ↦ (h₀, h₀)) (𝓝[>] (0 : ℝ))
      (𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)] (0, 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hh₀ ↦ ⟨hh₀, hh₀⟩⟩
  have hres := (cellAvgApprox2D_isBigO m₀ m₁ hδ hδ hsub' hΩ hm0 hm1 hf).comp_tendsto htend
  have hfn : ∀ x : ℝ, (![x, x] : Fin 2 → ℝ) = fun _ ↦ x := fun x ↦ by
    ext l
    fin_cases l <;> rfl
  simp only [Function.comp_def, hfn] at hres
  exact hres

/-! ### 2. Explicit 2D and 3D Examples (Eq. (67), Eq. (76), Section 2.2) -/

private lemma axisEvenDiff_eq_iterate {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (l : Fin k) (r : ℕ) (s : Fin k → ℝ) :
    axisEvenDiff g h l r s =
      iterateAxisEvenDiff g h (Function.update (fun _ ↦ 0) l r) s := by
  rw [axisEvenDiff_apply, iterateAxisEvenDiff_apply]
  have h1 : ∀ j ∈ Fintype.piFinset
      (fun i : Fin k ↦ Finset.range (2 * Function.update (fun _ ↦ 0) l r i + 1)),
      (∏ i : Fin k, (-1 : ℝ) ^ j i * ((2 * Function.update (fun _ ↦ 0) l r i).choose (j i) : ℝ)) *
        g (fun i ↦ s i + (((j i : ℤ) -
          (Function.update (fun _ ↦ 0) l r i : ℤ) : ℤ) : ℝ) * h i) =
      ((-1 : ℝ) ^ j l * ((2 * r).choose (j l) : ℝ)) *
        g (Function.update s l (s l + (((j l : ℤ) - (r : ℤ) : ℤ) : ℝ) * h l)) := by
    intro j hj
    have hj_mem := Fintype.mem_piFinset.mp hj
    have hprod : (∏ i : Fin k, (-1 : ℝ) ^ j i *
        ((2 * Function.update (fun _ ↦ 0) l r i).choose (j i) : ℝ)) =
        (-1 : ℝ) ^ j l * ((2 * r).choose (j l) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hl : Function.update (fun _ : Fin k ↦ 0) l r l = r := by simp
      rw [hl]
      suffices hrem : ∏ i ∈ Finset.univ.erase l,
          (-1 : ℝ) ^ j i * ((2 * Function.update (fun _ ↦ 0) l r i).choose (j i) : ℝ) = 1 by
        rw [hrem, mul_one]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hil : i ≠ l := Finset.ne_of_mem_erase hi
      have hji := Finset.mem_range.mp (hj_mem i)
      rw [Function.update_of_ne hil] at hji ⊢
      have hji0 : j i = 0 := by omega
      simp [hji0]
    have harg : (fun i : Fin k ↦ s i + (((j i : ℤ) -
        (Function.update (fun _ ↦ 0) l r i : ℤ) : ℤ) : ℝ) * h i) =
        Function.update s l (s l + (((j l : ℤ) - (r : ℤ) : ℤ) : ℝ) * h l) := by
      ext i
      by_cases hi : i = l
      · subst hi; simp
      · have hji := Finset.mem_range.mp (hj_mem i)
        rw [Function.update_of_ne hi] at hji ⊢
        have hji0 : j i = 0 := by omega
        simp [hji0, Function.update_of_ne hi]
    rw [hprod, harg]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_bij (fun a _ ↦ Function.update (fun _ ↦ 0) l a)
    (fun a ha ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      by_cases hi : i = l
      · subst hi; simpa using Finset.mem_range.mp ha
      · simp [Function.update_of_ne hi])
    (fun a₁ _ a₂ _ heq ↦ by simpa using congrFun heq l)
    (fun j hj ↦ ⟨j l, by simpa using Fintype.mem_piFinset.mp hj l, by
      ext i
      by_cases hi : i = l
      · subst hi; simp
      · have hji := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i)
        rw [Function.update_of_ne hi] at hji ⊢
        omega⟩)
    (fun a _ ↦ by simp)

/-- Appendix A Example A.1 (Eq. (67), `L925-936`): explicit 2D `m = (1, 1)` stencil
weights `1, -1/24, 1/576`, 9-point expansion, and `O(h₀^4)` accuracy. -/
theorem cellAvgApprox2D_ex11_eq (f : (Fin 2 → ℝ) → ℝ) (h₀ a b : ℝ) :
    let fbar := multiCellAverage f ![h₀, h₀]
    let hvec : Fin 2 → ℝ := ![h₀, h₀]
    multiCellAvgApprox f hvec ![1, 1] ![a, b] =
      fbar ![a, b]
        - (1 / 24 : ℝ) * (axisEvenDiff fbar hvec 0 1 ![a, b] + axisEvenDiff fbar hvec 1 1 ![a, b])
        + (1 / 576 : ℝ) *
            ((fbar ![a - h₀, b - h₀] - 2 * fbar ![a - h₀, b] + fbar ![a - h₀, b + h₀]) +
             (-2 * fbar ![a, b - h₀] + 4 * fbar ![a, b] - 2 * fbar ![a, b + h₀]) +
             (fbar ![a + h₀, b - h₀] - 2 * fbar ![a + h₀, b] + fbar ![a + h₀, b + h₀])) := by
  intro fbar hvec
  rw [multiCellAvgApprox_apply]
  have hpi : (Fintype.piFinset fun l : Fin 2 ↦ Finset.range (![1, 1] l + 1)) =
      {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
    ext r
    simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_range]
    constructor
    · intro ⟨h0, h1⟩
      have hr0 : r 0 = 0 ∨ r 0 = 1 := by omega
      have hr1 : r 1 = 0 ∨ r 1 = 1 := by omega
      rcases hr0 with hr0 | hr0 <;> rcases hr1 with hr1 | hr1
      · left; ext l; fin_cases l <;> assumption
      · right; right; left; ext l; fin_cases l <;> assumption
      · right; left; ext l; fin_cases l <;> assumption
      · right; right; right; ext l; fin_cases l <;> assumption
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  rw [hpi, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    cellAvgCoeff_zero, cellAvgCoeff_one_to_five.1, Rat.cast_one, Rat.cast_neg, Rat.cast_div,
    Rat.cast_ofNat]
  have h00 : iterateAxisEvenDiff fbar hvec ![0, 0] ![a, b] = fbar ![a, b] := by
    rw [iterateAxisEvenDiff_apply]
    have hpi0 : (Fintype.piFinset fun l : Fin 2 ↦ Finset.range (2 * ![0, 0] l + 1)) =
        {![0, 0]} := by
      ext j
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_range]
      constructor
      · intro ⟨h0, h1⟩
        have hj0 : j 0 = 0 := by omega
        have hj1 : j 1 = 0 := by omega
        ext l; fin_cases l <;> assumption
      · rintro rfl; decide
    rw [hpi0, Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      one_mul, Int.cast_zero, sub_self, zero_mul, add_zero]
  have h10 : iterateAxisEvenDiff fbar hvec ![1, 0] ![a, b] =
      axisEvenDiff fbar hvec 0 1 ![a, b] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  have h01 : iterateAxisEvenDiff fbar hvec ![0, 1] ![a, b] =
      axisEvenDiff fbar hvec 1 1 ![a, b] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  have h11 : iterateAxisEvenDiff fbar hvec ![1, 1] ![a, b] =
      (fbar ![a - h₀, b - h₀] - 2 * fbar ![a - h₀, b] + fbar ![a - h₀, b + h₀]) +
        (-2 * fbar ![a, b - h₀] + 4 * fbar ![a, b] - 2 * fbar ![a, b + h₀]) +
        (fbar ![a + h₀, b - h₀] - 2 * fbar ![a + h₀, b] + fbar ![a + h₀, b + h₀]) := by
    rw [iterateAxisEvenDiff_apply, sum_piFinset_finSucc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.prod_univ_two, Fin.cons_zero]
    have hS1 : (Finset.range (2 * 1 + 1) : Finset ℕ) = {0, 1, 2} := by decide
    have hT1 : (Fintype.piFinset fun l : Fin 1 ↦ Finset.range (2 * ![1, 1] l.succ + 1)) =
        {![0], ![1], ![2]} := by
      ext j
      simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
        Fin.forall_fin_one, Finset.mem_range]
      constructor
      · intro hj
        have hj' : j 0 < 3 := by simpa using hj
        have hj0 : j 0 = 0 ∨ j 0 = 1 ∨ j 0 = 2 := by omega
        rcases hj0 with hj0 | hj0 | hj0
        · left; ext l; fin_cases l; exact hj0
        · right; left; ext l; fin_cases l; exact hj0
        · right; right; ext l; fin_cases l; exact hj0
      · rintro (rfl | rfl | rfl) <;> decide
    have h0_mem : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
    have h12 : (1 : ℕ) ≠ 2 := by decide
    have hv01 : (![0] : Fin 1 → ℕ) ≠ ![1] := fun h ↦ by simpa using congrFun h 0
    have hv02 : (![0] : Fin 1 → ℕ) ≠ ![2] := fun h ↦ by simpa using congrFun h 0
    have hv12 : (![1] : Fin 1 → ℕ) ≠ ![2] := fun h ↦ by simpa using congrFun h 0
    have hv0_mem : (![0] : Fin 1 → ℕ) ∉ ({![1], ![2]} : Finset (Fin 1 → ℕ)) := by
      simp [hv01, hv02]
    rw [hS1, hT1]
    simp only [Finset.sum_insert h0_mem, Finset.sum_pair h12,
      Finset.sum_insert hv0_mem, Finset.sum_pair hv12]
    have hpt : ∀ (x y : ℕ) (u v : ℝ),
        a + (((x : ℤ) - 1 : ℤ) : ℝ) * h₀ = u → b + (((y : ℤ) - 1 : ℤ) : ℝ) * h₀ = v →
        (fun l : Fin 2 ↦ ![a, b] l +
          ((((Fin.cons x ![y] : Fin 2 → ℕ) l : ℤ) -
            ((![1, 1] : Fin 2 → ℕ) l : ℤ) : ℤ) : ℝ) * hvec l) = ![u, v] := by
      intro x y u v hu hv
      ext l
      fin_cases l
      · exact hu
      · exact hv
    have e00 := hpt 0 0 (a - h₀) (b - h₀) (by norm_num; ring) (by norm_num; ring)
    have e01 := hpt 0 1 (a - h₀) b (by norm_num; ring) (by norm_num)
    have e02 := hpt 0 2 (a - h₀) (b + h₀) (by norm_num; ring) (by norm_num)
    have e10 := hpt 1 0 a (b - h₀) (by norm_num) (by norm_num; ring)
    have e11 := hpt 1 1 a b (by norm_num) (by norm_num)
    have e12 := hpt 1 2 a (b + h₀) (by norm_num) (by norm_num)
    have e20 := hpt 2 0 (a + h₀) (b - h₀) (by norm_num) (by norm_num; ring)
    have e21 := hpt 2 1 (a + h₀) b (by norm_num) (by norm_num)
    have e22 := hpt 2 2 (a + h₀) (b + h₀) (by norm_num) (by norm_num)
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    norm_num
    ring
  rw [h00, h10, h01, h11]
  ring

/-- Appendix A Example A.2 (Eq. (76), `L1004-1021`): explicit 2D `m = (2, 1)` stencil
with weights `1, -1/24, 3/640, 1/576, -1/5120`. -/
theorem cellAvgApprox2D_ex21_eq (f : (Fin 2 → ℝ) → ℝ) (h₀ a b : ℝ) :
    let fbar := multiCellAverage f ![h₀, h₀]
    let hvec : Fin 2 → ℝ := ![h₀, h₀]
    multiCellAvgApprox f hvec ![2, 1] ![a, b] =
      fbar ![a, b]
        - (1 / 24 : ℝ) * (axisEvenDiff fbar hvec 0 1 ![a, b] + axisEvenDiff fbar hvec 1 1 ![a, b])
        + (3 / 640 : ℝ) * axisEvenDiff fbar hvec 0 2 ![a, b]
        + (1 / 576 : ℝ) * iterateAxisEvenDiff fbar hvec ![1, 1] ![a, b]
        - (1 / 5120 : ℝ) * iterateAxisEvenDiff fbar hvec ![2, 1] ![a, b] := by
  intro fbar hvec
  rw [multiCellAvgApprox_apply]
  have hpi : (Fintype.piFinset fun l : Fin 2 ↦ Finset.range (![2, 1] l + 1)) =
      {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1], ![2, 1]} := by
    ext r
    simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_range]
    constructor
    · intro ⟨h0, h1⟩
      have hr0 : r 0 = 0 ∨ r 0 = 1 ∨ r 0 = 2 := by omega
      have hr1 : r 1 = 0 ∨ r 1 = 1 := by omega
      rcases hr0 with hr0 | hr0 | hr0 <;> rcases hr1 with hr1 | hr1
      · left; ext l; fin_cases l <;> assumption
      · right; right; right; left; ext l; fin_cases l <;> assumption
      · right; left; ext l; fin_cases l <;> assumption
      · right; right; right; right; left; ext l; fin_cases l <;> assumption
      · right; right; left; ext l; fin_cases l <;> assumption
      · right; right; right; right; right; ext l; fin_cases l <;> assumption
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  rw [hpi, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    cellAvgCoeff_zero, cellAvgCoeff_one_to_five.1, cellAvgCoeff_one_to_five.2.1, Rat.cast_one,
    Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
  have h00 : iterateAxisEvenDiff fbar hvec ![0, 0] ![a, b] = fbar ![a, b] := by
    rw [iterateAxisEvenDiff_apply]
    have hpi0 : (Fintype.piFinset fun l : Fin 2 ↦ Finset.range (2 * ![0, 0] l + 1)) =
        {![0, 0]} := by
      ext j
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_range]
      constructor
      · intro ⟨h0, h1⟩
        have hj0 : j 0 = 0 := by omega
        have hj1 : j 1 = 0 := by omega
        ext l; fin_cases l <;> assumption
      · rintro rfl; decide
    rw [hpi0, Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      one_mul, Int.cast_zero, sub_self, zero_mul, add_zero]
  have h10 : iterateAxisEvenDiff fbar hvec ![1, 0] ![a, b] =
      axisEvenDiff fbar hvec 0 1 ![a, b] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  have h20 : iterateAxisEvenDiff fbar hvec ![2, 0] ![a, b] =
      axisEvenDiff fbar hvec 0 2 ![a, b] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  have h01 : iterateAxisEvenDiff fbar hvec ![0, 1] ![a, b] =
      axisEvenDiff fbar hvec 1 1 ![a, b] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  rw [h00, h10, h20, h01]
  ring

/-- Section 2.2 3D Example (line 398): explicit 3D `m = (1, 1, 1)` stencil with weights
`1, -1/24, 1/576, -1/13824` and `O(h₀^4)` error rate. -/
theorem cellAvgApprox3D_ex111_eq (f : (Fin 3 → ℝ) → ℝ) (h₀ a b c : ℝ) :
    let fbar := multiCellAverage f ![h₀, h₀, h₀]
    let hvec : Fin 3 → ℝ := ![h₀, h₀, h₀]
    multiCellAvgApprox f hvec ![1, 1, 1] ![a, b, c] =
      fbar ![a, b, c]
        - (1 / 24 : ℝ) * (axisEvenDiff fbar hvec 0 1 ![a, b, c]
            + axisEvenDiff fbar hvec 1 1 ![a, b, c]
            + axisEvenDiff fbar hvec 2 1 ![a, b, c])
        + (1 / 576 : ℝ) * (iterateAxisEvenDiff fbar hvec ![1, 1, 0] ![a, b, c]
            + iterateAxisEvenDiff fbar hvec ![1, 0, 1] ![a, b, c]
            + iterateAxisEvenDiff fbar hvec ![0, 1, 1] ![a, b, c])
        - (1 / 13824 : ℝ) * iterateAxisEvenDiff fbar hvec ![1, 1, 1] ![a, b, c] := by
  intro fbar hvec
  rw [multiCellAvgApprox_apply]
  have hpi : (Fintype.piFinset fun l : Fin 3 ↦ Finset.range (![1, 1, 1] l + 1)) =
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
       ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]} := by
    ext r
    simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    constructor
    · intro hr
      have h0 : r 0 < 2 := by simpa using hr 0
      have h1 : r 1 < 2 := by simpa using hr 1
      have h2 : r 2 < 2 := by simpa using hr 2
      have hr0 : r 0 = 0 ∨ r 0 = 1 := by omega
      have hr1 : r 1 = 0 ∨ r 1 = 1 := by omega
      have hr2 : r 2 = 0 ∨ r 2 = 1 := by omega
      rcases hr0 with hr0 | hr0 <;> rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2
      · left; ext l; fin_cases l <;> assumption
      · right; right; right; left; ext l; fin_cases l <;> assumption
      · right; right; left; ext l; fin_cases l <;> assumption
      · right; right; right; right; right; right; left; ext l; fin_cases l <;> assumption
      · right; left; ext l; fin_cases l <;> assumption
      · right; right; right; right; right; left; ext l; fin_cases l <;> assumption
      · right; right; right; right; left; ext l; fin_cases l <;> assumption
      · right; right; right; right; right; right; right; ext l; fin_cases l <;> assumption
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  rw [hpi, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, cellAvgCoeff_zero, cellAvgCoeff_one_to_five.1,
    Rat.cast_one, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
  have h000 : iterateAxisEvenDiff fbar hvec ![0, 0, 0] ![a, b, c] = fbar ![a, b, c] := by
    rw [iterateAxisEvenDiff_apply]
    have hpi0 : (Fintype.piFinset fun l : Fin 3 ↦ Finset.range (2 * ![0, 0, 0] l + 1)) =
        {![0, 0, 0]} := by
      ext j
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, Finset.mem_range]
      constructor
      · intro hj
        have h0 : j 0 = 0 := Nat.lt_one_iff.mp (by simpa using hj 0)
        have h1 : j 1 = 0 := Nat.lt_one_iff.mp (by simpa using hj 1)
        have h2 : j 2 = 0 := Nat.lt_one_iff.mp (by simpa using hj 2)
        ext l; fin_cases l <;> assumption
      · rintro rfl; decide
    rw [hpi0, Finset.sum_singleton]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      one_mul, Int.cast_zero, sub_self, zero_mul, add_zero]
  have h100 : iterateAxisEvenDiff fbar hvec ![1, 0, 0] ![a, b, c] =
      axisEvenDiff fbar hvec 0 1 ![a, b, c] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  have h010 : iterateAxisEvenDiff fbar hvec ![0, 1, 0] ![a, b, c] =
      axisEvenDiff fbar hvec 1 1 ![a, b, c] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  have h001 : iterateAxisEvenDiff fbar hvec ![0, 0, 1] ![a, b, c] =
      axisEvenDiff fbar hvec 2 1 ![a, b, c] := by
    rw [axisEvenDiff_eq_iterate]; congr 2; ext l; fin_cases l <;> rfl
  rw [h000, h100, h010, h001]
  ring

/-- Non-vacuity witness for `multiCellAvgApprox_error_bound_of_le` on the 2D polynomial
`f(x, y) = x^4 + y^4` with `m = ![1, 1]`, `h = ![1, 1]`, `s = ![0, 0]`. -/
theorem exists_multiCellAvgApprox_nonvacuity :
    ∃ (m : Fin 2 → ℕ) (s h M : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ),
      (∀ l, 0 < h l) ∧ (∀ l, 0 ≤ M l) ∧
      (∀ l, ∀ x ∈ stencilBox s h m, ‖iteratedFDerivWithin ℝ (2 * m l + 2) f Set.univ x‖ ≤ M l) ∧
      |f s - multiCellAvgApprox f h m s| ≤
        (∏ l : Fin 2, ∑ r ∈ Finset.range (m l + 1), |(cellAvgCoeff r : ℝ)| * 4 ^ r) *
          ∑ l : Fin 2, |(cellAvgCoeff (m l + 1) : ℝ)| * M l * h l ^ (2 * m l + 2) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 4 + x 1 ^ 4
  have hf : ContDiff ℝ 4 f := by fun_prop
  let B := stencilBox (k := 2) ![0, 0] ![1, 1] ![1, 1]
  have hM : ∀ l : Fin 2, ∃ M_l : ℝ, 0 ≤ M_l ∧
      ∀ x ∈ B, ‖iteratedFDerivWithin ℝ (2 * (![1, 1] l) + 2) f Set.univ x‖ ≤ M_l := by
    intro l
    have hcont : ContinuousOn
        (fun x ↦ ‖iteratedFDerivWithin ℝ (2 * (![1, 1] l) + 2) f Set.univ x‖) B :=
      ((hf.of_le (by fin_cases l <;> simp)).contDiffOn.continuousOn_iteratedFDerivWithin
        le_rfl uniqueDiffOn_univ).norm.mono (Set.subset_univ _)
    obtain ⟨x_max, _, hx_max⟩ :=
      (isCompact_stencilBox _ _ _).exists_isMaxOn
        ⟨![0, 0], self_mem_stencilBox _ (fun l ↦ by fin_cases l <;> norm_num) _⟩ hcont
    exact ⟨‖iteratedFDerivWithin ℝ (2 * (![1, 1] l) + 2) f Set.univ x_max‖, norm_nonneg _, hx_max⟩
  choose M hM0 hMbd using hM
  refine ⟨![1, 1], ![0, 0], ![1, 1], M, f, fun l ↦ by fin_cases l <;> norm_num, hM0, hMbd, ?_⟩
  exact multiCellAvgApprox_error_bound_of_le (fun l ↦ by fin_cases l <;> norm_num)
    (Set.subset_univ _) uniqueDiffOn_univ (fun l ↦ by fin_cases l <;> norm_num)
    hf.contDiffOn hM0 hMbd

end Papers.arxiv_2112_10119
