module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Multivariate `C^k` Polynomial Approximation on Compact Subsets

This module provides a self-contained proof under standard Lean axioms of multivariate `C^k`
Weierstrass approximation on compact subsets `K ⊆ U` of `EuclideanSpace ℝ (Fin d)`: any function
`ψ` that is `C^k` on an open neighborhood `U` of a compact set `K` can be approximated arbitrarily
closely in all Fréchet derivatives of order `j ≤ k` uniformly on `K` by a multivariate polynomial
`p : MvPolynomial (Fin d) ℝ`.

The proof proceeds in three steps:
1. Smooth compactly supported mollification of `ψ` on `K` via
   `ContDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv`.
2. Rescaled Fourier-series approximation in `C^k` on the torus via
   `TauCeti.UnitAddTorus.exists_tendstoUniformlyOn_iteratedFDeriv_sum_cexp`.
3. One-dimensional Taylor polynomial approximation of each trigonometric ridge term
   `t ↦ (c * exp (I * t)).re`, transferred to `EuclideanSpace ℝ (Fin d)`.

This paper-local `C^k` multivariate polynomial approximation helper exists solely because the
upstream module `PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis` currently
fails to compile under Lean `v4.36.0` (at line 109, `Polynomial.isBoundedUnder_abs_atTop_iff`),
while pre-existing `PaperLib/` files cannot be modified from a paper formalization package.

## Main declarations

* `Papers.arxiv_2109_13359.exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn`:
  multivariate `C^k` Weierstrass approximation on compact subsets of an open set.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval Real

namespace Papers.arxiv_2109_13359

private lemma cdOfTop {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ∞} :
    ContDiff ℝ (n : WithTop ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℝ) (j m : ℕ) :
    iteratedDeriv j (iteratedDeriv m f) = iteratedDeriv (j + m) f := by
  induction j with
  | zero => simp
  | succ j ih => simp [iteratedDeriv_succ, ih, Nat.succ_add]

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) :=
  contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun j _ ↦ by
    rw [iteratedDeriv_comp_iteratedDeriv]
    exact hf.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

private lemma ridge_approx_transfer {d k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (w : EuclideanSpace ℝ (Fin d)) (b R ε : ℝ)
    (hR : ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R)
    (h1 : ∀ j ≤ k, ∀ t ∈ Icc (-R) R, |iteratedDeriv j f t| < ε / (max 1 ‖w‖) ^ k) :
    ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖ < ε := by
  set Cw : ℝ := (max 1 ‖w‖) ^ k
  have hCw : 0 < Cw := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)) k
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ w
  have hL : ‖L‖ ≤ ‖w‖ := (ContinuousLinearMap.opNorm_le_iff (norm_nonneg w)).mpr fun y ↦ by
    simpa [L, Real.norm_eq_abs] using abs_real_inner_le_norm w y
  intro j hj x hx
  have hcomp := L.norm_iteratedFDeriv_comp_right_le (f := fun t ↦ f (t + b))
    (hf.comp (contDiff_id.add contDiff_const)) x (by exact_mod_cast hj)
  have hnm : iteratedDeriv j (fun t ↦ f (t + b)) (L x) = iteratedDeriv j f (⟪w, x⟫_ℝ + b) := by
    simp [L, iteratedDeriv_comp_add_const]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hnm] at hcomp
  have hpow : ‖L‖ ^ j ≤ Cw := (pow_le_pow_left₀ (norm_nonneg L) hL j).trans
    ((pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) j).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖w‖) hj))
  calc ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖
      ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * ‖L‖ ^ j := hcomp
    _ ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * Cw := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ < (ε / Cw) * Cw := mul_lt_mul_of_pos_right (h1 j hj _ (hR x hx)) hCw
    _ = ε := div_mul_cancel₀ ε hCw.ne'

private lemma compact_inner_add_bound {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const : Continuous
      fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hR x hx).trans (le_max_left R 0))⟩

private lemma norm_iteratedFDeriv_sub_triangle {d j : ℕ}
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hfg : ContDiffAt ℝ j (fun y ↦ f y - g y) x) (hgh : ContDiffAt ℝ j (fun y ↦ g y - h y) x)
    {ε₁ ε₂ : ℝ} (h1 : ‖iteratedFDeriv ℝ j (fun y ↦ f y - g y) x‖ < ε₁)
    (h2 : ‖iteratedFDeriv ℝ j (fun y ↦ g y - h y) x‖ < ε₂) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y - h y) x‖ < ε₁ + ε₂ := by
  rw [show (fun y ↦ f y - h y) = (fun y ↦ f y - g y) + (fun y ↦ g y - h y) from
    funext fun _ ↦ by simp only [Pi.add_apply]; ring, iteratedFDeriv_add_apply hfg hgh]
  exact (norm_add_le _ _).trans_lt (add_lt_add h1 h2)

private lemma mvPoly_eval_linComb {d : ℕ} (v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (∑ i : Fin d, v i • MvPolynomial.X i) = ⟪WithLp.toLp 2 v, x⟫_ℝ := by
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_comm]

private lemma mvPoly_eval_ridgePoly {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (M : ℕ) (a : ℕ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval y.ofLp (∑ m ∈ Finset.range M,
      MvPolynomial.C (a m) * (∑ i : Fin d, w.ofLp i • MvPolynomial.X i) ^ m) =
      ∑ m ∈ Finset.range M, a m * ⟪w, y⟫_ℝ ^ m := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_pow, mvPoly_eval_linComb w.ofLp y]

private lemma contDiff_mvPoly {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ a))
  | add _ _ h1 h2 => simpa [map_add] using h1.add h2
  | mul_X _ i ih =>
    simpa [map_mul, MvPolynomial.eval_X] using ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma iteratedDeriv_taylorWithinEval_univ (f : ℝ → ℝ) (M j : ℕ) :
    iteratedDeriv j (taylorWithinEval f (M + j) univ 0) =
      taylorWithinEval (iteratedDeriv j f) M univ 0 := by
  induction j generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    have hd : deriv (taylorWithinEval f (M + (j + 1)) univ 0) =
        taylorWithinEval (deriv f) (M + j) univ 0 := funext fun x ↦ by
      rw [show M + (j + 1) = (M + j) + 1 by omega]
      simpa [derivWithin_univ] using
        (hasDerivAt_taylorWithinEval_succ (s := univ) (x₀ := 0) (x := x) f (M + j)).deriv
    rw [iteratedDeriv_succ', hd, ih (deriv f), ← iteratedDeriv_succ']

private lemma iteratedDeriv_re_mul_cexp (c : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun u : ℝ ↦ (c * Complex.exp (I * (u : ℂ))).re) t =
      (c * I ^ m * Complex.exp (I * (t : ℂ))).re := by
  induction m generalizing c t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have hd : deriv (fun u : ℝ ↦ (c * Complex.exp (I * (u : ℂ))).re) =
        fun u : ℝ ↦ (c * I * Complex.exp (I * (u : ℂ))).re := funext fun u ↦ by
      have hI : HasDerivAt (fun x : ℝ ↦ I * (x : ℂ)) I u := by
        simpa using (hasDerivAt_id u).ofReal_comp.const_mul I
      have h1 : HasDerivAt (fun x : ℝ ↦ c * Complex.exp (I * (x : ℂ)))
          (c * (I * Complex.exp (I * (u : ℂ)))) u := by
        simpa [mul_comm] using hI.cexp.const_mul c
      have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1).deriv
      change deriv (Complex.reCLM ∘ fun x : ℝ ↦ c * Complex.exp (I * (x : ℂ))) u = _
      rw [h2]
      simp [Complex.reCLM_apply, mul_assoc]
    rw [iteratedDeriv_succ', hd, ih (c * I) t]
    congr 1
    ring

private lemma exists_poly_approx_re_mul_cexp (c : ℂ) (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (a : ℕ → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
      |iteratedDeriv j (fun u : ℝ ↦ (∑ m ∈ Finset.range M, a m * u ^ m) -
        (c * Complex.exp (I * (u : ℂ))).re) t| < ε := by
  let f : ℝ → ℝ := fun u ↦ (c * Complex.exp (I * (u : ℂ))).re
  have hf_cd : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp
    (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))
  set η : ℝ := ε / (‖c‖ + 1)
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (Real.summable_pow_div_factorial R).tendsto_atTop_zero) η hη
  let M := N₀ + k
  let a (m : ℕ) : ℝ := (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0
  refine ⟨M + 1, a, fun j hj t ht ↦ ?_⟩
  have hpoly_eq : (fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), a m * u ^ m) =
      taylorWithinEval f M univ 0 := funext fun u ↦ by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [a, smul_eq_mul]
    ring
  have hpoly_cd : ContDiff ℝ ∞ (taylorWithinEval f M univ 0) := by
    rw [← hpoly_eq]
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_id.pow m)
  rw [show (fun u ↦ (∑ m ∈ Finset.range (M + 1), a m * u ^ m) - f u) =
      fun u ↦ taylorWithinEval f M univ 0 u - f u from by simp_rw [← hpoly_eq],
    iteratedDeriv_fun_sub (cdOfTop hpoly_cd).contDiffAt (cdOfTop hf_cd).contDiffAt]
  have hMsplit : M = (M - j) + j := (Nat.sub_add_cancel (hj.trans (Nat.le_add_left k N₀))).symm
  have hTD : iteratedDeriv j (taylorWithinEval f M univ 0) t =
      taylorWithinEval (iteratedDeriv j f) (M - j) univ 0 t := by
    conv_lhs => rw [hMsplit]
    exact congrFun (iteratedDeriv_taylorWithinEval_univ f (M - j) j) t
  rw [hTD]
  rcases eq_or_ne (0 : ℝ) t with rfl | hne
  · simpa using hε
  · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := iteratedDeriv j f)
      (n := M - j) hne (cdOfTop (contDiff_iteratedDeriv_top hf_cd j)).contDiffOn
    have hteq : taylorWithinEval (iteratedDeriv j f) (M - j) (uIcc 0 t) 0 t =
        taylorWithinEval (iteratedDeriv j f) (M - j) univ 0 t := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (cdOfTop (contDiff_iteratedDeriv_top hf_cd j)).contDiffAt left_mem_uIcc]
    rw [hteq] at hx'
    rw [abs_sub_comm, hx', sub_zero]
    have hderiv_le : |iteratedDeriv (M - j + 1) (iteratedDeriv j f) x'| ≤ ‖c‖ := by
      rw [iteratedDeriv_comp_iteratedDeriv, iteratedDeriv_re_mul_cexp]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_exp]
      simp
    have ht_le : |t| ≤ R := abs_le.mpr ht
    have htail : R ^ (M - j + 1) / ((M - j + 1).factorial : ℝ) < η := by
      have hd := hN₀ (M - j + 1) (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    calc |iteratedDeriv (M - j + 1) (iteratedDeriv j f) x' * t ^ (M - j + 1) /
            ((M - j + 1).factorial : ℝ)|
        = |iteratedDeriv (M - j + 1) (iteratedDeriv j f) x'| *
            (|t| ^ (M - j + 1) / ((M - j + 1).factorial : ℝ)) := by
          rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_assoc]
      _ ≤ ‖c‖ * (R ^ (M - j + 1) / ((M - j + 1).factorial : ℝ)) := by gcongr
      _ ≤ ‖c‖ * η := mul_le_mul_of_nonneg_left htail.le (norm_nonneg c)
      _ < (‖c‖ + 1) * η := mul_lt_mul_of_pos_right (lt_add_one ‖c‖) hη
      _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma eventually_forall_le {ι : Type*} {l : Filter ι} {k : ℕ}
    (P : ℕ → ι → Prop) (h : ∀ j ≤ k, ∀ᶠ a in l, P j a) : ∀ᶠ a in l, ∀ j ≤ k, P j a :=
  ((Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun j hj ↦
    h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono fun _ ha j hj ↦
      ha j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma exists_trigSum_approx_of_contDiff_hasCompactSupport {d k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
      (freq : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦
        (∑ n ∈ s, (c n * Complex.exp (I * (⟪freq n, y⟫_ℝ : ℂ))).re) - φ y) x‖ < η := by
  obtain ⟨B, hB⟩ := (hK.union hφ_supp.isCompact).exists_bound_of_continuousOn
    continuous_id.continuousOn
  let B' := max B 0
  let r := 1 / (2 * (B' + 1))
  have hrpos : 0 < r := by positivity
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv
  let S_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) := r • e.toContinuousLinearMap
  let S_inv : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := r⁻¹ • e.symm.toContinuousLinearMap
  have hS_li (x : EuclideanSpace ℝ (Fin d)) : S_inv (S_lin x) = x := by
    ext i; simp [S_inv, S_lin, e, hrpos.ne']
  have hS_ri (y : Fin d → ℝ) : S_lin (S_inv y) = y := by
    ext i; simp [S_inv, S_lin, e, hrpos.ne']
  have hS_ball : ∀ x ∈ K ∪ tsupport φ, S_lin x ∈ ball (0 : Fin d → ℝ) (1 / 2) := fun x hx ↦ by
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff (by norm_num)).mpr fun i ↦ ?_
    have hxi : |x.ofLp i| ≤ B' :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x.ofLp i| ≤ ‖x‖).trans
        ((hB x hx).trans (le_max_left _ _))
    change |r * x.ofLp i| < 1 / 2
    rw [abs_mul, abs_of_pos hrpos]
    calc r * |x.ofLp i| ≤ r * B' := mul_le_mul_of_nonneg_left hxi hrpos.le
      _ < r * (B' + 1) := mul_lt_mul_of_pos_left (lt_add_one B') hrpos
      _ = 1 / 2 := by simp only [r]; field_simp [(by positivity : B' + 1 ≠ 0)]
  let g : (Fin d → ℝ) → ℂ := fun y ↦ (φ (S_inv y) : ℂ)
  have hg_cd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (hφ_cd.comp S_inv.contDiff)
  have hg_supp : Function.support g ⊆ ball (0 : Fin d → ℝ) (1 / 2) := fun y hy ↦ by
    simpa [hS_ri y] using hS_ball (S_inv y) (Or.inr (subset_tsupport φ (by simpa [g] using hy)))
  obtain ⟨c, hc⟩ :=
    TauCeti.UnitAddTorus.exists_tendstoUniformlyOn_iteratedFDeriv_sum_cexp hg_cd hg_supp
  set CS : ℝ := (max 1 ‖S_lin‖) ^ k
  have hCS : 0 < CS := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) k
  obtain ⟨s, hs⟩ := (eventually_forall_le (k := k)
    (fun j (s : Finset (Fin d → ℤ)) ↦ ∀ y ∈ ball (0 : Fin d → ℝ) (1 / 2),
      dist (iteratedFDeriv ℝ j (fun z ↦ ∑ n ∈ s,
        c n * Complex.exp (2 * π * I * ∑ i, (n i : ℂ) * z i)) y)
        (iteratedFDeriv ℝ j g y) < η / CS)
    fun j _ ↦ (Metric.tendstoUniformlyOn_iff.mp (hc j) (η / CS) (by positivity)).mono
      fun _ h' y hy ↦ by rw [dist_comm]; exact h' y hy).exists
  let freq (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ 2 * π * r * (n i : ℝ)
  let Q_s : (Fin d → ℝ) → ℂ := fun z ↦
    ∑ n ∈ s, c n * Complex.exp (2 * π * I * ∑ i, (n i : ℂ) * z i)
  have hQs_cd : ContDiff ℝ ∞ Q_s := ContDiff.sum fun _ _ ↦ contDiff_const.mul
    ((contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)))).cexp)
  have htrig_eq (x : EuclideanSpace ℝ (Fin d)) :
      (∑ n ∈ s, (c n * Complex.exp (I * (⟪freq n, x⟫_ℝ : ℂ))).re) = (Q_s (S_lin x)).re := by
    simp only [Q_s, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2
    apply congrArg Complex.exp
    have hin : ⟪freq n, x⟫_ℝ = ∑ i : Fin d, 2 * π * r * (n i : ℝ) * x.ofLp i := by
      simp [freq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hin]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSx : S_lin x i = r * x.ofLp i := rfl
    rw [hSx]
    push_cast
    ring
  refine ⟨s, c, freq, fun j hj x hx ↦ ?_⟩
  have hdiff : (fun y ↦ (∑ n ∈ s, (c n * Complex.exp (I * (⟪freq n, y⟫_ℝ : ℂ))).re) - φ y) =
      Complex.reCLM ∘ ((Q_s - g) ∘ S_lin) :=
    funext fun y ↦ by rw [htrig_eq y]; simp [g, hS_li y]
  rw [hdiff]
  have hQg_cd : ContDiff ℝ ∞ (Q_s - g) := hQs_cd.sub hg_cd
  have hre_le : ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ ((Q_s - g) ∘ S_lin)) x‖ ≤
      ‖iteratedFDeriv ℝ j ((Q_s - g) ∘ S_lin) x‖ := by
    rw [Complex.reCLM.iteratedFDeriv_comp_left
      (hQg_cd.comp S_lin.contDiff).contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    simpa using (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr
        fun z ↦ by simpa using Complex.abs_re_le_norm z) (norm_nonneg _))
  have hdist : ‖iteratedFDeriv ℝ j (Q_s - g) (S_lin x)‖ < η / CS := by
    rw [iteratedFDeriv_sub_apply (cdOfTop hQs_cd).contDiffAt (cdOfTop hg_cd).contDiffAt,
      ← dist_eq_norm]
    exact hs j hj (S_lin x) (hS_ball x (Or.inl hx))
  calc ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ ((Q_s - g) ∘ S_lin)) x‖
      ≤ ‖iteratedFDeriv ℝ j (Q_s - g) (S_lin x)‖ * ‖S_lin‖ ^ j :=
        hre_le.trans (S_lin.norm_iteratedFDeriv_comp_right_le (i := j) (hQs_cd.sub hg_cd) x
          (WithTop.coe_le_coe.mpr le_top))
    _ ≤ ‖iteratedFDeriv ℝ j (Q_s - g) (S_lin x)‖ * CS := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖S_lin‖) j).trans
          (pow_le_pow_right₀ (le_max_left 1 ‖S_lin‖) hj)) (norm_nonneg _)
    _ < (η / CS) * CS := mul_lt_mul_of_pos_right hdist hCS
    _ = η := div_mul_cancel₀ _ hCS.ne'

/-- **Multivariate `C^k` Weierstrass approximation (open-neighborhood version).**
Any function that is `C^k` on an open neighborhood `U` of a compact subset `K` of
`EuclideanSpace ℝ (Fin d)` can be approximated arbitrarily closely in all Fréchet derivatives
of order `j ≤ k`, uniformly on `K`, by a multivariate polynomial. -/
theorem exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn {d k : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp p - ψ y) x‖ < ε := by
  obtain ⟨gseq, L, hL, _, hg_smooth, hg_lim⟩ :=
    hψ.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hKU
  obtain ⟨n₀, hn₀⟩ := (eventually_forall_le (k := k)
    (fun j n ↦ ∀ x ∈ K, dist (iteratedFDeriv ℝ j (gseq n) x) (iteratedFDeriv ℝ j ψ x) < ε / 3)
    fun j hj ↦ (Metric.tendstoUniformlyOn_iff.mp (hg_lim j (by exact_mod_cast hj)) (ε / 3)
      (by positivity)).mono fun _ hn x hx ↦ by rw [dist_comm]; exact hn x hx).exists
  let φ := gseq n₀
  have hφ_cd : ContDiff ℝ ∞ φ := (hg_smooth n₀).1
  have hφ_supp : HasCompactSupport φ :=
    hL.of_isClosed_subset (isClosed_tsupport φ) (hg_smooth n₀).2
  have hφ_approx (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j (fun y ↦ φ y - ψ y) x‖ < ε / 3 := by
    change ‖iteratedFDeriv ℝ j (φ - ψ) x‖ < ε / 3
    rw [iteratedFDeriv_sub_apply (cdOfTop hφ_cd).contDiffAt
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))), ← dist_eq_norm]
    exact hn₀ j hj x hx
  obtain ⟨s, c, freq, htrig_approx⟩ :=
    exists_trigSum_approx_of_contDiff_hasCompactSupport hK hφ_cd hφ_supp (div_pos hε three_pos)
  let trigTerm (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (c n * Complex.exp (I * (⟪freq n, y⟫_ℝ : ℂ))).re
  have hterm_cd (n : Fin d → ℤ) : ContDiff ℝ ∞ (trigTerm n) := Complex.reCLM.contDiff.comp
    (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.inner ℝ contDiff_id))).cexp))
  have htrig_cd : ContDiff ℝ ∞ (fun y ↦ ∑ n ∈ s, trigTerm n y) := ContDiff.sum fun n _ ↦ hterm_cd n
  have hpoly_term (n : Fin d → ℤ) : ∃ q : MvPolynomial (Fin d) ℝ, ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp q - trigTerm n y) x‖ <
        (ε / 3) / ((s.card : ℝ) + 1) := by
    obtain ⟨Rn, hRn0, hRn⟩ := compact_inner_add_bound hK (freq n) 0
    have hε' : 0 < (ε / 3) / ((s.card : ℝ) + 1) :=
      div_pos (div_pos hε three_pos) (Nat.cast_add_one_pos s.card)
    obtain ⟨M, a, hM⟩ := exists_poly_approx_re_mul_cexp (c n) k hRn0 (div_pos hε'
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖freq n‖)) k))
    refine ⟨∑ m ∈ Finset.range M,
      MvPolynomial.C (a m) * (∑ i : Fin d, (freq n).ofLp i • MvPolynomial.X i) ^ m,
      fun j hj x hx ↦ ?_⟩
    let f1 : ℝ → ℝ := fun u ↦ (∑ m ∈ Finset.range M, a m * u ^ m) -
      (c n * Complex.exp (I * (u : ℂ))).re
    have hf1_cd : ContDiff ℝ (k : ℕ∞) f1 := cdOfTop ((ContDiff.sum fun m _ ↦ contDiff_const.mul
      (contDiff_id.pow m)).sub (Complex.reCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))))
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp
          (∑ m ∈ Finset.range M, MvPolynomial.C (a m) *
            (∑ i : Fin d, (freq n).ofLp i • MvPolynomial.X i) ^ m) - trigTerm n y) =
        fun y ↦ f1 (⟪freq n, y⟫_ℝ + 0) :=
      funext fun y ↦ by rw [mvPoly_eval_ridgePoly (freq n) M a y, add_zero]
    rw [heq]
    exact ridge_approx_transfer hf1_cd (freq n) 0 Rn _ hRn hM j hj x hx
  choose q hq using hpoly_term
  refine ⟨∑ n ∈ s, q n, fun j hj x hx ↦ ?_⟩
  have hp_trig : ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp (∑ n ∈ s, q n) -
      ∑ n ∈ s, trigTerm n y) x‖ < ε / 3 := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (∑ n ∈ s, q n) -
        ∑ n ∈ s, trigTerm n y) = fun y ↦ ∑ n ∈ s, (MvPolynomial.eval y.ofLp (q n) - trigTerm n y) :=
      funext fun _ ↦ by simp [map_sum, Finset.sum_sub_distrib]
    rw [heq, iteratedFDeriv_fun_sum_apply fun n _ ↦
      (cdOfTop ((contDiff_mvPoly (q n)).sub (hterm_cd n))).contDiffAt]
    calc ‖∑ n ∈ s, iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp (q n) - trigTerm n y) x‖
        ≤ ∑ n ∈ s,
            ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp (q n) - trigTerm n y) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, (ε / 3) / ((s.card : ℝ) + 1) :=
          Finset.sum_le_sum fun n _ ↦ (hq n j hj x hx).le
      _ = (s.card : ℝ) * ((ε / 3) / ((s.card : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ((s.card : ℝ) + 1) * ((ε / 3) / ((s.card : ℝ) + 1)) := mul_lt_mul_of_pos_right
          (lt_add_one _) (div_pos (div_pos hε three_pos) (Nat.cast_add_one_pos s.card))
      _ = ε / 3 := mul_div_cancel₀ _ (Nat.cast_add_one_pos s.card).ne'
  have hmid := norm_iteratedFDeriv_sub_triangle
    (cdOfTop ((contDiff_mvPoly _).sub htrig_cd)).contDiffAt
    (cdOfTop (htrig_cd.sub hφ_cd)).contDiffAt hp_trig (htrig_approx j hj x hx)
  have hfin := norm_iteratedFDeriv_sub_triangle (cdOfTop ((contDiff_mvPoly _).sub hφ_cd)).contDiffAt
    ((cdOfTop hφ_cd).contDiffAt.sub
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))))
    hmid (hφ_approx j hj x hx)
  linarith

end Papers.arxiv_2109_13359
