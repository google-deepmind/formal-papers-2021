module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu,
   "Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities", arXiv:2108.04522 (v1),
   https://arxiv.org/abs/2108.04522. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2108_04522.GradientRemainders
public import Papers.arxiv_2108_04522.MonomialSobolev

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2108_04522.DifferentialRemainders
import Papers.arxiv_2108_04522.MonomialTransport
import TauCeti.Analysis.Calculus.Gradient

/-!
# Orthant Hardy-Sobolev-Maz'ya and Hardy-Poincaré Remainder Inequalities

This module formalizes the superquadratic Hardy-Sobolev-Maz'ya inequalities on open subsets of
the first orthant `ℝ_*^n` and orthant balls `B_R ∩ ℝ_*^n`, the explicit `2n / (p R)` orthant
Hardy-Poincaré inequality on `B_R ∩ ℝ_*^n`, and non-degenerate smooth bump test-function
witnesses on `orthantBall` and `halfSpaceBall` in Lean with standard axioms for
`arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.orthant_hardy_sobolev_mazya_le`:
  Hardy-Sobolev-Maz'ya inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`, `2 < p < 2n`).
* `Papers.arxiv_2108_04522.orthant_hardy_sobolev_mazya_ball_le`:
  unweighted critical Sobolev remainder form on `orthantBall n R` (`2 ≤ n`, `2 < p < 2n`, `0 < R`).
* `Papers.arxiv_2108_04522.orthant_hardy_poincare_remainder_ball_le`:
  explicit Hardy-Poincaré remainder inequality with constant `(2n / (p R))^p / (2^{p-1} - 1)` on
  `orthantBall n R` (`2 ≤ n`, `2 < p`, `0 < R`).
* `Papers.arxiv_2108_04522.exists_nonneg_nonzero_testFunction_orthantBall`,
  `Papers.arxiv_2108_04522.exists_nonneg_nonzero_testFunction_halfSpaceBall`:
  nonnegative, nonzero smooth test functions supported inside `orthantBall n R` and
  `halfSpaceBall n R` for all `2 ≤ n` and `0 < R`.
* `Papers.arxiv_2108_04522.orthant_remainders_nonvacuity_witness`,
  `Papers.arxiv_2108_04522.differential_remainders_nonvacuity_witness`:
  joint non-vacuity witnesses instantiating the orthant and distributional-divergence remainder
  inequalities on intended domains.

## Source correspondence

* `main.tex` (`arXiv:2108.04522v1`):
  * Section 2, Theorem 2.3 / Equation `(2.12)` (internal helper on `orthantBall n R`).
  * Section 3, Theorem 3.1 / Equations `(3.2)` and `(3.3)`:
    `orthant_hardy_sobolev_mazya_le`, `orthant_hardy_sobolev_mazya_ball_le`.
  * Section 3, Theorem 3.2 / Equation `(3.11)`:
    `orthant_hardy_poincare_remainder_ball_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Orthant monomial-weight helpers and Hardy-Sobolev-Maz'ya inequalities -/

private lemma two_rpow_sub_one_pos_of_two_lt {p : ℝ} (hp : 2 < p) :
    0 < (2 : ℝ) ^ (p - 1) - 1 := by
  have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_zero] at h0
  linarith

private lemma integrableOn_mul_abs_rpow_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContinuousOn w Ω) {q : ℝ} (hq : 0 < q) (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ w x * |φ x| ^ q) Ω volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℝ := fun x ↦ w x * |φ x| ^ q
  have hsupp : Function.support g ⊆ tsupport (φ : E → ℝ) := fun x hx ↦ by
    by_contra hnot
    apply hx
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    dsimp only [g]
    rw [h0, abs_zero, Real.zero_rpow hq.ne', mul_zero]
  have hts : tsupport g ⊆ (Ω : Set E) :=
    (closure_minimal hsupp (isClosed_tsupport _)).trans φ.tsupport_subset
  have hcomp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    φ.hasCompactSupport hsupp
  have hcont : ContinuousOn g Ω :=
    hw.mul (((φ.contDiff.continuous.abs).rpow_const fun _ ↦ Or.inr hq.le).continuousOn)
  have hg_int_ts : Integrable g (volume.restrict (tsupport g)) :=
    ((hcont.mono hts).integrableOn_compact hcomp).integrable
  have hg_int : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).mp hg_int_ts
  exact hg_int.integrableOn

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma coordProd_le_div_sqrt_pow_of_mem_orthantBall {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ orthantBall n R) :
    coordProd x ≤ (R / Real.sqrt n) ^ n := by
  have hx_norm : ‖x‖ < R := ((mem_orthantBall_iff x).mp hx).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum_w : ∑ _i : Fin n, (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ) / n) (fun i ↦ x i ^ 2)
    (fun _ _ ↦ by positivity) hsum_w (fun i _ ↦ sq_nonneg (x i))
  have hlhs : ∏ i : Fin n, (x i ^ 2) ^ ((1 : ℝ) / n) = (coordProd x ^ 2) ^ ((1 : ℝ) / n) := by
    rw [← prod_rpow_of_nonneg Finset.univ (fun i ↦ x i ^ 2) (fun i _ ↦ sq_nonneg (x i)),
      coordProd_apply, Finset.prod_pow]
  have hrhs : ∑ i : Fin n, ((1 : ℝ) / n) * (x i ^ 2) = ‖x‖ ^ 2 / n := by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : Fin n, ‖x i‖ ^ 2 = ∑ i : Fin n, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    ring
  rw [hlhs, hrhs] at hamgm
  have hpow : coordProd x ^ 2 ≤ (R ^ 2 / n) ^ n := by
    have hle : (coordProd x ^ 2) ^ ((1 : ℝ) / n) ≤ R ^ 2 / n := by
      refine hamgm.trans (div_le_div_of_nonneg_right ?_ hn_pos.le)
      exact pow_le_pow_left₀ (norm_nonneg x) hx_norm.le 2
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hle hn_pos.le
    rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hr
    exact hr
  have hrhs_eq : (R ^ 2 / n) ^ n = ((R / Real.sqrt n) ^ n) ^ 2 := by
    rw [div_pow, ← pow_mul, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm n 2,
      pow_mul (Real.sqrt n) 2 n, Real.sq_sqrt hn_pos.le, mul_comm 2 n]
  rw [hrhs_eq] at hpow
  have hcp_nn : 0 ≤ coordProd x := (coordProd_pos_of_mem_firstOrthant
    (orthantBall_le_firstOrthant n R hx)).le
  exact (sq_le_sq₀ hcp_nn (by positivity)).mp hpow

/-- Superquadratic orthant Hardy-Sobolev-Maz'ya inequality on any open subset
`Ω ≤ firstOrthant n` for `2 ≤ n` and `2 < p < 2 * n`. -/
theorem orthant_hardy_sobolev_mazya_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    (hpD : p < 2 * (n : ℝ)) {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n)
    (φ : 𝓓(Ω, ℝ)) :
    ((1 / p ^ p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * orthantHomogSobolevConst n 1 p ^ p *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          coordProd x ^ (-p / (2 * (n : ℝ) - p)) *
            |φ x| ^ (2 * (n : ℝ) * p / (2 * (n : ℝ) - p))) ^
          ((2 * (n : ℝ) - p) / (2 * (n : ℝ)))) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let D : ℝ := 2 * (n : ℝ)
  let E := EuclideanSpace ℝ (Fin n)
  let A : Fin n → ℝ := fun _ ↦ 1
  have hn1 : 1 ≤ n := by omega
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hA : ∀ i : Fin n, 0 ≤ A i := fun _ ↦ zero_le_one
  have hdim : monomialDim A = D := by
    dsimp only [A, D]
    rw [monomialDim_const]
    ring
  have hD_pos : 0 < D := hp0.trans hpD
  have hDp_pos : 0 < D - p := sub_pos.mpr hpD
  have hDp : p < monomialDim A := by rw [hdim]; exact hpD
  have hΩA : Ω ≤ monomialDomain A := by
    intro x hx
    rw [mem_monomialDomain_iff]
    intro i _
    exact (mem_firstOrthant_iff x).mp (hΩ hx) i
  let ψ : 𝓓(Ω, ℝ) := orthantTestMul hΩ p φ
  have hhardy := orthant_hardy_gradient_remainder_le hn hp.le hΩ φ
  have hsob := cabre_ros_oton_sobolev_subdomain hn1 hA hp1 hDp hΩA ψ
  dsimp only at hsob
  rw [hdim, ← orthantHomogSobolevConst_def n 1 p] at hsob
  have hS_pos : 0 < orthantHomogSobolevConst n 1 p := by
    refine orthantHomogSobolevConst_pos hn1 zero_le_one hp1 ?_
    linarith [hpD]
  have hpStar_val : monomialConjugate D p = D * p / (D - p) := monomialConjugate_apply D p
  have hval_nn : 0 ≤ ∫ x in (Ω : Set E), monomialWeight A x * |ψ x| ^ monomialConjugate D p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
      mul_nonneg (monomialWeight_nonneg A x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hgrad_nn : 0 ≤ ∫ x in (Ω : Set E), monomialWeight A x * ‖∇ (ψ : E → ℝ) x‖ ^ p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
      mul_nonneg (monomialWeight_nonneg A x) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsob_pow := Real.rpow_le_rpow
    (mul_nonneg hS_pos.le (Real.rpow_nonneg hval_nn _)) hsob hp0.le
  rw [Real.mul_rpow hS_pos.le (Real.rpow_nonneg hval_nn _), ← Real.rpow_mul hval_nn,
    ← Real.rpow_mul hgrad_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hsob_pow
  have hexp : (1 / monomialConjugate D p) * p = (D - p) / D := by
    rw [hpStar_val]
    have := hp0.ne'; have := hD_pos.ne'; have := hDp_pos.ne'
    field_simp
  rw [hexp, hpStar_val] at hsob_pow
  have hW_eq : ∀ x ∈ (Ω : Set E), monomialWeight A x = coordProd x := fun x hx ↦ by
    have hxf := (mem_firstOrthant_iff x).mp (hΩ hx)
    rw [monomialWeight_apply, coordProd_apply]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [A]
      rw [abs_of_pos (hxf i), Real.rpow_one]
  have hval_eq : ∫ x in (Ω : Set E), monomialWeight A x * |ψ x| ^ (D * p / (D - p)) =
      ∫ x in (Ω : Set E), coordProd x ^ (-p / (D - p)) * |φ x| ^ (D * p / (D - p)) := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hxf : x ∈ firstOrthant n := hΩ hx
    have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hxf
    rw [hW_eq x hx, orthantTestMul_apply hΩ p φ hxf, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hcp.le _),
      Real.mul_rpow (Real.rpow_nonneg hcp.le _) (abs_nonneg _), ← Real.rpow_mul hcp.le,
      ← mul_assoc]
    congr 1
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one (coordProd x)]
    rw [← Real.rpow_add hcp]
    congr 1
    have := hp0.ne'; have := hDp_pos.ne'
    field_simp
    ring
  have hgrad_eq : ∫ x in (Ω : Set E), monomialWeight A x * ‖∇ (ψ : E → ℝ) x‖ ^ p =
      ∫ x in (Ω : Set E), coordProd x * ‖∇ (ψ : E → ℝ) x‖ ^ p :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hW_eq x hx]
  rw [hval_eq, hgrad_eq] at hsob_pow
  have hc_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos_of_two_lt hp
  have hmul := mul_le_mul_of_nonneg_left hsob_pow (div_nonneg zero_le_one hc_pos.le)
  rw [← mul_assoc] at hmul
  dsimp only [ψ] at hmul
  linarith

/-- Unweighted critical Sobolev remainder form of the superquadratic orthant Hardy-Sobolev-Maz'ya
inequality on `orthantBall n R` for `2 ≤ n`, `2 < p < 2 * n`, and `0 < R`. -/
theorem orthant_hardy_sobolev_mazya_ball_le {n : ℕ} (hn : 2 ≤ n) {p R : ℝ} (hp : 2 < p)
    (hpD : p < 2 * (n : ℝ)) (hR : 0 < R) (φ : 𝓓(orthantBall n R, ℝ)) :
    let D := 2 * (n : ℝ)
    let C := (orthantHomogSobolevConst n 1 p ^ p / ((2 : ℝ) ^ (p - 1) - 1)) *
      (Real.sqrt n / R) ^ (p / 2)
    ((1 / p ^ p) *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      (C * (∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        |φ x| ^ (D * p / (D - p))) ^ ((D - p) / D)) ≤
      ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  intro D C
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : 0 < D := hp0.trans hpD
  have hDp_pos : 0 < D - p := sub_pos.mpr hpD
  have hmain := orthant_hardy_sobolev_mazya_le hn hp hpD (orthantBall_le_firstOrthant n R) φ
  let pStar : ℝ := D * p / (D - p)
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hD_pos hp0) hDp_pos
  have hS_nn : 0 ≤ orthantHomogSobolevConst n 1 p ^ p := by
    have hS_pos : 0 < orthantHomogSobolevConst n 1 p := by
      refine orthantHomogSobolevConst_pos (by omega : 1 ≤ n) zero_le_one hp1 ?_
      linarith [hpD]
    exact Real.rpow_nonneg hS_pos.le p
  have hc_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos_of_two_lt hp
  have hcoeff_nn : 0 ≤ (1 / ((2 : ℝ) ^ (p - 1) - 1)) * orthantHomogSobolevConst n 1 p ^ p :=
    mul_nonneg (div_nonneg zero_le_one hc_pos.le) hS_nn
  let K : ℝ := (Real.sqrt n / R) ^ ((n : ℝ) * p / (D - p))
  have hK_nn : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hpt : ∀ x ∈ (orthantBall n R : Set E),
      K * |φ x| ^ pStar ≤ coordProd x ^ (-p / (D - p)) * |φ x| ^ pStar := by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant
      (orthantBall_le_firstOrthant n R hx)
    have hcp_le := coordProd_le_div_sqrt_pow_of_mem_orthantBall hn hR hx
    have hrad_pos : 0 < R / Real.sqrt n := div_pos hR (Real.sqrt_pos.mpr hn_pos)
    have hrpow : ((R / Real.sqrt n) ^ n) ^ (-p / (D - p)) ≤ coordProd x ^ (-p / (D - p)) :=
      Real.rpow_le_rpow_of_nonpos hcp hcp_le (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hDp_pos.le)
    have hK_eq : ((R / Real.sqrt n) ^ n) ^ (-p / (D - p)) = K := by
      rw [← Real.rpow_natCast (R / Real.sqrt n) n, ← Real.rpow_mul hrad_pos.le,
        show (n : ℝ) * (-p / (D - p)) = -((n : ℝ) * p / (D - p)) by ring,
        Real.rpow_neg hrad_pos.le, ← Real.inv_rpow hrad_pos.le, inv_div]
    rwa [hK_eq] at hrpow
  have hint_l : IntegrableOn (fun x : E ↦ K * |φ x| ^ pStar) (orthantBall n R) volume :=
    integrableOn_mul_abs_rpow_of_continuousOn continuousOn_const hpStar_pos φ
  have hint_r : IntegrableOn (fun x : E ↦ coordProd x ^ (-p / (D - p)) * |φ x| ^ pStar)
      (orthantBall n R) volume := by
    have hw : ContinuousOn (fun x : E ↦ coordProd x ^ (-p / (D - p))) (orthantBall n R) :=
      (contDiffOn_coordProd_rpow (-p / (D - p))).continuousOn.mono
        (orthantBall_le_firstOrthant n R)
    exact integrableOn_mul_abs_rpow_of_continuousOn hw hpStar_pos φ
  have hint_mono : ∫ x in (orthantBall n R : Set E), K * |φ x| ^ pStar ≤
      ∫ x in (orthantBall n R : Set E), coordProd x ^ (-p / (D - p)) * |φ x| ^ pStar :=
    setIntegral_mono_on hint_l hint_r (orthantBall n R).isOpen.measurableSet hpt
  rw [integral_const_mul] at hint_mono
  have hlhs_nn : 0 ≤ K * ∫ x in (orthantBall n R : Set E), |φ x| ^ pStar :=
    mul_nonneg hK_nn (setIntegral_nonneg (orthantBall n R).isOpen.measurableSet fun x _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)
  have hexp_nn : 0 ≤ (D - p) / D := div_nonneg hDp_pos.le hD_pos.le
  have hrpow_mono := Real.rpow_le_rpow hlhs_nn hint_mono hexp_nn
  rw [Real.mul_rpow hK_nn (setIntegral_nonneg (orthantBall n R).isOpen.measurableSet fun x _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)] at hrpow_mono
  have hK_pow : K ^ ((D - p) / D) = (Real.sqrt n / R) ^ (p / 2) := by
    dsimp only [K]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    calc ((n : ℝ) * p / (D - p)) * ((D - p) / D) = ((n : ℝ) * p) / D := by
          rw [mul_div_assoc', div_mul_cancel₀ _ hDp_pos.ne']
      _ = p / 2 := by
          dsimp only [D]
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hn_ne]
  rw [hK_pow] at hrpow_mono
  have hterm_le : C * (∫ x in (orthantBall n R : Set E), |φ x| ^ pStar) ^ ((D - p) / D) ≤
      (1 / ((2 : ℝ) ^ (p - 1) - 1)) * orthantHomogSobolevConst n 1 p ^ p *
        (∫ x in (orthantBall n R : Set E),
          coordProd x ^ (-p / (D - p)) * |φ x| ^ pStar) ^ ((D - p) / D) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow_mono hcoeff_nn
    have hC_eq : (1 / ((2 : ℝ) ^ (p - 1) - 1)) * orthantHomogSobolevConst n 1 p ^ p *
          (Real.sqrt n / R) ^ (p / 2) = C := by
      dsimp only [C]; ring
    rwa [← mul_assoc, hC_eq] at hmul
  dsimp only [pStar] at hterm_le
  linarith

/-! ### 2. Weighted orthant Poincaré inequality and Hardy-Poincaré ball remainder -/

private lemma trace_fderiv_coordProd_smul_id {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ coordProd y • y) x :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      2 * (n : ℝ) * coordProd x := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd_cp := hasFDerivAt_coordProd x
  have hd_id : HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have hfderiv : fderiv ℝ (fun y : E ↦ coordProd y • y) x =
      coordProd x • ContinuousLinearMap.id ℝ E +
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) •
          EuclideanSpace.proj (𝕜 := ℝ) i).smulRight x :=
    (hd_cp.smul hd_id).fderiv
  rw [hfderiv]
  change LinearMap.trace ℝ E
      ((coordProd x • ContinuousLinearMap.id ℝ E +
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) •
          EuclideanSpace.proj (𝕜 := ℝ) i).smulRight x : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
  rw [ContinuousLinearMap.toLinearMap_add, map_add]
  have htr1 : LinearMap.trace ℝ E
      ((coordProd x • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (n : ℝ) * coordProd x := by
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul]
    change coordProd x • LinearMap.trace ℝ E LinearMap.id = _
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, mul_comm]
  have htr2 : LinearMap.trace ℝ E
      (((∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) •
        EuclideanSpace.proj (𝕜 := ℝ) i).smulRight x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (n : ℝ) * coordProd x := by
    change LinearMap.trace ℝ E
      ((∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) •
        EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.smulRight x) = _
    rw [LinearMap.trace_smulRight]
    simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) * x i = _
    have hsum : ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) * x i =
        ∑ _i : Fin n, coordProd x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, coordProd_apply]
      exact Finset.mul_prod_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htr1, htr2]
  ring

private lemma weighted_poincare_coordProd_orthantBall_le {n : ℕ} (hn : 2 ≤ n) {p R : ℝ}
    (hp : 1 < p) (hR : 0 < R) (ψ : 𝓓(orthantBall n R, ℝ)) :
    (2 * (n : ℝ) / (p * R)) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), coordProd x * |ψ x| ^ p ≤
      ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x * ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ω := orthantBall n R
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let A : ℝ := 2 * (n : ℝ) / (p * R)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let absΨp : E → ℝ := fun x ↦ |ψ x| ^ p
  let F : E → E := fun y ↦ coordProd y • y
  have hψ_diff : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
  have hAbs_diff : ContDiff ℝ 1 absΨp := (contDiff_abs_rpow hp).comp hψ_diff
  have hAbs_supp : HasCompactSupport absΨp :=
    ψ.hasCompactSupport.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0
      apply hx
      simp [absΨp, h0, Real.zero_rpow hp0.ne']
  have hAbs_tsupp : tsupport absΨp ⊆ Ω := by
    have hs : Function.support absΨp ⊆ tsupport (ψ : E → ℝ) := fun x hx ↦ by
      by_contra hnot
      apply hx
      simp [absΨp, image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
    exact (closure_minimal hs (isClosed_tsupport _)).trans ψ.tsupport_subset
  have hF_diff : ContDiff ℝ 1 F := (contDiff_coordProd.of_le (by simp)).smul contDiff_id
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient (μ := volume)
    hAbs_diff.contDiffOn hAbs_supp hAbs_tsupp hF_diff.contDiffOn
  have htr_eq : ∫ x in (Ω : Set E), absΨp x * LinearMap.trace ℝ E
        (fderiv ℝ F x : E →ₗ[ℝ] E) =
      (2 * (n : ℝ)) * ∫ x in (Ω : Set E), coordProd x * |ψ x| ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [trace_fderiv_coordProd_smul_id x]
    dsimp only [absΨp]
    ring
  rw [htr_eq] at hibp
  let gIBP : E → ℝ := fun x ↦ -⟪∇ absΨp x, F x⟫_ℝ
  let gQuad : E → ℝ := fun x ↦ coordProd x * |ψ x| ^ p
  let gGrad : E → ℝ := fun x ↦ coordProd x * ‖∇ (ψ : E → ℝ) x‖ ^ p
  let gBound : E → ℝ := fun x ↦
    ((p - 1) / p * (2 * (n : ℝ))) * gQuad x + (R / A ^ (p - 1)) * gGrad x
  have hgIBP_int : IntegrableOn gIBP Ω volume := by
    have hcont : Continuous gIBP :=
      ((hAbs_diff.continuous_gradient one_ne_zero).inner hF_diff.continuous).neg
    have hsupp : HasCompactSupport gIBP :=
      hAbs_supp.gradient.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0
        apply hx
        change -⟪∇ absΨp x, F x⟫_ℝ = 0
        rw [h0, inner_zero_left, neg_zero]
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hgQuad_int : IntegrableOn gQuad Ω volume :=
    integrableOn_mul_abs_rpow_of_continuousOn contDiff_coordProd.continuous.continuousOn hp0 ψ
  have hgGrad_int : IntegrableOn gGrad Ω volume := by
    have hcont : Continuous gGrad :=
      contDiff_coordProd.continuous.mul
        ((hψ_diff.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
    have hsupp : HasCompactSupport gGrad :=
      ψ.hasCompactSupport.gradient.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0
        apply hx
        simp [gGrad, h0, Real.zero_rpow hp0.ne']
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hgBound_int : IntegrableOn gBound Ω volume :=
    (hgQuad_int.const_mul _).add (hgGrad_int.const_mul _)
  let q : ℝ := p / (p - 1)
  have hconj : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [q]
      rw [lt_div_iff₀ (sub_pos.mpr hp)]
      linarith
    · dsimp only [q]
      field_simp [hp0.ne', (sub_pos.mpr hp).ne']
      ring
  have hpt : ∀ x ∈ (Ω : Set E), gIBP x ≤ gBound x := fun x hx ↦ by
    have hx_ball := (mem_orthantBall_iff x).mp hx
    have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant
      (orthantBall_le_firstOrthant n R hx)
    have hψ_at : DifferentiableAt ℝ (ψ : E → ℝ) x := hψ_diff.differentiable one_ne_zero x
    have hgrad_abs : ∇ absΨp x = absRpowDeriv p (ψ x) • ∇ (ψ : E → ℝ) x :=
      gradient_abs_rpow hp hψ_at
    have hnorm_grad : ‖∇ absΨp x‖ = p * |ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖ := by
      rw [hgrad_abs, norm_smul, Real.norm_eq_abs, abs_absRpowDeriv hp, abs_of_pos hp0]
    have hnorm_F : ‖F x‖ ≤ coordProd x * R := by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg hcp.le]
      exact mul_le_mul_of_nonneg_left hx_ball.1.le hcp.le
    have hinner_le : gIBP x ≤ (p * R) * (coordProd x * |ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖) := by
      calc gIBP x ≤ ‖⟪∇ absΨp x, F x⟫_ℝ‖ := neg_le_abs _
        _ ≤ ‖∇ absΨp x‖ * ‖F x‖ := norm_inner_le_norm _ _
        _ ≤ (p * |ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖) * (coordProd x * R) :=
            mul_le_mul hnorm_grad.le hnorm_F (norm_nonneg _) (by positivity)
        _ = (p * R) * (coordProd x * |ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖) := by ring
    let X : ℝ := (A * |ψ x|) ^ (p - 1)
    let Y : ℝ := ‖∇ (ψ : E → ℝ) x‖
    have hyoung := Real.young_inequality X Y hconj
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (norm_nonneg _)] at hyoung
    have hX_pow : X ^ q / q = ((p - 1) / p) * (A ^ p * |ψ x| ^ p) := by
      dsimp only [X, q]
      rw [← Real.rpow_mul (by positivity),
        show (p - 1) * (p / (p - 1)) = p by field_simp [(sub_pos.mpr hp).ne'],
        Real.mul_rpow hA_pos.le (abs_nonneg _), div_div_eq_mul_div, mul_comm]
      ring
    have hY_pow : Y ^ p / p = (1 / p) * ‖∇ (ψ : E → ℝ) x‖ ^ p := by
      dsimp only [Y]; ring
    have hXY : X * Y = A ^ (p - 1) * (|ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖) := by
      dsimp only [X, Y]
      rw [Real.mul_rpow hA_pos.le (abs_nonneg _)]
      ring
    have hscale := mul_le_mul_of_nonneg_left hyoung
      (show 0 ≤ p * R * coordProd x / A ^ (p - 1) by positivity)
    rw [hXY, hX_pow, hY_pow] at hscale
    have hlhs_s : (p * R * coordProd x / A ^ (p - 1)) *
          (A ^ (p - 1) * (|ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖)) =
        (p * R) * (coordProd x * |ψ x| ^ (p - 1) * ‖∇ (ψ : E → ℝ) x‖) := by
      have hAp : A ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
      field_simp
    have hrhs_s : (p * R * coordProd x / A ^ (p - 1)) *
          (((p - 1) / p) * (A ^ p * |ψ x| ^ p) + (1 / p) * ‖∇ (ψ : E → ℝ) x‖ ^ p) =
        gBound x := by
      have hAp : A ^ p = A * A ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hA_pos, Real.rpow_one]
      have hAp_ne : A ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
      have hRA : R * A = 2 * (n : ℝ) / p := by
        dsimp only [A]
        field_simp [hp0.ne', hR.ne']
      dsimp only [gBound, gQuad, gGrad]
      rw [hAp]
      calc (p * R * coordProd x / A ^ (p - 1)) *
            (((p - 1) / p) * (A * A ^ (p - 1) * |ψ x| ^ p) + (1 / p) * ‖∇ (ψ : E → ℝ) x‖ ^ p)
          = (p - 1) * (R * A) * (coordProd x * |ψ x| ^ p) +
              (R / A ^ (p - 1)) * (coordProd x * ‖∇ (ψ : E → ℝ) x‖ ^ p) := by
            field_simp [hp0.ne', hAp_ne]
        _ = ((p - 1) / p * (2 * (n : ℝ))) * (coordProd x * |ψ x| ^ p) +
              (R / A ^ (p - 1)) * (coordProd x * ‖∇ (ψ : E → ℝ) x‖ ^ p) := by
            rw [hRA]; ring
    rw [hlhs_s, hrhs_s] at hscale
    exact hinner_le.trans hscale
  have hint_mono := setIntegral_mono_on hgIBP_int hgBound_int Ω.isOpen.measurableSet hpt
  have hIBP_eq : -∫ x in (Ω : Set E), ⟪∇ absΨp x, F x⟫_ℝ = ∫ x in (Ω : Set E), gIBP x :=
    (integral_neg (fun x ↦ ⟪∇ absΨp x, F x⟫_ℝ)).symm
  have hBound_eq : (∫ x in (Ω : Set E), gBound x) =
      ((p - 1) / p * (2 * (n : ℝ))) * (∫ x in (Ω : Set E), gQuad x) +
        (R / A ^ (p - 1)) * (∫ x in (Ω : Set E), gGrad x) := by
    dsimp only [gBound]
    rw [integral_add (hgQuad_int.const_mul _) (hgGrad_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [← hIBP_eq, ← hibp, hBound_eq] at hint_mono
  change (2 * (n : ℝ)) * ∫ x in (Ω : Set E), gQuad x ≤ _ at hint_mono
  have hsub : (2 * (n : ℝ) / p) * ∫ x in (Ω : Set E), gQuad x ≤
      (R / A ^ (p - 1)) * ∫ x in (Ω : Set E), gGrad x := by
    have hcoeff : 2 * (n : ℝ) - (p - 1) / p * (2 * (n : ℝ)) = 2 * (n : ℝ) / p := by
      field_simp [hp0.ne']; ring
    calc (2 * (n : ℝ) / p) * ∫ x in (Ω : Set E), gQuad x
        = (2 * (n : ℝ) - (p - 1) / p * (2 * (n : ℝ))) * ∫ x in (Ω : Set E), gQuad x := by
            rw [hcoeff]
      _ = (2 * (n : ℝ)) * (∫ x in (Ω : Set E), gQuad x) -
            ((p - 1) / p * (2 * (n : ℝ))) * (∫ x in (Ω : Set E), gQuad x) := by ring
      _ ≤ (R / A ^ (p - 1)) * ∫ x in (Ω : Set E), gGrad x := by linarith
  have hmul_fin := mul_le_mul_of_nonneg_left hsub (show 0 ≤ A ^ (p - 1) / R by positivity)
  have hlhs_fin : (A ^ (p - 1) / R) * ((2 * (n : ℝ) / p) * ∫ x in (Ω : Set E), gQuad x) =
      A ^ p * ∫ x in (Ω : Set E), gQuad x := by
    have hAp : A ^ p = A * A ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hA_pos, Real.rpow_one]
    rw [hAp]
    dsimp only [A]
    field_simp [hp0.ne', hR.ne']
  have hrhs_fin : (A ^ (p - 1) / R) * ((R / A ^ (p - 1)) * ∫ x in (Ω : Set E), gGrad x) =
      ∫ x in (Ω : Set E), gGrad x := by
    have hAp_ne : A ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
    field_simp [hR.ne', hAp_ne]
  rwa [hlhs_fin, hrhs_fin] at hmul_fin

/-- Explicit superquadratic orthant Hardy-Poincaré remainder inequality on `orthantBall n R`
for `2 ≤ n`, `2 < p`, and `0 < R`. -/
theorem orthant_hardy_poincare_remainder_ball_le {n : ℕ} (hn : 2 ≤ n) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) (φ : 𝓓(orthantBall n R, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * (2 * (n : ℝ) / (p * R)) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p) ≤
      ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let hΩ := orthantBall_le_firstOrthant n R
  let ψ : 𝓓(orthantBall n R, ℝ) := orthantTestMul hΩ p φ
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hhardy := orthant_hardy_gradient_remainder_le hn hp.le hΩ φ
  have hpoinc := weighted_poincare_coordProd_orthantBall_le hn hp1 hR ψ
  have heq : ∫ x in (orthantBall n R : Set E), coordProd x * |ψ x| ^ p =
      ∫ x in (orthantBall n R : Set E), |φ x| ^ p := by
    refine setIntegral_congr_fun (orthantBall n R).isOpen.measurableSet fun x hx ↦ ?_
    have hxf : x ∈ firstOrthant n := hΩ hx
    have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hxf
    dsimp only [ψ]
    rw [orthantTestMul_apply hΩ p φ hxf, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hcp.le _),
      Real.mul_rpow (Real.rpow_nonneg hcp.le _) (abs_nonneg _), ← Real.rpow_mul hcp.le,
      show (-1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
    calc coordProd x * ((coordProd x)⁻¹ * |φ x| ^ p)
        = (coordProd x * (coordProd x)⁻¹) * |φ x| ^ p := by ring
      _ = |φ x| ^ p := by rw [mul_inv_cancel₀ hcp.ne', one_mul]
  rw [heq] at hpoinc
  have hc_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := two_rpow_sub_one_pos_of_two_lt hp
  have hmul := mul_le_mul_of_nonneg_left hpoinc (div_nonneg zero_le_one hc_pos.le)
  rw [← mul_assoc] at hmul
  dsimp only [ψ] at hmul
  linarith

/-! ### 3. Nonnegative, nonzero test-function witnesses on `orthantBall` and `halfSpaceBall` -/

private lemma exists_nonneg_bump_testFunction_of_closedBall_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ φ : 𝓓(Ω, ℝ),
      (∀ x, 0 ≤ φ x) ∧ φ ≠ 0 ∧
        ∀ {p : ℝ}, 0 < p →
          0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hts : tsupport (b : E → ℝ) ⊆ (Ω : Set E) := by
    rw [b.tsupport_eq]
    exact hsub
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff (n := (⊤ : ℕ∞)), b.hasCompactSupport, hts⟩
  have hφ_c : φ c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
  refine ⟨φ, b.nonneg', ?_, fun {p} hp ↦ ?_⟩
  · intro hzero
    have h0 : φ c = 0 := by rw [hzero]; rfl
    linarith
  · let g : E → ℝ := fun x ↦ |φ x| ^ p
    have hg_cont : Continuous g :=
      ((b.contDiff (n := (⊤ : ℕ∞))).continuous.abs).rpow_const fun _ ↦ Or.inr hp.le
    have hg_supp : HasCompactSupport g :=
      b.hasCompactSupport.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0
        apply hx
        simp [g, φ, h0, Real.zero_rpow hp.ne']
    have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
    have hg_nn : 0 ≤ g := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hg_c : g c ≠ 0 := by
      dsimp only [g]
      rw [hφ_c]
      norm_num
    have hint_pos : 0 < ∫ x : E, g x :=
      integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nn hg_c
    have hset_eq : ∫ x in (Ω : Set E), g x = ∫ x : E, g x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : E → ℝ) := fun hmem ↦ hx (φ.tsupport_subset hmem)
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        dsimp only [g]
        rw [h0, abs_zero, Real.zero_rpow hp.ne']
    rwa [hset_eq]

/-- Existence of a nonnegative, nonzero smooth compactly supported test function inside
`orthantBall n R` with strictly positive `L^p` integral for all `p > 0` (`2 ≤ n`, `0 < R`). -/
theorem exists_nonneg_nonzero_testFunction_orthantBall {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ φ : 𝓓(orthantBall n R, ℝ),
      (∀ x, 0 ≤ φ x) ∧ φ ≠ 0 ∧
        ∀ {p : ℝ}, 0 < p →
          0 < ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : E := WithLp.toLp 2 (fun _ : Fin n ↦ R / (2 * (n : ℝ)))
  let r : ℝ := R / (4 * (n : ℝ))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hnorm_c : ‖c‖ ≤ R / 2 := by
    have hsq : ‖c‖ ^ 2 ≤ (R / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∑ i : Fin n, ‖c i‖ ^ 2 = R ^ 2 / (4 * (n : ℝ)) := by
        have hterm : ∀ i : Fin n, ‖c i‖ ^ 2 = (R / (2 * (n : ℝ))) ^ 2 := fun i ↦ by
          change ‖R / (2 * (n : ℝ))‖ ^ 2 = _
          rw [Real.norm_of_nonneg (by positivity)]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
        ring
      rw [hcoord]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hden : (4 : ℝ) ≤ 4 * (n : ℝ) := by linarith
      have hr2 : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
      rw [hr2]
      exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hden
    exact (sq_le_sq₀ (norm_nonneg c) (by positivity)).mp hsq
  have hc_coord (i : Fin n) : c i = R / (2 * (n : ℝ)) := rfl
  have hsub : Metric.closedBall c r ⊆ (orthantBall n R : Set E) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [coe_orthantBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, coe_firstOrthant,
      Set.mem_ofPred_eq]
    constructor
    · have hr_le : r ≤ R / 4 := by
        dsimp only [r]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
      calc ‖y‖ = ‖(y - c) + c‖ := by abel_nf
        _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r + R / 2 := add_le_add hy hnorm_c
        _ < R := by linarith
    · intro i
      have hdiff : |y i - c i| ≤ r := (PiLp.norm_apply_le (y - c) i).trans hy
      rw [hc_coord i] at hdiff
      have hlow := (abs_le.mp hdiff).1
      dsimp only [r] at hlow
      have hhalf : R / (2 * (n : ℝ)) = 2 * (R / (4 * (n : ℝ))) := by ring
      have hr_pos : 0 < R / (4 * (n : ℝ)) := by positivity
      linarith
  exact exists_nonneg_bump_testFunction_of_closedBall_subset hr hsub

/-- Existence of a nonnegative, nonzero smooth compactly supported test function inside
`halfSpaceBall n R` with strictly positive `L^p` integral for all `p > 0` (`2 ≤ n`, `0 < R`). -/
theorem exists_nonneg_nonzero_testFunction_halfSpaceBall {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {R : ℝ} (hR : 0 < R) :
    ∃ φ : 𝓓(halfSpaceBall n R, ℝ),
      (∀ x, 0 ≤ φ x) ∧ φ ≠ 0 ∧
        ∀ {p : ℝ}, 0 < p →
          0 < ∫ x in (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let c : E := (R / 2) • EuclideanSpace.single iLast (1 : ℝ)
  let r : ℝ := R / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hnorm_c : ‖c‖ = R / 2 := by
    dsimp only [c]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  have hc_last : c iLast = R / 2 := by simp [c]
  have hsub : Metric.closedBall c r ⊆ (halfSpaceBall n R : Set E) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [coe_halfSpaceBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, coe_upperHalfSpace,
      Set.mem_ofPred_eq]
    constructor
    · calc ‖y‖ = ‖(y - c) + c‖ := by abel_nf
        _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r + R / 2 := by linarith
        _ < R := by dsimp only [r]; linarith
    · have hdiff : |y iLast - c iLast| ≤ r := (PiLp.norm_apply_le (y - c) iLast).trans hy
      rw [hc_last] at hdiff
      have hlow := (abs_le.mp hdiff).1
      dsimp only [r] at hlow
      change 0 < y iLast
      linarith
  exact exists_nonneg_bump_testFunction_of_closedBall_subset hr hsub

/-- Joint intended-domain non-vacuity witness at `n = 3`, `p = 5 / 2`, and `R = 1`, exhibiting a
nonnegative nonzero test function `φ ∈ 𝓓(orthantBall 3 1, ℝ)` with strictly positive critical
`L^{p*}` and `L^p` integrals satisfying both the Hardy-Sobolev-Maz'ya ball inequality and the
Hardy-Poincaré remainder ball inequality. -/
theorem orthant_remainders_nonvacuity_witness :
    let n : ℕ := 3
    let p : ℝ := 5 / 2
    let R : ℝ := 1
    let D : ℝ := 2 * (n : ℝ)
    let C : ℝ := (orthantHomogSobolevConst n 1 p ^ p / ((2 : ℝ) ^ (p - 1) - 1)) *
      (Real.sqrt n / R) ^ (p / 2)
    ∃ φ : 𝓓(orthantBall n R, ℝ),
      0 < ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p ∧
      0 < ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ (D * p / (D - p)) ∧
      ((1 / p ^ p) *
          ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
        (C * (∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          |φ x| ^ (D * p / (D - p))) ^ ((D - p) / D)) ≤
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p ∧
      ((1 / p ^ p) *
          ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
        ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * (2 * (n : ℝ) / (p * R)) ^ p *
          ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p) ≤
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  intro n p R D C
  have hn : 2 ≤ n := by omega
  have hp : 2 < p := by dsimp only [p]; norm_num
  have hpD : p < 2 * (n : ℝ) := by dsimp only [p, n]; norm_num
  have hR : 0 < R := by dsimp only [R]; norm_num
  have hp_pos : 0 < p := by linarith
  have hpStar_pos : 0 < D * p / (D - p) := by
    dsimp only [D, p, n]; norm_num
  obtain ⟨φ, _, _, hpos⟩ := exists_nonneg_nonzero_testFunction_orthantBall hn hR
  exact ⟨φ, hpos hp_pos, hpos hpStar_pos,
    orthant_hardy_sobolev_mazya_ball_le hn hp hpD hR φ,
    orthant_hardy_poincare_remainder_ball_le hn hp hR φ⟩

/-- Unconditional joint intended-domain non-vacuity witness at `n = 3`, `p = 3` for the
distributional-divergence remainder theorems (`orthant_hardy_remainder_of_nonneg_neg_div` and
`mazya_remainder_of_nonneg_neg_div`), using `δ(x) = 2 - x₁` on `orthantBall 3 1` and
`halfSpaceBall 3 1` with nonzero test functions `φ₁, φ₂` and strictly positive remainder
integrals. -/
theorem differential_remainders_nonvacuity_witness :
    let p : ℝ := 3
    let δ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 - x ⟨0, by omega⟩
    ContDiffOn ℝ 2 δ (orthantBall 3 1) ∧
    (∀ x ∈ orthantBall 3 1, 0 < δ x) ∧
    HasNonnegNegDistributionalDiv (orthantBall 3 1)
      (fun x ↦ (coordProd x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x) ∧
    ContDiffOn ℝ 2 δ (halfSpaceBall 3 1) ∧
    (∀ x ∈ halfSpaceBall 3 1, 0 < δ x) ∧
    HasNonnegNegDistributionalDiv (halfSpaceBall 3 1)
      (fun x ↦ (x ⟨2, by omega⟩ ^ (p - 1) *
        lastTwoSqSum (by omega : 2 ≤ 3) x ^ (-1 / 2 : ℝ) *
        (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x) ∧
    (∃ φ₁ : 𝓓(orthantBall 3 1, ℝ),
      0 < (∫ x in (orthantBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
        (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₁ x| ^ p) ∧
      ((1 / p ^ p) * ∫ x in (orthantBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
          invPowSum p x * |φ₁ x| ^ p) +
        ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
          ∫ x in (orthantBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
            (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₁ x| ^ p) ≤
        ∫ x in (orthantBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
          ‖∇ (φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ p) ∧
    (∃ φ₂ : 𝓓(halfSpaceBall 3 1, ℝ),
      0 < (∫ x in (halfSpaceBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
        x ⟨2, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p) ∧
      ((1 / p ^ p) * ∫ x in (halfSpaceBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
          x ⟨2, by omega⟩ ^ (p - 1) /
            lastTwoSqSum (by omega : 2 ≤ 3) x ^ (p / 2) * |φ₂ x| ^ p) +
        ((1 / ((2 : ℝ) ^ (p - 1) - 1)) * (1 / p ^ p) *
          ∫ x in (halfSpaceBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
            x ⟨2, by omega⟩ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p) ≤
        ∫ x in (halfSpaceBall 3 1 : Set (EuclideanSpace ℝ (Fin 3))),
          x ⟨2, by omega⟩ ^ (p - 1) *
            ‖∇ (φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ p) := by
  intro p δ
  classical
  let E3 := EuclideanSpace ℝ (Fin 3)
  let i₀ : Fin 3 := ⟨0, by omega⟩
  let i₂ : Fin 3 := ⟨2, by omega⟩
  let e₀ : E3 := EuclideanSpace.single i₀ (1 : ℝ)
  have hn3 : 2 ≤ 3 := by omega
  have hp : 2 < p := by dsimp [p]; norm_num
  have hp0 : 0 < p := by linarith
  have hδ_cd : ContDiff ℝ 2 δ :=
    contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff
  have hδ_pos_ball : ∀ x ∈ Metric.ball (0 : E3) 1, 0 < δ x := fun x hx ↦ by
    have hx0 : |x ⟨0, by omega⟩| < 1 :=
      (PiLp.norm_apply_le x ⟨0, by omega⟩).trans_lt
        (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hle : x ⟨0, by omega⟩ < 1 := (abs_lt.mp hx0).2
    change 0 < 2 - x ⟨0, by omega⟩
    linarith
  have hδ_lt3_ball : ∀ x ∈ Metric.ball (0 : E3) 1, δ x < 3 := fun x hx ↦ by
    have hx0 : |x ⟨0, by omega⟩| < 1 :=
      (PiLp.norm_apply_le x ⟨0, by omega⟩).trans_lt
        (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hgt : -1 < x ⟨0, by omega⟩ := (abs_lt.mp hx0).1
    change 2 - x ⟨0, by omega⟩ < 3
    linarith
  have hδ_pos₁ : ∀ x ∈ orthantBall 3 1, 0 < δ x := fun x hx ↦ hδ_pos_ball x hx.1
  have hδ_pos₂ : ∀ x ∈ halfSpaceBall 3 1, 0 < δ x := fun x hx ↦ hδ_pos_ball x hx.1
  have hδ_fderiv : ∀ x : E3, HasFDerivAt δ (-EuclideanSpace.proj (𝕜 := ℝ) i₀) x := fun x ↦ by
    have hfd : HasFDerivAt (fun y : E3 ↦ (2 : ℝ) - y i₀)
        (0 - EuclideanSpace.proj (𝕜 := ℝ) i₀) x :=
      (hasFDerivAt_const (2 : ℝ) x).fun_sub (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
    exact hfd.congr_fderiv (by simp)
  have hδ_grad : ∀ x : E3, ∇ δ x = -e₀ := fun x ↦ by
    have h1 : HasGradientAt δ (-e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hδ_fderiv x).congr_fderiv ?_
      ext v
      simp [e₀, EuclideanSpace.inner_single_left]
    exact h1.gradient
  have hδ_norm : ∀ x : E3, ‖∇ δ x‖ = 1 := fun x ↦ by
    rw [hδ_grad x, norm_neg]
    simp [e₀]
  have hratio_eq : ∀ {x : E3}, 0 < δ x →
      ‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2) = (δ x)⁻¹ := fun {x} _ ↦ by
    rw [hδ_norm x, Real.one_rpow]
    have hp2 : p - 2 = 1 := by dsimp [p]; norm_num
    rw [hp2, Real.rpow_one, one_div]
  have hratio_p_ge : ∀ x ∈ Metric.ball (0 : E3) 1,
      (1 / 27 : ℝ) ≤ ‖∇ δ x‖ ^ p / δ x ^ p := fun x hx ↦ by
    have hpos : 0 < δ x := hδ_pos_ball x hx
    have hlt : δ x < 3 := hδ_lt3_ball x hx
    rw [hδ_norm x, Real.one_rpow]
    have hp3 : p = ((3 : ℕ) : ℝ) := by dsimp [p]
    rw [hp3, Real.rpow_natCast]
    have hpow : δ x ^ 3 ≤ 27 := by nlinarith [sq_nonneg (δ x)]
    exact one_div_le_one_div_of_le (by positivity) hpow
  -- Distributional divergence witness on `orthantBall 3 1`
  let V₁' : E3 → E3 := fun x ↦ (-(coordProd x * (δ x)⁻¹)) • e₀
  have hV₁_eq : ∀ x ∈ orthantBall 3 1,
      (coordProd x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x = V₁' x := fun x hx ↦ by
    rw [hratio_eq (hδ_pos₁ x hx), hδ_grad x, smul_neg, ← neg_smul]
  have hδ_inv_cd₁ : ContDiffOn ℝ 1 (fun x : E3 ↦ (δ x)⁻¹) (orthantBall 3 1) :=
    (hδ_cd.contDiffOn.of_le (by simp)).inv fun x hx ↦ (hδ_pos₁ x hx).ne'
  have hV₁'_cd : ContDiffOn ℝ 1 V₁' (orthantBall 3 1) :=
    (((contDiff_coordProd.contDiffOn.of_le (by simp)).mul hδ_inv_cd₁).neg).smul_const e₀
  have hV₁'_tr : ∀ x ∈ orthantBall 3 1,
      LinearMap.trace ℝ E3 (fderiv ℝ V₁' x : E3 →ₗ[ℝ] E3) ≤ 0 := fun x hx ↦ by
    have hpos : 0 < δ x := hδ_pos₁ x hx
    have hxf : x ∈ firstOrthant 3 := orthantBall_le_firstOrthant 3 1 hx
    have hd_cp := hasFDerivAt_coordProd x
    have hd_inv : HasFDerivAt (fun y : E3 ↦ (δ y)⁻¹)
        (((δ x) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i₀) x := by
      refine ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hδ_fderiv x)).congr_fderiv ?_
      ext v
      simp
    let D₁ : StrongDual ℝ E3 :=
      -(coordProd x • (((δ x) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i₀) +
        (δ x)⁻¹ • ∑ j : Fin 3, (∏ k ∈ Finset.univ.erase j, x k) •
          EuclideanSpace.proj (𝕜 := ℝ) j)
    have hd_prod : HasFDerivAt (fun y : E3 ↦ -(coordProd y * (δ y)⁻¹)) D₁ x :=
      (hd_cp.fun_mul hd_inv).fun_neg
    have hV₁'_fd : fderiv ℝ V₁' x = D₁.smulRight e₀ :=
      (hd_prod.smul_const e₀).fderiv
    rw [hV₁'_fd]
    change LinearMap.trace ℝ E3 (D₁.toLinearMap.smulRight e₀) ≤ 0
    rw [LinearMap.trace_smulRight]
    change D₁ e₀ ≤ 0
    have hproj : ∀ j : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) j e₀ = if j = i₀ then 1 else 0 :=
      fun j ↦ PiLp.single_apply 2 ℝ i₀ 1 j
    dsimp only [D₁]
    simp only [neg_apply, add_apply, smul_apply, sum_apply, smul_eq_mul, hproj, ite_true, mul_one]
    have hsum_nonneg : 0 ≤ ∑ j : Fin 3,
        (∏ k ∈ Finset.univ.erase j, x k) * (if j = i₀ then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (Finset.prod_nonneg fun k _ ↦ (hxf k).le) (by split_ifs <;> norm_num)
    have hcp_nonneg : 0 ≤ coordProd x := (coordProd_pos_of_mem_firstOrthant hxf).le
    have h1 : 0 ≤ coordProd x * ((δ x) ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ (δ x)⁻¹ * ∑ j : Fin 3,
        (∏ k ∈ Finset.univ.erase j, x k) * (if j = i₀ then (1 : ℝ) else 0) :=
      mul_nonneg (inv_nonneg.mpr hpos.le) hsum_nonneg
    linarith
  have hdiv₁ : HasNonnegNegDistributionalDiv (orthantBall 3 1)
      (fun x ↦ (coordProd x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x) := by
    have hbase := hasNonnegNegDistributionalDiv_of_trace_fderiv_nonpos hV₁'_cd hV₁'_tr
    intro η hη
    have hcongr : ∫ x in (orthantBall 3 1 : Set E3),
          ⟪(coordProd x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x,
            ∇ (η : E3 → ℝ) x⟫_ℝ =
        ∫ x in (orthantBall 3 1 : Set E3), ⟪V₁' x, ∇ (η : E3 → ℝ) x⟫_ℝ :=
      setIntegral_congr_fun (orthantBall 3 1).isOpen.measurableSet fun x hx ↦ by
        rw [hV₁_eq x hx]
    rw [hcongr]
    exact hbase η hη
  -- Distributional divergence witness on `halfSpaceBall 3 1`
  let W₂ : E3 → ℝ := fun x ↦ x i₂ ^ (2 : ℝ) * lastTwoSqSum hn3 x ^ (-1 / 2 : ℝ)
  let V₂' : E3 → E3 := fun x ↦ (-(W₂ x * (δ x)⁻¹)) • e₀
  have hV₂_eq : ∀ x ∈ halfSpaceBall 3 1,
      (x i₂ ^ (p - 1) * lastTwoSqSum hn3 x ^ (-1 / 2 : ℝ) *
        (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x = V₂' x := fun x hx ↦ by
    have hp2 : p - 1 = (2 : ℝ) := by dsimp [p]; norm_num
    rw [hratio_eq (hδ_pos₂ x hx), hδ_grad x, hp2, smul_neg, ← neg_smul]
  have hW₂_cd : ContDiffOn ℝ 1 W₂ (halfSpaceBall 3 1) := by
    intro x hx
    have hx_uhs : x ∈ upperHalfSpace 3 := halfSpaceBall_le_upperHalfSpace 3 1 hx
    have hz : x i₂ ≠ 0 := ((mem_upperHalfSpace_iff x).mp hx_uhs).ne'
    have hρ : lastTwoSqSum hn3 x ≠ 0 := (lastTwoSqSum_pos_of_mem_upperHalfSpace hn3 hx_uhs).ne'
    have h1 : ContDiffAt ℝ 1 (fun y : E3 ↦ y i₂ ^ (2 : ℝ)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i₂).contDiff.contDiffAt
        (n := (⊤ : ℕ∞))).of_le (by simp) |>.rpow_const_of_ne hz
    have h2 : ContDiffAt ℝ 1 (fun y : E3 ↦ lastTwoSqSum hn3 y ^ (-1 / 2 : ℝ)) x :=
      ((contDiff_lastTwoSqSum hn3).contDiffAt
        (n := (⊤ : ℕ∞))).of_le (by simp) |>.rpow_const_of_ne hρ
    exact (h1.mul h2).contDiffWithinAt
  have hδ_inv_cd₂ : ContDiffOn ℝ 1 (fun x : E3 ↦ (δ x)⁻¹) (halfSpaceBall 3 1) :=
    (hδ_cd.contDiffOn.of_le (by simp)).inv fun x hx ↦ (hδ_pos₂ x hx).ne'
  have hV₂'_cd : ContDiffOn ℝ 1 V₂' (halfSpaceBall 3 1) :=
    ((hW₂_cd.mul hδ_inv_cd₂).neg).smul_const e₀
  have hV₂'_tr : ∀ x ∈ halfSpaceBall 3 1,
      LinearMap.trace ℝ E3 (fderiv ℝ V₂' x : E3 →ₗ[ℝ] E3) ≤ 0 := fun x hx ↦ by
    have hpos : 0 < δ x := hδ_pos₂ x hx
    have hx_uhs : x ∈ upperHalfSpace 3 := halfSpaceBall_le_upperHalfSpace 3 1 hx
    have hd_W₂ : DifferentiableAt ℝ W₂ x :=
      (hW₂_cd.contDiffAt ((halfSpaceBall 3 1).isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hd_inv : HasFDerivAt (fun y : E3 ↦ (δ y)⁻¹)
        (((δ x) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i₀) x := by
      refine ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hδ_fderiv x)).congr_fderiv ?_
      ext v
      simp
    let D₂ : StrongDual ℝ E3 :=
      -(W₂ x • (((δ x) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i₀) +
        (δ x)⁻¹ • fderiv ℝ W₂ x)
    have hd_prod : HasFDerivAt (fun y : E3 ↦ -(W₂ y * (δ y)⁻¹)) D₂ x :=
      (hd_W₂.hasFDerivAt.fun_mul hd_inv).fun_neg
    have hW₂_e₀ : (fderiv ℝ W₂ x) e₀ = 0 := by
      have hline_const : (fun t : ℝ ↦ W₂ (x + t • e₀)) = fun _ ↦ W₂ x := by
        ext t
        have hcoord : ∀ j : Fin 3, j ≠ i₀ → (x + t • e₀) j = x j := fun j hj ↦ by
          change (x + t • PiLp.single 2 i₀ (1 : ℝ)).ofLp j = x.ofLp j
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦
            (hj h).elim]
          simp
        have h1 := hcoord ⟨3 - 2, by omega⟩ (by decide)
        have h2 := hcoord ⟨3 - 1, by omega⟩ (by decide)
        dsimp only [W₂, i₂]
        rw [lastTwoSqSum_apply, lastTwoSqSum_apply, h1, h2]
      have hd_line : HasDerivAt (fun t : ℝ ↦ W₂ (x + t • e₀)) ((fderiv ℝ W₂ x) e₀) 0 := by
        have h0 : x + (0 : ℝ) • e₀ = x := by simp
        have hd_arg : HasDerivAt (fun t : ℝ ↦ x + t • e₀) e₀ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x
        have hd_W0 : HasFDerivAt W₂ (fderiv ℝ W₂ x) (x + (0 : ℝ) • e₀) := by
          rw [h0]
          exact hd_W₂.hasFDerivAt
        exact hd_W0.comp_hasDerivAt 0 hd_arg
      rw [hline_const] at hd_line
      exact hd_line.unique (hasDerivAt_const (0 : ℝ) (W₂ x))
    have hV₂'_fd : fderiv ℝ V₂' x = D₂.smulRight e₀ :=
      (hd_prod.smul_const e₀).fderiv
    rw [hV₂'_fd]
    change LinearMap.trace ℝ E3 (D₂.toLinearMap.smulRight e₀) ≤ 0
    rw [LinearMap.trace_smulRight]
    change D₂ e₀ ≤ 0
    have hproj0 : EuclideanSpace.proj (𝕜 := ℝ) i₀ e₀ = 1 := by
      change (e₀ : E3).ofLp i₀ = 1
      dsimp only [e₀, EuclideanSpace.single]
      rw [PiLp.single_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    dsimp only [D₂]
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, hproj0, mul_one, hW₂_e₀, mul_zero,
      add_zero]
    have hW₂_nn : 0 ≤ W₂ x := by
      have hz_nn : 0 ≤ x i₂ := ((mem_upperHalfSpace_iff x).mp hx_uhs).le
      have hρ_nn : 0 ≤ lastTwoSqSum hn3 x := lastTwoSqSum_nonneg hn3 x
      dsimp only [W₂]
      positivity
    have hnonneg : 0 ≤ W₂ x * ((δ x) ^ 2)⁻¹ := mul_nonneg hW₂_nn (by positivity)
    linarith
  have hdiv₂ : HasNonnegNegDistributionalDiv (halfSpaceBall 3 1)
      (fun x ↦ (x i₂ ^ (p - 1) * lastTwoSqSum hn3 x ^ (-1 / 2 : ℝ) *
        (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x) := by
    have hbase := hasNonnegNegDistributionalDiv_of_trace_fderiv_nonpos hV₂'_cd hV₂'_tr
    intro η hη
    have hcongr : ∫ x in (halfSpaceBall 3 1 : Set E3),
          ⟪(x i₂ ^ (p - 1) * lastTwoSqSum hn3 x ^ (-1 / 2 : ℝ) *
            (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x,
            ∇ (η : E3 → ℝ) x⟫_ℝ =
        ∫ x in (halfSpaceBall 3 1 : Set E3), ⟪V₂' x, ∇ (η : E3 → ℝ) x⟫_ℝ :=
      setIntegral_congr_fun (halfSpaceBall 3 1).isOpen.measurableSet fun x hx ↦ by
        rw [hV₂_eq x hx]
    rw [hcongr]
    exact hbase η hη
  -- Nonzero test-function witnesses on `orthantBall 3 1` and `halfSpaceBall 3 1`
  obtain ⟨φ₁, _, _, hφ₁_pos⟩ := exists_nonneg_nonzero_testFunction_orthantBall hn3 zero_lt_one
  have hint_φ₁ : IntegrableOn (fun x : E3 ↦ |φ₁ x| ^ p) (orthantBall 3 1) volume :=
    (integrableOn_mul_abs_rpow_of_continuousOn
      (continuousOn_const (c := (1 : ℝ))) hp0 φ₁).congr_fun
      (fun x _ ↦ one_mul _) (orthantBall 3 1).isOpen.measurableSet
  have hint_rem₁ : IntegrableOn (fun x : E3 ↦ (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₁ x| ^ p)
      (orthantBall 3 1) volume := by
    have hw : ContinuousOn (fun x : E3 ↦ ‖∇ δ x‖ ^ p / δ x ^ p) (orthantBall 3 1) := by
      refine ContinuousOn.div ?_ (hδ_cd.continuous.continuousOn.rpow_const fun x hx ↦
        Or.inl (hδ_pos₁ x hx).ne') fun x hx ↦ (Real.rpow_pos_of_pos (hδ_pos₁ x hx) p).ne'
      exact ((hδ_cd.continuous_gradient (by norm_num)).norm.rpow_const
        fun _ ↦ Or.inr hp0.le).continuousOn
    exact integrableOn_mul_abs_rpow_of_continuousOn hw hp0 φ₁
  have hrem₁_pos : 0 < ∫ x in (orthantBall 3 1 : Set E3),
      (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₁ x| ^ p := by
    have hmono := setIntegral_mono_on (hint_φ₁.const_mul (1 / 27 : ℝ)) hint_rem₁
      (orthantBall 3 1).isOpen.measurableSet fun x hx ↦
        mul_le_mul_of_nonneg_right (hratio_p_ge x hx.1) (Real.rpow_nonneg (abs_nonneg _) p)
    rw [integral_const_mul] at hmono
    exact lt_of_lt_of_le (mul_pos (by norm_num) (hφ₁_pos hp0)) hmono
  have hineq₁ := orthant_hardy_remainder_of_nonneg_neg_div hn3 hp
    (orthantBall_le_firstOrthant 3 1) (hδ_cd.contDiffOn.mono (Set.subset_univ _))
    (fun x hx ↦ (hδ_pos₁ x hx).le) hdiv₁ φ₁ hint_rem₁
  -- Half-space bump centered at `(1 / 2) • e₂` with radius `1 / 4`
  let c₂ : E3 := (1 / 2 : ℝ) • EuclideanSpace.single i₂ (1 : ℝ)
  have hc₂_sub : Metric.closedBall c₂ (1 / 4 : ℝ) ⊆ (halfSpaceBall 3 1 : Set E3) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [coe_halfSpaceBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, coe_upperHalfSpace,
      Set.mem_ofPred_eq]
    have hc₂_norm : ‖c₂‖ = 1 / 2 := by
      dsimp only [c₂]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single, norm_one, mul_one]
    constructor
    · calc ‖y‖ = ‖(y - c₂) + c₂‖ := by abel_nf
        _ ≤ ‖y - c₂‖ + ‖c₂‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 2 := by linarith
        _ < 1 := by norm_num
    · have hdiff : |y i₂ - c₂ i₂| ≤ 1 / 4 := (PiLp.norm_apply_le (y - c₂) i₂).trans hy
      have hc₂_i₂ : c₂ i₂ = 1 / 2 := by simp [c₂, i₂]
      rw [hc₂_i₂] at hdiff
      change 0 < y i₂
      linarith [(abs_lt.mp (lt_of_le_of_lt hdiff (by norm_num : (1 / 4 : ℝ) < 1 / 2))).1]
  let b₂ : ContDiffBump c₂ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb₂_ts : tsupport (b₂ : E3 → ℝ) ⊆ (halfSpaceBall 3 1 : Set E3) := by
    rw [b₂.tsupport_eq]
    exact hc₂_sub
  let φ₂ : 𝓓(halfSpaceBall 3 1, ℝ) := ⟨b₂, b₂.contDiff (n :=
    (⊤ : ℕ∞)), b₂.hasCompactSupport, hb₂_ts⟩
  have hrem₂_pos : 0 < ∫ x in (halfSpaceBall 3 1 : Set E3),
      x i₂ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p := by
    let g₂ : E3 → ℝ := fun x ↦
      if x ∈ (halfSpaceBall 3 1 : Set E3) then
        x i₂ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p
      else 0
    have hg₂_supp : HasCompactSupport g₂ :=
      b₂.hasCompactSupport.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0
        apply hx
        dsimp only [g₂]
        split_ifs <;> simp [φ₂, h0, Real.zero_rpow hp0.ne']
    have hg₂_cont : Continuous g₂ := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ (halfSpaceBall 3 1 : Set E3)
      · have heq : g₂ =ᶠ[𝓝 x] fun y ↦
            y i₂ ^ (p - 1) * (‖∇ δ y‖ ^ p / δ y ^ p) * |φ₂ y| ^ p := by
          filter_upwards [(halfSpaceBall 3 1).isOpen.mem_nhds hx] with y hy
          dsimp only [g₂]
          exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hy).elim
        have hx_pos : 0 < x i₂ := ((mem_halfSpaceBall_iff x).mp hx).2
        have h1 : ContinuousAt (fun y : E3 ↦ y i₂ ^ (p - 1)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i₂).continuous.continuousAt.rpow_const
            (Or.inl hx_pos.ne')
        have h2 : ContinuousAt (fun y : E3 ↦ ‖∇ δ y‖ ^ p / δ y ^ p) x :=
          ((hδ_cd.continuous_gradient (by norm_num)).norm.rpow_const
            fun _ ↦ Or.inr hp0.le).continuousAt.div
            (hδ_cd.continuous.continuousAt.rpow_const (Or.inl (hδ_pos₂ x hx).ne'))
            (Real.rpow_pos_of_pos (hδ_pos₂ x hx) p).ne'
        have h3 : ContinuousAt (fun y : E3 ↦ |φ₂ y| ^ p) x :=
          (b₂.contDiff (n := (⊤ : ℕ∞))).continuous.abs.continuousAt.rpow_const
            (Or.inr hp0.le)
        exact ((h1.mul h2).mul h3).congr heq.symm
      · have hnot : x ∉ tsupport (φ₂ : E3 → ℝ) := fun hmem ↦ hx (φ₂.tsupport_subset hmem)
        have heq : g₂ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (φ₂ : E3 → ℝ)).isOpen_compl.mem_nhds hnot] with y hy
          have hy' : y ∉ tsupport (φ₂ : E3 → ℝ) := hy
          have h0 : φ₂ y = 0 := image_eq_zero_of_notMem_tsupport hy'
          dsimp only [g₂]
          split_ifs <;> simp [h0, Real.zero_rpow hp0.ne']
        exact continuousAt_const.congr heq.symm
    have hg₂_nn : ∀ x : E3, 0 ≤ g₂ x := fun x ↦ by
      dsimp only [g₂]
      split_ifs with hx
      · have hx_pos : 0 < x i₂ := ((mem_halfSpaceBall_iff x).mp hx).2
        have hδx : 0 < δ x := hδ_pos₂ x hx
        positivity
      · exact le_rfl
    have hc₂_mem : c₂ ∈ (halfSpaceBall 3 1 : Set E3) :=
      hc₂_sub (Metric.mem_closedBall_self (by norm_num))
    have hg₂_c : g₂ c₂ ≠ 0 := by
      have h1 : (φ₂ : E3 → ℝ) c₂ = 1 :=
        b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      have h2 : c₂ i₂ = 1 / 2 := by simp [c₂, i₂]
      have hδc : 0 < δ c₂ := hδ_pos₂ c₂ hc₂_mem
      have hn1 : ‖∇ δ c₂‖ = 1 := hδ_norm c₂
      dsimp only [g₂]
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hc₂_mem).elim, h1, h2, hn1]
      positivity
    have hint_pos : 0 < ∫ x : E3, g₂ x :=
      integral_pos_of_integrable_nonneg_ne_zero hg₂_cont
        (hg₂_cont.integrable_of_hasCompactSupport hg₂_supp) hg₂_nn hg₂_c
    have hset_eq : ∫ x in (halfSpaceBall 3 1 : Set E3),
          x i₂ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p =
        ∫ x : E3, g₂ x := by
      have h1 : ∫ x in (halfSpaceBall 3 1 : Set E3),
            x i₂ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p =
          ∫ x in (halfSpaceBall 3 1 : Set E3), g₂ x :=
        setIntegral_congr_fun (halfSpaceBall 3 1).isOpen.measurableSet fun x hx ↦
          (ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim).symm
      have h2 : ∫ x in (halfSpaceBall 3 1 : Set E3), g₂ x = ∫ x : E3, g₂ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          dsimp only [g₂]
          exact ite_eq_right_iff.mpr fun hmem ↦ (hx hmem).elim
      exact h1.trans h2
    rwa [hset_eq]
  have hint_rem₂ : IntegrableOn (fun x : E3 ↦
      x i₂ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p) * |φ₂ x| ^ p) (halfSpaceBall 3 1) volume := by
    have hw : ContinuousOn (fun x : E3 ↦ x i₂ ^ (p - 1) * (‖∇ δ x‖ ^ p / δ x ^ p))
        (halfSpaceBall 3 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (EuclideanSpace.proj (𝕜 := ℝ) i₂).continuous.continuousOn.rpow_const fun x hx ↦
          Or.inl ((mem_halfSpaceBall_iff x).mp hx).2.ne'
      · refine ContinuousOn.div ?_ (hδ_cd.continuous.continuousOn.rpow_const fun x hx ↦
          Or.inl (hδ_pos₂ x hx).ne') fun x hx ↦ (Real.rpow_pos_of_pos (hδ_pos₂ x hx) p).ne'
        exact ((hδ_cd.continuous_gradient (by norm_num)).norm.rpow_const
          fun _ ↦ Or.inr hp0.le).continuousOn
    exact integrableOn_mul_abs_rpow_of_continuousOn hw hp0 φ₂
  have hineq₂ := mazya_remainder_of_nonneg_neg_div hn3 (by linarith : 2 ≤ p)
    (halfSpaceBall_le_upperHalfSpace 3 1) (hδ_cd.contDiffOn.mono (Set.subset_univ _))
    (fun x hx ↦ (hδ_pos₂ x hx).le) hdiv₂ φ₂ hint_rem₂
  exact ⟨hδ_cd.contDiffOn.mono (Set.subset_univ _), hδ_pos₁, hdiv₁,
    hδ_cd.contDiffOn.mono (Set.subset_univ _), hδ_pos₂, hdiv₂,
    ⟨φ₁, hrem₁_pos, hineq₁⟩, ⟨φ₂, hrem₂_pos, hineq₂⟩⟩

end Papers.arxiv_2108_04522
