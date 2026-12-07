module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Papers.arxiv_2106_00953.MultiDimSchemes
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodized Gaussian Density and Doeblin Mixing for `(772)` in `arxiv-2106.00953`

Formalization of the $C^\infty$ smoothness, strict positivity, Radon–Nikodym kernel
representation, and Doeblin geometric mixing for the $d$-dimensional shear-splitting scheme `(772)`
from Section 4.5 of Wang, Xin, and Zhang (2021) (`arXiv:2106.00953v1`):

1. **Periodized Gaussian density**: `periodizeGaussianDensity` summing
   `TauCeti.Probability.multivariateGaussianPDFReal` over $\mathbb{Z}^d$, with lattice tail
   bounds, summability, joint continuity on `UnitAddTorus (Fin d) × UnitAddTorus (Fin d)`, and
   joint $C^\infty$ smoothness of its Euclidean lift (`contDiff_periodizeGaussianDensity_coe`,
   `contDiff_torusTransitionDensityMultiD_lift`,
   `contDiff_torusTransitionDensityMultiD_spatial_lift`) when `IsUnit M.det` and `0 < dt`
   (`torusTransitionDensityMultiD`, `torusTransitionDensityMultiD_pos`,
   `continuous_torusTransitionDensityMultiD`, `exists_pos_le_torusTransitionDensityMultiD`).
2. **Kernel density & Doeblin geometric ergodicity**: `stepKernelMultiD_eq_withDensity`, global
   Doeblin minorization (`isDoeblinMinorized_stepKernelMultiD`,
   `isDoeblinMinorized_periodKernelMultiD`), and exponential total-variation convergence plus
   uniqueness of Haar `volume` (`periodKernelMultiD_doeblin_mixing`).

## Main declarations

* `Papers.«arxiv-2106.00953».periodizeGaussianDensity`,
  `Papers.«arxiv-2106.00953».contDiff_periodizeGaussianDensity_coe`,
  `Papers.«arxiv-2106.00953».torusTransitionDensityMultiD`,
  `Papers.«arxiv-2106.00953».torusTransitionDensityMultiD_pos`,
  `Papers.«arxiv-2106.00953».continuous_torusTransitionDensityMultiD`,
  `Papers.«arxiv-2106.00953».contDiff_torusTransitionDensityMultiD_lift`,
  `Papers.«arxiv-2106.00953».contDiff_torusTransitionDensityMultiD_spatial_lift`,
  `Papers.«arxiv-2106.00953».exists_pos_le_torusTransitionDensityMultiD`
* `Papers.«arxiv-2106.00953».stepKernelMultiD_eq_withDensity`,
  `Papers.«arxiv-2106.00953».isDoeblinMinorized_stepKernelMultiD`,
  `Papers.«arxiv-2106.00953».isDoeblinMinorized_periodKernelMultiD`,
  `Papers.«arxiv-2106.00953».periodKernelMultiD_doeblin_mixing`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.5 (`sec:HighDimensionalCases`), lines 783–788 (non-singular $\Sigma$, smoothness and
  strict positivity of the torus transition density, and uniqueness of the uniform invariant
  measure).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace Matrix ContDiff

namespace Papers.arxiv_2106_00953

/-! ### 1. Periodized Multivariate Gaussian Lattice Summation & Continuity -/

section DensityAndMixing

private lemma posDef_coercive {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : EuclideanSpace ℝ (Fin d), c * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun w ↦ by simp [Subsingleton.elim w 0]⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ⟪u, A.toEuclideanLin u⟫
  have hf_cont : Continuous f :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩ hf_cont.continuousOn
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have hn : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
    have hu0 : u₀ = 0 := PiLp.ext fun i ↦ congrFun h0 i
    simp [hu0] at hn
  have hpos : 0 < f u₀ := by
    have hdp : 0 < dotProduct u₀.ofLp (A.mulVec u₀.ofLp) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu₀_ne
    have hfeq : f u₀ = dotProduct u₀.ofLp (A.mulVec u₀.ofLp) := by
      simp only [f, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct, mul_comm]
    linarith
  refine ⟨f u₀, hpos, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp [f]
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hle : f u₀ ≤ f (‖w‖⁻¹ • w) :=
    hmin (by simp [norm_smul, inv_mul_cancel₀ hwn.ne'])
  have hscale : f (‖w‖⁻¹ • w) = (‖w‖ ^ 2)⁻¹ * f w := by
    simp only [f, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hwn.ne']
  rw [hscale, le_inv_mul_iff₀ (sq_pos_of_pos hwn)] at hle; linarith

private lemma summable_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2) := by
  let s : ℝ := 1 / Real.sqrt (2 * a)
  have hs : s ≠ 0 := div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  have hs2 : 2 * s ^ 2 = 1 / a := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
    field_simp [ha.ne']
  refine Summable.congr (Real.summable_pow_mul_exp_neg_sub_sq 0 0 hs) fun n ↦ ?_
  rw [pow_zero, one_mul, sub_zero, hs2, neg_div]
  congr 1; field_simp

private lemma summable_pi_prod_of_nonneg {d : ℕ} {g : ℤ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg : Summable g) : Summable fun m : Fin d → ℤ ↦ ∏ i : Fin d, g (m i) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
      let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
        ⟨fun p ↦ Fin.cons p.1 p.2, fun f ↦ (f 0, Fin.tail f),
          fun p ↦ Prod.ext rfl (by ext i; simp), Fin.cons_self_tail⟩
      have hprod : (fun p : ℤ × (Fin d → ℤ) ↦ g p.1 * ∏ j : Fin d, g (p.2 j)) =
          (fun m : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), g (m i)) ∘ e := by
        ext p; simp [e, Fin.prod_univ_succ]
      rw [← e.summable_iff, ← hprod]
      have htsum (k : ℤ) : (∑' m : Fin d → ℤ, g k * ∏ j : Fin d, g (m j)) =
          g k * ∑' m : Fin d → ℤ, ∏ j : Fin d, g (m j) := ih.tsum_mul_left (g k)
      exact (summable_prod_of_nonneg fun p ↦
        mul_nonneg (hg0 p.1) (Finset.prod_nonneg fun j _ ↦ hg0 _)).mpr
        ⟨fun k ↦ ih.mul_left (g k), by simp_rw [htsum]; exact Summable.mul_right _ hg⟩

private lemma gaussianPDFReal_lattice_bound {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ w : EuclideanSpace ℝ (Fin d), c * ‖w‖ ^ 2 ≤ ⟪w, S⁻¹.toEuclideanLin w⟫)
    (R : ℝ) (z : Fin d → ℝ) (hz : ∀ i, |z i| ≤ R) (m : Fin d → ℤ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 S
      (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ))) ≤
      ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (c * (d : ℝ) * R ^ 2 / 2)) *
        ∏ i : Fin d, Real.exp (-(c / 4) * (m i : ℝ) ^ 2) := by
  let C₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC₀ : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
    (Real.rpow_pos_of_pos hS.det_pos _)
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (z + fun i ↦ (m i : ℝ))
  have hsq : ‖w‖ ^ 2 = ∑ i : Fin d, (z i + (m i : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hsum : (∑ i : Fin d, (m i : ℝ) ^ 2 / 2) - (d : ℝ) * R ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hsq]
    calc (∑ i : Fin d, (m i : ℝ) ^ 2 / 2) - (d : ℝ) * R ^ 2
        = ∑ i : Fin d, ((m i : ℝ) ^ 2 / 2 - R ^ 2) := by
          simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, (z i + (m i : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have ha2 : (z i) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp (hz i)]
          nlinarith [sq_nonneg (2 * z i + (m i : ℝ))]
  have hexp_arg : -⟪w, S⁻¹.toEuclideanLin w⟫ / 2 ≤
      c * (d : ℝ) * R ^ 2 / 2 + ∑ i : Fin d, (-(c / 4) * (m i : ℝ) ^ 2) := by
    have h1 := (mul_le_mul_of_nonneg_left hsum hc.le).trans (hcoerc w)
    have h2 : ∑ i : Fin d, (-(c / 4) * (m i : ℝ) ^ 2) =
        -(c / 2) * ∑ i : Fin d, (m i : ℝ) ^ 2 / 2 := by
      rw [← Finset.mul_sum, ← Finset.sum_div]; ring
    rw [h2]; linarith
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
  change C₀ * Real.exp (-⟪w, S⁻¹.toEuclideanLin w⟫ / 2) ≤ _
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC₀.le).trans_eq ?_
  rw [Real.exp_add, Real.exp_sum]; ring

private lemma summable_periodizedGaussianPDFReal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (z : Fin d → ℝ) :
    Summable fun m : Fin d → ℤ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ))) := by
  obtain ⟨c, hc, hcoerc⟩ := posDef_coercive hS.inv
  let R : ℝ := ∑ i : Fin d, |z i|
  let K : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    Real.exp (c * (d : ℝ) * R ^ 2 / 2)
  have hbd : ∀ i : Fin d, |z i| ≤ R := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
  have hdom : Summable fun m : Fin d → ℤ ↦
      K * ∏ i : Fin d, Real.exp (-(c / 4) * (m i : ℝ) ^ 2) :=
    (summable_pi_prod_of_nonneg (fun k ↦ (Real.exp_pos _).le)
      (summable_exp_neg_mul_sq (by linarith))).mul_left K
  exact hdom.of_nonneg_of_le
    (fun m ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S _)
    (fun m ↦ gaussianPDFReal_lattice_bound hS hc hcoerc R z hbd m)

private lemma continuous_periodizedGaussianPDFReal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    Continuous (fun z : Fin d → ℝ ↦ ∑' m : Fin d → ℤ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ)))) := by
  obtain ⟨c, hc, hcoerc⟩ := posDef_coercive hS.inv
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  let R₀ : ℝ := (∑ i : Fin d, |z₀ i|) + 1
  let B : Set (Fin d → ℝ) := ⋂ i : Fin d, {z | |z i - z₀ i| < 1}
  let K : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    Real.exp (c * (d : ℝ) * R₀ ^ 2 / 2)
  have hB_open : IsOpen B := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const
  have hB_bound : ∀ z ∈ B, ∀ i, |z i| ≤ R₀ := fun z hz i ↦ by
    have hzi : |z i - z₀ i| < 1 := Set.mem_iInter.mp hz i
    have h1 : |z i| ≤ |z i - z₀ i| + |z₀ i| := by simpa using abs_add_le (z i - z₀ i) (z₀ i)
    have h2 : |z₀ i| ≤ ∑ j : Fin d, |z₀ j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (z₀ j)) (Finset.mem_univ i)
    linarith
  have hdom : Summable fun m : Fin d → ℤ ↦
      K * ∏ i : Fin d, Real.exp (-(c / 4) * (m i : ℝ) ^ 2) :=
    (summable_pi_prod_of_nonneg (fun k ↦ (Real.exp_pos _).le)
      (summable_exp_neg_mul_sq (by linarith))).mul_left K
  have hcont_term (m : Fin d → ℤ) : Continuous (fun z : Fin d → ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ)))) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hlin : Continuous (fun z : Fin d → ℝ ↦ WithLp.toLp 2 (z + fun i ↦ (m i : ℝ))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_id.add continuous_const)
    exact continuous_const.mul (Real.continuous_exp.comp ((((hlin.sub continuous_const).inner
      ((LinearMap.continuous_of_finiteDimensional _).comp
        (hlin.sub continuous_const))).neg).div_const 2))
  have hcontOn : ContinuousOn (fun z : Fin d → ℝ ↦ ∑' m : Fin d → ℤ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ)))) B := by
    refine continuousOn_tsum (fun m ↦ (hcont_term m).continuousOn) hdom fun m z hz ↦ ?_
    rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S _)]
    exact gaussianPDFReal_lattice_bound hS hc hcoerc R₀ z (hB_bound z hz) m
  exact hcontOn.continuousAt (hB_open.mem_nhds (Set.mem_iInter.mpr fun i ↦ by simp))

/-- Periodized multivariate Gaussian density on `UnitAddTorus (Fin d)` for covariance `S`. -/
def periodizeGaussianDensity {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (u : UnitAddTorus (Fin d)) : ℝ :=
  ∑' m : Fin d → ℤ, TauCeti.Probability.multivariateGaussianPDFReal 0 S
    (WithLp.toLp 2 ((fun i ↦ (u i).out) + fun i ↦ (m i : ℝ)))

@[simp] theorem periodizeGaussianDensity_coe {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) :
    periodizeGaussianDensity S (fun i ↦ (z i : UnitAddCircle)) =
      ∑' m : Fin d → ℤ, TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ))) := by
  have hcoe : (fun i : Fin d ↦ (((fun i ↦ (z i : UnitAddCircle)) i).out : UnitAddCircle)) =
      fun i ↦ (z i : UnitAddCircle) := by ext i; simp
  obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp hcoe.symm
  rw [periodizeGaussianDensity, hk, ← (Equiv.addLeft (-k)).tsum_eq]
  refine tsum_congr fun m ↦ congrArg (TauCeti.Probability.multivariateGaussianPDFReal 0 S) ?_
  ext i; simp [add_assoc]

private lemma one_add_norm_le_prod {d : ℕ} (m : Fin d → ℤ) :
    1 + ‖(fun i ↦ (m i : ℝ))‖ ≤ ∏ i : Fin d, (1 + |(m i : ℝ)|) := by
  have hprod_ge_one : 1 ≤ ∏ i : Fin d, (1 + |(m i : ℝ)|) :=
    Finset.prod_induction _ (fun p ↦ 1 ≤ p)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun i _ ↦ le_add_of_nonneg_right (abs_nonneg _)
  have hnorm_le : ‖(fun i ↦ (m i : ℝ))‖ ≤ (∏ i : Fin d, (1 + |(m i : ℝ)|)) - 1 := by
    refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hprod_ge_one)).mpr fun j ↦ ?_
    have herase : 1 ≤ ∏ i ∈ Finset.univ.erase j, (1 + |(m i : ℝ)|) :=
      Finset.prod_induction _ (fun p ↦ 1 ≤ p)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun i _ ↦ le_add_of_nonneg_right (abs_nonneg _)
    have hsingle : 1 + |(m j : ℝ)| ≤ ∏ i : Fin d, (1 + |(m i : ℝ)|) := by
      calc 1 + |(m j : ℝ)|
          = (1 + |(m j : ℝ)|) * 1 := (mul_one _).symm
        _ ≤ (1 + |(m j : ℝ)|) * ∏ i ∈ Finset.univ.erase j, (1 + |(m i : ℝ)|) :=
            mul_le_mul_of_nonneg_left herase (by positivity)
        _ = ∏ i : Fin d, (1 + |(m i : ℝ)|) :=
            Finset.mul_prod_erase Finset.univ (fun i ↦ 1 + |(m i : ℝ)|) (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    linarith
  linarith

private lemma iteratedFDeriv_id_ge_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (hj : 2 ≤ j) (u : E) : iteratedFDeriv ℝ j (id : E → E) u = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfderiv : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    ext y v; simp
  rw [hfderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  simp

private lemma contDiff_periodizedGaussianPDFReal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦ ∑' m : Fin d → ℤ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (z + fun i ↦ (m i : ℝ)))) := by
  obtain ⟨c, hc, hcoerc⟩ := posDef_coercive hS.inv
  let C₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _)
    (Real.rpow_nonneg hS.det_pos.le _)
  let B₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            -(1 / 2 : ℝ) * ⟪WithLp.toLp 2 u, S⁻¹.toEuclideanLin (WithLp.toLp 2 v)⟫
          map_add' := fun v₁ v₂ ↦ by simp [map_add, inner_add_right, mul_add]
          map_smul' := fun r v ↦ by simp [map_smul, real_inner_smul_right]; ring }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [inner_add_left, mul_add]
      map_smul' := fun r u ↦ by ext v; simp [real_inner_smul_left]; ring }
  let B₁ : (Fin d → ℝ) →ₗ[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) :=
    { toFun := fun u ↦ (B₀ u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; simp [B₀, inner_add_left, mul_add]; ring
      map_smul' := fun r u ↦ by ext v; simp [B₀] }
  let B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ := B₁.toContinuousLinearMap
  have hB_apply (u v : Fin d → ℝ) :
      B u v = -(1 / 2 : ℝ) * ⟪WithLp.toLp 2 u, S⁻¹.toEuclideanLin (WithLp.toLp 2 v)⟫ := rfl
  let q : (Fin d → ℝ) → ℝ := fun u ↦ B u u
  have hq_cd : ContDiff ℝ ∞ q := B.contDiff.clm_apply contDiff_id
  let f₀ : (Fin d → ℝ) → ℝ := fun u ↦ C₀ * Real.exp (q u)
  have hf₀_eq (u : Fin d → ℝ) :
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 u) = f₀ u := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [f₀, q, C₀]; rw [sub_zero, hB_apply]
    congr 2; ring
  have hf₀_cd : ContDiff ℝ ∞ f₀ := contDiff_const.mul (Real.contDiff_exp.comp hq_cd)
  let D₀ : ℝ := 2 * ‖B‖ + 1
  have hD₀_ge_one : 1 ≤ D₀ := by linarith [norm_nonneg B]
  have hq_bound : ∀ u : Fin d → ℝ, ∀ i : ℕ, 1 ≤ i →
      ‖iteratedFDeriv ℝ i q u‖ ≤ (D₀ * (1 + ‖u‖)) ^ i := fun u i hi ↦ by
    have hbil := B.norm_iteratedFDeriv_le_of_bilinear contDiff_id contDiff_id u (n := i)
      (WithTop.coe_le_coe.mpr le_top)
    have hD_ge_one : 1 ≤ D₀ * (1 + ‖u‖) :=
      one_le_mul_of_one_le_of_one_le hD₀_ge_one (by linarith [norm_nonneg u])
    rcases eq_or_ne i 1 with rfl | hi1
    · have h0 : ‖iteratedFDeriv ℝ 0 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ = ‖u‖ := by
        simp [norm_iteratedFDeriv_zero]
      have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hsum : (∑ l ∈ Finset.range 2, (Nat.choose 1 l : ℝ) *
          ‖iteratedFDeriv ℝ l (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
          ‖iteratedFDeriv ℝ (1 - l) (id : (Fin d → ℝ) → Fin d → ℝ) u‖) ≤ 2 * ‖u‖ := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        change (Nat.choose 1 0 : ℝ) * ‖iteratedFDeriv ℝ 0 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
            ‖iteratedFDeriv ℝ 1 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ +
          (Nat.choose 1 1 : ℝ) * ‖iteratedFDeriv ℝ 1 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
            ‖iteratedFDeriv ℝ 0 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ ≤ 2 * ‖u‖
        rw [h0]
        norm_num
        nlinarith [norm_nonneg u]
      have h1 : ‖iteratedFDeriv ℝ 1 q u‖ ≤ 2 * ‖B‖ * ‖u‖ :=
        hbil.trans ((mul_le_mul_of_nonneg_left hsum (norm_nonneg B)).trans_eq (by ring))
      have h2 : 2 * ‖B‖ * ‖u‖ ≤ D₀ * (1 + ‖u‖) := by
        nlinarith [norm_nonneg B, norm_nonneg u]
      simpa using h1.trans h2
    · rcases eq_or_ne i 2 with rfl | hi2
      · have h0 : ‖iteratedFDeriv ℝ 0 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ = ‖u‖ := by
          simp [norm_iteratedFDeriv_zero]
        have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have h2_id : ‖iteratedFDeriv ℝ 2 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ = 0 := by
          rw [iteratedFDeriv_id_ge_two (le_refl 2) u, norm_zero]
        have hsum : (∑ l ∈ Finset.range 3, (Nat.choose 2 l : ℝ) *
              ‖iteratedFDeriv ℝ l (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
              ‖iteratedFDeriv ℝ (2 - l) (id : (Fin d → ℝ) → Fin d → ℝ) u‖) ≤ 2 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          change ((Nat.choose 2 0 : ℝ) *
                ‖iteratedFDeriv ℝ 0 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
                ‖iteratedFDeriv ℝ 2 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ +
              (Nat.choose 2 1 : ℝ) *
                ‖iteratedFDeriv ℝ 1 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
                ‖iteratedFDeriv ℝ 1 (id : (Fin d → ℝ) → Fin d → ℝ) u‖) +
            (Nat.choose 2 2 : ℝ) *
              ‖iteratedFDeriv ℝ 2 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
              ‖iteratedFDeriv ℝ 0 (id : (Fin d → ℝ) → Fin d → ℝ) u‖ ≤ 2
          rw [h0, h2_id]
          norm_num
          nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ (Fin d → ℝ))]
        have h1 : ‖iteratedFDeriv ℝ 2 q u‖ ≤ 2 * ‖B‖ :=
          hbil.trans ((mul_le_mul_of_nonneg_left hsum (norm_nonneg B)).trans_eq (by ring))
        have h2 : 2 * ‖B‖ ≤ D₀ * (1 + ‖u‖) := by
          nlinarith [norm_nonneg B, norm_nonneg u]
        have h3 : D₀ * (1 + ‖u‖) ≤ (D₀ * (1 + ‖u‖)) ^ 2 := by nlinarith
        exact h1.trans (h2.trans h3)
      · have hi3 : 3 ≤ i := by omega
        have hsum0 : (∑ l ∈ Finset.range (i + 1), (Nat.choose i l : ℝ) *
            ‖iteratedFDeriv ℝ l (id : (Fin d → ℝ) → Fin d → ℝ) u‖ *
            ‖iteratedFDeriv ℝ (i - l) (id : (Fin d → ℝ) → Fin d → ℝ) u‖) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          rcases le_or_gt 2 l with hl2 | hl2
          · simp [iteratedFDeriv_id_ge_two hl2 u]
          · have hil : 2 ≤ i - l := by omega
            simp [iteratedFDeriv_id_ge_two hil u]
        rw [hsum0, mul_zero] at hbil
        exact hbil.trans (pow_nonneg (by linarith) i)
  have hexp_iter (j : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ j Real.exp t‖ = Real.exp t := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos t).le]
  have hf₀_bound : ∀ (j : ℕ) (u : Fin d → ℝ),
      ‖iteratedFDeriv ℝ j f₀ u‖ ≤
        C₀ * (Nat.factorial j : ℝ) * D₀ ^ j * (1 + ‖u‖) ^ j * Real.exp (q u) := fun j u ↦ by
    have hf₀_smul : f₀ = C₀ • (Real.exp ∘ q) := by ext y; simp [f₀, smul_eq_mul]
    have hsmul : iteratedFDeriv ℝ j f₀ u = C₀ • iteratedFDeriv ℝ j (Real.exp ∘ q) u := by
      rw [hf₀_smul, iteratedFDeriv_const_smul_apply
        (((Real.contDiff_exp.comp hq_cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
    rw [hsmul, norm_smul, Real.norm_of_nonneg hC₀]
    calc C₀ * ‖iteratedFDeriv ℝ j (Real.exp ∘ q) u‖
        ≤ C₀ * ((Nat.factorial j : ℝ) * Real.exp (q u) * (D₀ * (1 + ‖u‖)) ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀
          exact norm_iteratedFDeriv_comp_le Real.contDiff_exp hq_cd
            (WithTop.coe_le_coe.mpr le_top) u (C := Real.exp (q u)) (D := D₀ * (1 + ‖u‖))
            (fun i _ ↦ (hexp_iter i (q u)).le) (fun i hi1 _ ↦ hq_bound u i hi1)
      _ = C₀ * (Nat.factorial j : ℝ) * D₀ ^ j * (1 + ‖u‖) ^ j * Real.exp (q u) := by
          rw [mul_pow]; ring
  refine TauCeti.contDiff_tsum_of_locally_summable (N := (⊤ : ℕ∞)) (fun m ↦ ?_) fun z₀ ↦ ?_
  · simp_rw [hf₀_eq]
    exact hf₀_cd.comp (contDiff_id.add contDiff_const)
  · refine ⟨1, zero_lt_one, fun k _ ↦ ?_⟩
    let R₀ : ℝ := ‖z₀‖ + 1
    have hR₀_nn : 0 ≤ R₀ := by positivity
    let K_lat : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (c * (d : ℝ) * R₀ ^ 2 / 2)
    have hK_lat_nn : 0 ≤ K_lat := mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _)
      (Real.rpow_nonneg hS.det_pos.le _)) (Real.exp_pos _).le
    let A : ℝ := (Nat.factorial k : ℝ) ^ 2 * D₀ ^ k * (1 + R₀) ^ k * K_lat
    have hA_nn : 0 ≤ A := by positivity
    let g1d : ℤ → ℝ := fun r ↦ (1 + |(r : ℝ)|) ^ k * Real.exp (-(c / 4) * (r : ℝ) ^ 2)
    have hg1d_nn (r : ℤ) : 0 ≤ g1d r := mul_nonneg (pow_nonneg (by positivity) k)
      (Real.exp_pos _).le
    have hg1d_sum : Summable g1d := by
      have hdom : Summable fun r : ℤ ↦
          (2 : ℝ) ^ k * (Real.exp (-(c / 4) * (r : ℝ) ^ 2) +
            |(r : ℝ)| ^ k * Real.exp (-(c / 4) * (r : ℝ) ^ 2)) := by
        have hs0 : Summable fun r : ℤ ↦ Real.exp (-(c / 4) * (r : ℝ) ^ 2) :=
          summable_exp_neg_mul_sq (by linarith)
        have hsk : Summable fun r : ℤ ↦ |(r : ℝ)| ^ k * Real.exp (-(c / 4) * (r : ℝ) ^ 2) := by
          refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div k 0 (b := 4 / c)
            (by positivity)).congr fun r ↦ ?_
          congr 2; rw [sub_zero, neg_div, div_div_eq_mul_div]; field_simp [hc.ne']
        exact (hs0.add hsk).mul_left ((2 : ℝ) ^ k)
      refine hdom.of_nonneg_of_le hg1d_nn fun r ↦ ?_
      have h1 : (1 + |(r : ℝ)|) ^ k ≤ (2 : ℝ) ^ k * (1 + |(r : ℝ)| ^ k) := by
        have hmax : 1 + |(r : ℝ)| ≤ 2 * max 1 |(r : ℝ)| := by
          linarith [le_max_left 1 |(r : ℝ)|, le_max_right 1 |(r : ℝ)|]
        have hpow : (1 + |(r : ℝ)|) ^ k ≤ (2 * max 1 |(r : ℝ)|) ^ k :=
          pow_le_pow_left₀ (by positivity) hmax k
        rw [mul_pow] at hpow
        have hmp : (max 1 |(r : ℝ)|) ^ k ≤ 1 + |(r : ℝ)| ^ k := by
          rcases le_total 1 |(r : ℝ)| with hr | hr
          · rw [max_eq_right hr]; linarith
          · rw [max_eq_left hr, one_pow]; linarith [pow_nonneg (abs_nonneg (r : ℝ)) k]
        exact hpow.trans (mul_le_mul_of_nonneg_left hmp (by positivity))
      calc g1d r
          = (1 + |(r : ℝ)|) ^ k * Real.exp (-(c / 4) * (r : ℝ) ^ 2) := rfl
        _ ≤ ((2 : ℝ) ^ k * (1 + |(r : ℝ)| ^ k)) * Real.exp (-(c / 4) * (r : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (2 : ℝ) ^ k * (Real.exp (-(c / 4) * (r : ℝ) ^ 2) +
              |(r : ℝ)| ^ k * Real.exp (-(c / 4) * (r : ℝ) ^ 2)) := by ring
    refine ⟨fun m ↦ A * ∏ i : Fin d, g1d (m i),
      (summable_pi_prod_of_nonneg hg1d_nn hg1d_sum).mul_left A, fun m z hz ↦ ?_⟩
    have hz_norm : ‖z‖ ≤ R₀ := by
      have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - z₀) z₀
      have h2 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith
    have hz_coord (i : Fin d) : |z i| ≤ R₀ := by
      have h := norm_le_pi_norm z i
      rw [Real.norm_eq_abs] at h
      exact h.trans hz_norm
    let mR : Fin d → ℝ := fun i ↦ (m i : ℝ)
    let shift : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ y + mR
    have hshift_cd : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const
    have hshift_fderiv (y : Fin d → ℝ) :
        fderiv ℝ shift y = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
      dsimp only [shift]; rw [fderiv_add_const, fderiv_fun_id]
    have hshift_deriv1 (y : Fin d → ℝ) : ‖iteratedFDeriv ℝ 1 shift y‖ ≤ 1 := by
      rw [norm_iteratedFDeriv_one, hshift_fderiv]
      exact ContinuousLinearMap.norm_id_le
    have hshift_deriv_ge2 {i : ℕ} (hi : 2 ≤ i) (y : Fin d → ℝ) :
        iteratedFDeriv ℝ i shift y = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 2 := ⟨i - 2, by omega⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      have hf : fderiv ℝ shift = fun _ ↦ ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
        funext hshift_fderiv
      rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
      simp
    have hshift_D : ∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i shift z‖ ≤ (1 : ℝ) ^ i := by
      intro i hi1 _
      rw [one_pow]
      rcases eq_or_ne i 1 with rfl | hi
      · exact hshift_deriv1 z
      · have hi2 : 2 ≤ i := by omega
        rw [hshift_deriv_ge2 hi2 z, norm_zero]
        exact zero_le_one
    have hfun_eq : (fun y : Fin d → ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (WithLp.toLp 2 (y + fun i ↦ (m i : ℝ)))) = f₀ ∘ shift := funext fun y ↦ hf₀_eq (y + mR)
    have h1zm : 1 + ‖z + mR‖ ≤ (1 + R₀) * ∏ i : Fin d, (1 + |(m i : ℝ)|) := by
      have h1 : 1 + ‖z + mR‖ ≤ 1 + ‖z‖ + ‖mR‖ := by linarith [norm_add_le z mR]
      have h2 : 1 + ‖z‖ + ‖mR‖ ≤ (1 + R₀) * (1 + ‖mR‖) := by nlinarith [norm_nonneg mR]
      have h3 : (1 + R₀) * (1 + ‖mR‖) ≤ (1 + R₀) * ∏ i : Fin d, (1 + |(m i : ℝ)|) :=
        mul_le_mul_of_nonneg_left (one_add_norm_le_prod m) (by positivity)
      exact h1.trans (h2.trans h3)
    have hC_bound : ∀ i : ℕ, i ≤ k →
        ‖iteratedFDeriv ℝ i f₀ (shift z)‖ ≤
          C₀ * (Nat.factorial k : ℝ) * D₀ ^ k * (1 + R₀) ^ k *
            (∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k) * Real.exp (q (z + mR)) := fun i hik ↦ by
      have hi_le := hf₀_bound i (z + mR)
      have hfac : (Nat.factorial i : ℝ) ≤ (Nat.factorial k : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hik)
      have hD_pow : D₀ ^ i ≤ D₀ ^ k := pow_le_pow_right₀ hD₀_ge_one hik
      have hnorm_pow : (1 + ‖z + mR‖) ^ i ≤ (1 + ‖z + mR‖) ^ k :=
        pow_le_pow_right₀ (by linarith [norm_nonneg (z + mR)]) hik
      have hnorm_prod : (1 + ‖z + mR‖) ^ k ≤
          (1 + R₀) ^ k * ∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k := by
        have hp := pow_le_pow_left₀ (by positivity) h1zm k
        simpa [mul_pow, Finset.prod_pow] using hp
      have hexp_nn : 0 ≤ Real.exp (q (z + mR)) := (Real.exp_pos _).le
      calc ‖iteratedFDeriv ℝ i f₀ (shift z)‖
          ≤ C₀ * (Nat.factorial i : ℝ) * D₀ ^ i * (1 + ‖z + mR‖) ^ i * Real.exp (q (z + mR)) :=
              hi_le
        _ ≤ C₀ * (Nat.factorial k : ℝ) * D₀ ^ k * (1 + ‖z + mR‖) ^ k * Real.exp (q (z + mR)) := by
            gcongr
        _ ≤ C₀ * (Nat.factorial k : ℝ) * D₀ ^ k *
              ((1 + R₀) ^ k * ∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k) * Real.exp (q (z + mR)) := by
            gcongr
        _ = C₀ * (Nat.factorial k : ℝ) * D₀ ^ k * (1 + R₀) ^ k *
              (∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k) * Real.exp (q (z + mR)) := by ring
    have hcomp_z := norm_iteratedFDeriv_comp_le hf₀_cd hshift_cd
      (WithTop.coe_le_coe.mpr le_top) z hC_bound hshift_D
    have hlat := gaussianPDFReal_lattice_bound hS hc hcoerc R₀ z hz_coord m
    have hlat' : C₀ * Real.exp (q (z + mR)) ≤
        K_lat * ∏ i : Fin d, Real.exp (-(c / 4) * (m i : ℝ) ^ 2) := by
      simpa only [hf₀_eq, f₀, C₀, K_lat] using hlat
    rw [hfun_eq]
    calc ‖iteratedFDeriv ℝ k (f₀ ∘ shift) z‖
        ≤ (Nat.factorial k : ℝ) * (C₀ * (Nat.factorial k : ℝ) * D₀ ^ k * (1 + R₀) ^ k *
            (∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k) * Real.exp (q (z + mR))) * (1 : ℝ) ^ k :=
            hcomp_z
      _ = ((Nat.factorial k : ℝ) ^ 2 * D₀ ^ k * (1 + R₀) ^ k *
            (∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k)) * (C₀ * Real.exp (q (z + mR))) := by ring
      _ ≤ ((Nat.factorial k : ℝ) ^ 2 * D₀ ^ k * (1 + R₀) ^ k *
            (∏ j : Fin d, (1 + |(m j : ℝ)|) ^ k)) *
            (K_lat * ∏ i : Fin d, Real.exp (-(c / 4) * (m i : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hlat' (by positivity)
      _ = A * ∏ i : Fin d, g1d (m i) := by
            simp only [A, g1d, Finset.prod_mul_distrib]; ring

/-- Smoothness of `z ↦ periodizeGaussianDensity S (fun i ↦ (z i : UnitAddCircle))` on
$\mathbb{R}^d$ when `S` is positive definite. -/
theorem contDiff_periodizeGaussianDensity_coe {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦
      periodizeGaussianDensity S (fun i ↦ (z i : UnitAddCircle))) := by
  simpa only [periodizeGaussianDensity_coe] using contDiff_periodizedGaussianPDFReal hS

/-! ### 2. Pushforward Density, Transition Density, and Doeblin Mixing -/

private theorem map_coe_withDensity_pi {d : ℕ} {f : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ((volume : Measure (Fin d → ℝ)).withDensity f).map
        (fun x : Fin d → ℝ ↦ (fun i ↦ (x i : UnitAddCircle) : UnitAddTorus (Fin d))) =
      volume.withDensity fun u : UnitAddTorus (Fin d) ↦
        ∑' m : Fin d → ℤ, f ((fun i ↦ (u i).out) + fun i ↦ (m i : ℝ)) := by
  classical
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x i ↦ (x i : UnitAddCircle)
  have hq_meas : Measurable q :=
    measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  let G : UnitAddTorus (Fin d) → ℝ≥0∞ :=
    fun u ↦ ∑' m : Fin d → ℤ, f ((fun i ↦ (u i).out) + fun i ↦ (m i : ℝ))
  have hG_coe (z : Fin d → ℝ) : G (q z) = ∑' m : Fin d → ℤ, f (z + fun i ↦ (m i : ℝ)) := by
    have hcoe : (fun i : Fin d ↦ ((q z i).out : UnitAddCircle)) = q z := by ext i; simp [q]
    obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp hcoe.symm
    change (∑' m : Fin d → ℤ, f ((fun i ↦ (q z i).out) + fun i ↦ (m i : ℝ))) = _
    rw [hk, ← (Equiv.addLeft (-k)).tsum_eq]
    exact tsum_congr fun m ↦ congrArg f (by ext i; simp [add_assoc])
  let Q : (Fin d → ℤ) → Set (Fin d → ℝ) :=
    fun m ↦ Set.univ.pi fun i ↦ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)
  have hQ_meas (m : Fin d → ℤ) : MeasurableSet (Q m) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hQ_disj : Pairwise fun m m' ↦ Disjoint (Q m) (Q m') := fun m m' hmm' ↦
    Set.disjoint_iff.mpr fun x ⟨hxm, hxm'⟩ ↦ hmm' <| funext fun i ↦ by
      have h1 : m i < m' i + 1 := by
        exact_mod_cast (hxm i (Set.mem_univ i)).1.trans_le (hxm' i (Set.mem_univ i)).2
      have h2 : m' i < m i + 1 := by
        exact_mod_cast (hxm' i (Set.mem_univ i)).1.trans_le (hxm i (Set.mem_univ i)).2
      omega
  have hQ_cover : (⋃ m : Fin d → ℤ, Q m) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i _ ↦ ?_⟩
    simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact ⟨by linarith [Int.ceil_lt_add_one (x i)], Int.le_ceil (x i)⟩
  ext A hA
  have hA' : MeasurableSet (q ⁻¹' A) := hq_meas hA
  rw [Measure.map_apply hq_meas hA, withDensity_apply _ hA', withDensity_apply _ hA,
    ← lintegral_indicator hA', ← lintegral_indicator hA]
  have hind_lhs : (∫⁻ x : Fin d → ℝ, (q ⁻¹' A).indicator f x ∂volume) =
      ∑' m : Fin d → ℤ, ∫⁻ x in Q m, (q ⁻¹' A).indicator f x ∂volume := by
    rw [← lintegral_iUnion hQ_meas hQ_disj, hQ_cover, Measure.restrict_univ]
  have hshift (m : Fin d → ℤ) :
      (∫⁻ x in Q m, (q ⁻¹' A).indicator f x ∂volume) =
        ∫⁻ y in Q 0, A.indicator (fun _ ↦ f (y + fun i ↦ (m i : ℝ))) (q y) ∂volume := by
    rw [← lintegral_indicator (hQ_meas m), ← lintegral_indicator (hQ_meas 0)]
    have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (fun i ↦ (m i : ℝ))
    rw [← hmp.lintegral_comp ((hf.indicator hA').indicator (hQ_meas m))]
    refine lintegral_congr fun y ↦ ?_
    have hyQ : (y + fun i ↦ (m i : ℝ)) ∈ Q m ↔ y ∈ Q 0 := by
      simp only [Q, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioc, Pi.add_apply,
        Pi.zero_apply, Int.cast_zero, zero_add]
      exact forall_congr' fun i ↦
        ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    have hyq : q (y + fun i ↦ (m i : ℝ)) = q y :=
      (TauCeti.UnitAddTorus.coe_eq_coe_iff.mpr ⟨m, rfl⟩).symm
    by_cases hy0 : y ∈ Q 0
    · rw [Set.indicator_of_mem (hyQ.mpr hy0), Set.indicator_of_mem hy0]
      by_cases hqy : q y ∈ A
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (by rwa [hyq])), Set.indicator_of_mem hqy]
      · rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr (by rwa [hyq])),
          Set.indicator_of_notMem hqy]
    · rw [Set.indicator_of_notMem (hyQ.not.mpr hy0), Set.indicator_of_notMem hy0]
  have hmeas_term (m : Fin d → ℤ) :
      AEMeasurable (fun y : Fin d → ℝ ↦ A.indicator (fun _ ↦ f (y + fun i ↦ (m i : ℝ))) (q y))
        (volume.restrict (Q 0)) := by
    have h1 : (fun y : Fin d → ℝ ↦ A.indicator (fun _ ↦ f (y + fun i ↦ (m i : ℝ))) (q y)) =
        (q ⁻¹' A).indicator (fun y ↦ f (y + fun i ↦ (m i : ℝ))) := by
      ext y; by_cases hy : q y ∈ A <;> simp [hy]
    rw [h1]; exact ((hf.comp (measurable_id.add measurable_const)).indicator hA').aemeasurable
  rw [hind_lhs]; simp_rw [hshift]; rw [← lintegral_tsum hmeas_term]
  have hcongr : (∫⁻ y in Q 0, (∑' m : Fin d → ℤ,
        A.indicator (fun _ ↦ f (y + fun i ↦ (m i : ℝ))) (q y)) ∂volume) =
      ∫⁻ y in Q 0, A.indicator G (q y) ∂volume :=
    setLIntegral_congr_fun (hQ_meas 0) fun y _ ↦ by
      by_cases hy : q y ∈ A
      · simp only [Set.indicator_of_mem hy, hG_coe]
      · simp only [Set.indicator_of_notMem hy, tsum_zero]
  have hQ0 : Q 0 = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} := by
    ext x; simp [Q]
  rw [hcongr, hQ0, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.lintegral_preimage (A.indicator G) (fun _ ↦ (0 : ℝ))).symm

/-- Periodized multivariate Gaussian transition density on
`UnitAddTorus (Fin d) × UnitAddTorus (Fin d)` for one step of `(772)`. -/
def torusTransitionDensityMultiD {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (τ : UnitAddCircle) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) : ℝ :=
  periodizeGaussianDensity (dt • (M * Mᵀ)) (p.2 - torusStepDetMultiD v dt τ p.1)

theorem torusTransitionDensityMultiD_def {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) :
    torusTransitionDensityMultiD v M dt τ = fun p ↦
      periodizeGaussianDensity (dt • (M * Mᵀ)) (p.2 - torusStepDetMultiD v dt τ p.1) := by rfl

@[simp] theorem torusTransitionDensityMultiD_apply {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle)
    (x y : UnitAddTorus (Fin d)) :
    torusTransitionDensityMultiD v M dt τ (x, y) =
      periodizeGaussianDensity (dt • (M * Mᵀ)) (y - torusStepDetMultiD v dt τ x) := by rfl

/-- Strict positivity of `torusTransitionDensityMultiD` when `IsUnit M.det` and `0 < dt`. -/
theorem torusTransitionDensityMultiD_pos {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt)
    (τ : UnitAddCircle) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :
    0 < torusTransitionDensityMultiD v M dt τ p := by
  have hS : (dt • (M * Mᵀ)).PosDef := (Matrix.posDef_mul_transpose_of_isUnit_det hM).smul hdt
  let u : UnitAddTorus (Fin d) := p.2 - torusStepDetMultiD v dt τ p.1
  let z : Fin d → ℝ := fun i ↦ (u i).out
  have hz : (fun i : Fin d ↦ (z i : UnitAddCircle)) = u := by ext i; simp [z]
  change 0 < periodizeGaussianDensity (dt • (M * Mᵀ)) u
  rw [← hz, periodizeGaussianDensity_coe]
  exact (summable_periodizedGaussianPDFReal hS z).tsum_pos
    (fun m ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _ _) 0
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos 0 _)

/-- Joint continuity of `torusTransitionDensityMultiD` when `IsUnit M.det` and `0 < dt`. -/
theorem continuous_torusTransitionDensityMultiD {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt)
    (τ : UnitAddCircle) : Continuous (torusTransitionDensityMultiD v M dt τ) := by
  have hS : (dt • (M * Mᵀ)).PosDef := (Matrix.posDef_mul_transpose_of_isUnit_det hM).smul hdt
  have hquot : Topology.IsQuotientMap
      (fun z : Fin d → ℝ ↦ (fun i ↦ (z i : UnitAddCircle) : UnitAddTorus (Fin d))) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  have hcont_p : Continuous (periodizeGaussianDensity (dt • (M * Mᵀ))) := by
    rw [hquot.continuous_iff]
    simpa only [Function.comp_def, periodizeGaussianDensity_coe] using
      continuous_periodizedGaussianPDFReal hS
  exact hcont_p.comp (continuous_snd.sub ((continuous_torusStepDetMultiD v dt).comp
    (continuous_const.prodMk continuous_fst)))

private theorem contDiff_liftStepSeq {d : ℕ} (v : VelocityField d) (dt : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) ↦ liftStepSeq v dt p.1 k p.2) := by
  induction k with
  | zero => simpa only [liftStepSeq_zero] using contDiff_snd
  | succ k ih =>
      by_cases hk : k < d
      · have hstep : (fun p : ℝ × (Fin d → ℝ) ↦ liftStepSeq v dt p.1 (k + 1) p.2) =
            fun p j ↦ if j = ⟨k, hk⟩ then
              liftStepSeq v dt p.1 k p.2 ⟨k, hk⟩ +
                dt * v.val ⟨k, hk⟩ (spaceTimeLift (p.1 + dt / 2) (liftStepSeq v dt p.1 k p.2))
            else liftStepSeq v dt p.1 k p.2 j := by
          ext p j
          simp [liftStepSeq_succ, hk, Function.update_apply]
        rw [hstep, contDiff_pi]
        intro j
        by_cases hj : j = ⟨k, hk⟩
        · simp only [hj, ↓reduceIte]
          have hv : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) ↦
              v.val ⟨k, hk⟩ (spaceTimeLift q.1 q.2) :=
            isSmoothSpaceTime_iff.mp (v.smooth ⟨k, hk⟩)
          exact ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).comp ih).add
            (contDiff_const.mul (hv.comp ((contDiff_fst.add contDiff_const).prodMk ih)))
        · simp only [hj, ↓reduceIte]
          exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp ih
      · simpa only [liftStepSeq_succ, hk, ↓reduceDIte] using ih

/-- Joint $C^\infty$ smoothness of the lifted deterministic step `liftStepDetMultiD` in `(τ, x)`. -/
theorem contDiff_liftStepDetMultiD {d : ℕ} (v : VelocityField d) (dt : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) ↦ liftStepDetMultiD v dt p.1 p.2) := by
  simpa only [liftStepDetMultiD_def] using contDiff_liftStepSeq v dt d

/-- Joint $C^\infty$ smoothness of the lifted transition density `torusTransitionDensityMultiD` in
`(τ, x, y)` on $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d$ when `IsUnit M.det` and
`0 < dt`. -/
theorem contDiff_torusTransitionDensityMultiD_lift {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      torusTransitionDensityMultiD v M dt (q.1 : UnitAddCircle)
        ((fun i ↦ (q.2.1 i : UnitAddCircle)), (fun i ↦ (q.2.2 i : UnitAddCircle))) := by
  have hS : (dt • (M * Mᵀ)).PosDef := (Matrix.posDef_mul_transpose_of_isUnit_det hM).smul hdt
  have heq : (fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
        torusTransitionDensityMultiD v M dt (q.1 : UnitAddCircle)
          ((fun i ↦ (q.2.1 i : UnitAddCircle)), (fun i ↦ (q.2.2 i : UnitAddCircle)))) =
      fun q ↦ periodizeGaussianDensity (dt • (M * Mᵀ))
        (fun i ↦ ((q.2.2 i - liftStepDetMultiD v dt q.1 q.2.1 i : ℝ) : UnitAddCircle)) := by
    ext q
    rw [torusTransitionDensityMultiD_apply, torusStepDetMultiD_coe]
    rfl
  rw [heq]
  exact (contDiff_periodizeGaussianDensity_coe hS).comp
    ((contDiff_snd.comp contDiff_snd).sub
      ((contDiff_liftStepDetMultiD v dt).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))

/-- Joint spatial $C^\infty$ smoothness of `torusTransitionDensityMultiD` in `(x, y)` for fixed
`τ` when `IsUnit M.det` and `0 < dt`. -/
theorem contDiff_torusTransitionDensityMultiD_spatial_lift {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt) (τ : ℝ) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      torusTransitionDensityMultiD v M dt (τ : UnitAddCircle)
        ((fun i ↦ (q.1 i : UnitAddCircle)), (fun i ↦ (q.2 i : UnitAddCircle))) :=
  (contDiff_torusTransitionDensityMultiD_lift v hM hdt).comp (contDiff_const.prodMk contDiff_id)

/-- Uniform positive lower bound `δ > 0` for `torusTransitionDensityMultiD` on the compact torus. -/
theorem exists_pos_le_torusTransitionDensityMultiD {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt)
    (τ : UnitAddCircle) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : UnitAddTorus (Fin d),
      δ ≤ torusTransitionDensityMultiD v M dt τ (x, y) := by
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α := UnitAddTorus (Fin d) × UnitAddTorus (Fin d)))
    (continuous_torusTransitionDensityMultiD v hM hdt τ).continuousOn
  exact ⟨torusTransitionDensityMultiD v M dt τ p₀,
    torusTransitionDensityMultiD_pos v hM hdt τ p₀, fun x y ↦ hp₀ (Set.mem_univ (x, y))⟩

/-- `stepKernelMultiD v M dt τ x` equals `volume.withDensity` against
`torusTransitionDensityMultiD`. -/
theorem stepKernelMultiD_eq_withDensity {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt)
    (τ : UnitAddCircle) (x : UnitAddTorus (Fin d)) :
    stepKernelMultiD v M dt τ x =
      volume.withDensity fun y ↦ ENNReal.ofReal (torusTransitionDensityMultiD v M dt τ (x, y)) := by
  let S : Matrix (Fin d) (Fin d) ℝ := dt • (M * Mᵀ)
  have hS : S.PosDef := (Matrix.posDef_mul_transpose_of_isUnit_det hM).smul hdt
  let L : Matrix (Fin d) (Fin d) ℝ := Real.sqrt dt • M
  let noiseReal : (Fin d → ℝ) → (Fin d → ℝ) := fun ξ i ↦ Real.sqrt dt * M.mulVec ξ i
  have hnoise_meas : Measurable noiseReal := measurable_pi_iff.mpr fun i ↦
    measurable_const.mul <| by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun z i ↦ (z i : UnitAddCircle)
  have hq_meas : Measurable q :=
    measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  let x' : UnitAddTorus (Fin d) := torusStepDetMultiD v dt τ x
  have hm_add : Measurable (fun u : UnitAddTorus (Fin d) ↦ u + x') :=
    measurable_id.add measurable_const
  have hfactor : (fun ξ : Fin d → ℝ ↦
        x' + fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle)) =
      (fun u : UnitAddTorus (Fin d) ↦ u + x') ∘ (q ∘ noiseReal) := by
    ext ξ i; simp [q, noiseReal, add_comm]
  rw [stepKernelMultiD_apply]
  change (stdGaussianMultiD d).map (fun ξ ↦
      x' + fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle)) = _
  rw [hfactor, ← Measure.map_map hm_add (hq_meas.comp hnoise_meas),
    ← Measure.map_map hq_meas hnoise_meas]
  have hnoise_law : (stdGaussianMultiD d).map noiseReal =
      (volume : Measure (Fin d → ℝ)).withDensity fun z ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 z)) := by
    let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have hL_cov : L * (1 : Matrix (Fin d) (Fin d) ℝ) * Lᵀ = S := by
      simp only [Matrix.mul_one, L, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq, Real.sq_sqrt hdt.le, S]
    have hmap_lp : ((stdGaussianMultiD d).map noiseReal).map eLp = multivariateGaussian 0 S := by
      rw [Measure.map_map eLp.measurable hnoise_meas]
      have hstd : (stdGaussianMultiD d).map eLp = multivariateGaussian 0 1 := by
        rw [stdGaussianMultiD_def, multivariateGaussian_zero_one]; exact map_pi_eq_stdGaussian
      have hfn : (eLp ∘ noiseReal) = (fun w ↦ L.toEuclideanLin w + 0) ∘ eLp := by
        ext ξ i
        simp only [Function.comp_apply, eLp, MeasurableEquiv.toLp_apply, add_zero,
          Matrix.toLpLin_apply, L, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, noiseReal]
      rw [hfn, ← Measure.map_map (by fun_prop) eLp.measurable, hstd,
        TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
        map_zero, zero_add, hL_cov]
    have hback := congrArg (Measure.map eLp.symm)
      (hmap_lp.trans (TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0))
    rw [Measure.map_map eLp.symm.measurable eLp.measurable, MeasurableEquiv.symm_comp_self,
      Measure.map_id, MeasurableEquiv.map_withDensity,
      (PiLp.volume_preserving_toLp (Fin d)).symm.map_eq,
      TauCeti.Probability.multivariateGaussianPDF_def] at hback
    simpa only [MeasurableEquiv.symm_symm, eLp, MeasurableEquiv.toLp_apply] using hback
  dsimp only [q]
  rw [hnoise_law, map_coe_withDensity_pi
    (f := fun z : Fin d → ℝ ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 z)))
    ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable).ennreal_ofReal]
  have hsum_dens : (fun u : UnitAddTorus (Fin d) ↦
        ∑' m : Fin d → ℤ, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S
          (WithLp.toLp 2 ((fun i ↦ (u i).out) + fun i ↦ (m i : ℝ))))) =
      fun u ↦ ENNReal.ofReal (periodizeGaussianDensity S u) := by
    ext u; rw [periodizeGaussianDensity]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S _)
      (summable_periodizedGaussianPDFReal hS _)).symm
  rw [hsum_dens, Measure.map_add_right_withDensity volume
    (fun u ↦ ENNReal.ofReal (periodizeGaussianDensity S u)) x']
  rfl

/-- `stepKernelMultiD v M dt τ` satisfies global Doeblin minorization with respect to `volume`. -/
theorem isDoeblinMinorized_stepKernelMultiD {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {dt : ℝ} (hdt : 0 < dt)
    (τ : UnitAddCircle) :
    ∃ δ : ℝ, 0 < δ ∧ IsDoeblinMinorized (stepKernelMultiD v M dt τ) δ volume := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_torusTransitionDensityMultiD v hM hdt τ
  refine ⟨δ, hδ, ?_⟩
  rw [isDoeblinMinorized_iff]
  refine ⟨hδ.le, inferInstance, fun x B hB ↦ ?_⟩
  rw [stepKernelMultiD_eq_withDensity v hM hdt τ x, withDensity_apply _ hB]
  calc ENNReal.ofReal δ * volume B
      = ∫⁻ _ in B, ENNReal.ofReal δ ∂volume := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (torusTransitionDensityMultiD v M dt τ (x, y)) ∂volume :=
        setLIntegral_mono_ae
          ((continuous_torusTransitionDensityMultiD v hM hdt τ).comp
            (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun y _ ↦ ENNReal.ofReal_le_ofReal (hle x y))

private lemma isDoeblinMinorized_comp_right {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {κ₁ : Kernel X Y} [IsMarkovKernel κ₁] {κ₂ : Kernel Y Z} {ε : ℝ} {ν : Measure Z}
    (h₂ : IsDoeblinMinorized κ₂ ε ν) : IsDoeblinMinorized (κ₂ ∘ₖ κ₁) ε ν := by
  rw [isDoeblinMinorized_iff]
  refine ⟨h₂.eps_nonneg, h₂.isProbabilityMeasure, fun x B hB ↦ ?_⟩
  rw [Kernel.comp_apply, Measure.bind_apply hB κ₂.aemeasurable]
  calc ENNReal.ofReal ε * ν B
      = ∫⁻ _, ENNReal.ofReal ε * ν B ∂κ₁ x := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, κ₂ y B ∂κ₁ x := lintegral_mono fun y ↦ h₂.le_apply y hB

/-- `periodKernelMultiD v M N τ` satisfies global Doeblin minorization with respect to `volume`. -/
theorem isDoeblinMinorized_periodKernelMultiD {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) :
    ∃ δ : ℝ, 0 < δ ∧ IsDoeblinMinorized (periodKernelMultiD v M N τ) δ volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hdt : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨δ, hδ, hD⟩ := isDoeblinMinorized_stepKernelMultiD v hM hdt
    (τ + ((m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) : UnitAddCircle))
  refine ⟨δ, hδ, ?_⟩
  rw [periodKernelMultiD_def, multiStepKernelMultiD_succ]
  exact isDoeblinMinorized_comp_right hD

/-- **Doeblin geometric mixing & uniqueness for `(772)`**: when `IsUnit M.det` and `0 < N`,
`periodKernelMultiD v M N τ` is Doeblin minorized by `(δ, volume)` for some `0 < δ ≤ 1`, admits
`volume` as its unique invariant probability measure, and converges exponentially in `tvDist`. -/
theorem periodKernelMultiD_doeblin_mixing {d : ℕ} (v : VelocityField d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      IsDoeblinMinorized (periodKernelMultiD v M N τ) δ volume ∧
      (∀ (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ] (n : ℕ),
        tvDist (((periodKernelMultiD v M N τ) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
          (1 - δ) ^ n * tvDist μ volume) ∧
      (∀ (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ],
        Tendsto (fun n : ℕ ↦
          tvDist (((periodKernelMultiD v M N τ) ^ n : Kernel _ _) ∘ₘ μ) volume) atTop (𝓝 0)) ∧
      (∀ (π : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure π],
        (periodKernelMultiD v M N τ).Invariant π → π = volume) := by
  obtain ⟨δ, hδ, hD⟩ := isDoeblinMinorized_periodKernelMultiD v hM hN τ
  have hinv := invariant_volume_periodKernelMultiD v M N τ
  exact ⟨δ, hδ, hD.eps_le_one, hD,
    fun μ _ n ↦ hD.tvDist_pow_comp_invariant_le hinv n,
    fun μ _ ↦ hD.tendsto_tvDist_pow_comp_invariant hδ hinv,
    fun π _ hπ ↦ hD.eq_of_invariant hδ hπ hinv⟩

end DensityAndMixing

end Papers.arxiv_2106_00953
