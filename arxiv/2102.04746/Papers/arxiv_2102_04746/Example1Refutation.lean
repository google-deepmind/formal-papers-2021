module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04746.Example1Interaction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.MeasureTheory.Function.Holder

/-!
# Benchmark Example 1: Exact Equation (2.3) Interaction Operator and Refutation of Assumption 3.2

This module formalizes the literal interaction operator `ex1ExactInteractionOp` of Benchmark
Example 1 (Section 7.2, eq. 2.3 with $b = 10^{-3}$ and $\alpha = -1$) on $\Omega = (0,1)^3$
of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *Modeling the
process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. It establishes non-negativity on the cone
$H_{0,+}^1((0,1)^3)$ and proves that `ex1ExactInteractionOp` violates both full-space
non-negativity on $H_0^1((0,1)^3)$ and monotonicity even on $H_{0,+}^1((0,1)^3)$.

## Main declarations

* `Papers.«arxiv-2102.04746».ex1LocalCubicOp`, `Papers.«arxiv-2102.04746».ex1L2Bilin`, and
  `Papers.«arxiv-2102.04746».ex1ExactInteractionOp`: literal Example 1 interaction operator from
  eq. (2.3) with $b = 10^{-3}$ and $\alpha = -1$, constructed via 3D Sobolev embeddings
  $H_0^1 \hookrightarrow L^6$ and $H_0^1 \hookrightarrow L^3$.
* `Papers.«arxiv-2102.04746».ex1ExactInteractionOp_apply_eq_kernel_integral` and
  `Papers.«arxiv-2102.04746».ex1ExactInteractionOp_nonneg_of_mem_H01Nonneg`: identification with
  the eq. (2.3) kernel integral and cone non-negativity on $H_{0,+}^1((0,1)^3)$.
* `Papers.«arxiv-2102.04746».not_nonneg_ex1ExactInteractionOp`,
  `Papers.«arxiv-2102.04746».not_monotone_on_H01Nonneg_ex1ExactInteractionOp`, and
  `Papers.«arxiv-2102.04746».not_exists_nonlinearAssum_ex1ExactInteractionOp`: refutation of
  Assumption 3.2 for `ex1ExactInteractionOp`.

## Source correspondence

* Section 7 (line 716), Section 7.2 (line 731), and eq. (2.3) (lines 113–115):
  `ex1LocalCubicOp`, `ex1L2Bilin`, `ex1ExactInteractionOp`,
  `ex1ExactInteractionOp_nonneg_of_mem_H01Nonneg`, and refutation theorems.

## Formalization notes

* In Section 7 (line 716) and Section 7.2 (line 731) of `arXiv:2102.04746v2`, the text asserts
  that Example 1 conforms to Assumption 3.2 (`\label{assum:analysis}`). However, eq. (2.3) with
  $b = 10^{-3}$ and $\alpha = -1$ gives $\langle \Phi_{\mathrm{ex1}}(u)v, w\rangle =
  10^{-3}\int_\Omega uvw + (\int_\Omega u)\int_\Omega vw$, which fails non-negativity on
  $H_0^1(\Omega)$ (`not_nonneg_ex1ExactInteractionOp`) and fails monotonicity even on the positive
  cone $H_{0,+}^1(\Omega)$ (`not_monotone_on_H01Nonneg_ex1ExactInteractionOp`), so no
  `NonlinearAssum` structure exists for `ex1ExactInteractionOp`
  (`not_exists_nonlinearAssum_ex1ExactInteractionOp`).
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746

open MeasureTheory Set Filter
open scoped Distributions ENNReal InnerProductSpace Topology NNReal

/-! ### Exact Example 1 operator (`b = 1e-3`, `α = -1`) and Erratum 5 counterexamples -/

private instance instIsFiniteMeasureUnitCube3DRef :
    IsFiniteMeasure (domainMeasure unitCube3D) :=
  ⟨by simp [isBounded_unitCube3D.measure_lt_top]⟩

private lemma ex1_finrank_euc3 : Module.finrank ℝ (Euc 3) = 3 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
  exact finrank_euclideanSpace_fin

private lemma ex1_sobolev_exp :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (Euc 3) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [ex1_finrank_euc3]
  change ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
  congr 1; norm_num

private instance instFactOneLeSixEx1 : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
private instance instFactOneLeThreeEx1 : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
private instance instHolderTripleSixSixThreeEx1 : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 :=
  ENNReal.HolderTriple.of_toNNReal
    ⟨by simp [ENNReal.toNNReal_ofNat]; norm_num, by simp [ENNReal.toNNReal_ofNat],
      by simp [ENNReal.toNNReal_ofNat]⟩
private instance instHolderTripleThreeSixTwoEx1 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 :=
  ENNReal.HolderTriple.of_toNNReal
    ⟨by simp [ENNReal.toNNReal_ofNat]; norm_num, by simp [ENNReal.toNNReal_ofNat],
      by simp [ENNReal.toNNReal_ofNat]⟩

private def ex1SobolevL6 : H01 3 unitCube3D →L[ℝ] Lp ℝ 6 (domainMeasure unitCube3D) :=
  (TauCeti.W1p0.sobolevEmbeddingL (mu := volume) (Omega := unitCube3D) (p := 2) (pstar := 6)
    (by decide) ex1_sobolev_exp).comp h01ToW1p0L

private lemma ex1SobolevL6_ae (u : H01 3 unitCube3D) :
    (ex1SobolevL6 u : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D] h01ValueL u := by
  rw [h01ValueL_apply]
  dsimp only [ex1SobolevL6]
  rw [ContinuousLinearMap.comp_apply, h01ToW1p0L_apply]
  exact TauCeti.W1p0.coeFn_sobolevEmbeddingL (mu := volume) (Omega := unitCube3D) (p := 2)
    (pstar := 6) (by decide) ex1_sobolev_exp u.toW1p0

private def ex1SobolevL3 : H01 3 unitCube3D →L[ℝ] Lp ℝ 3 (domainMeasure unitCube3D) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure unitCube3D) 6 6 3
    (MeasureTheory.Lp.const 6 (domainMeasure unitCube3D) (1 : ℝ))).comp ex1SobolevL6

private lemma ex1SobolevL3_ae (u : H01 3 unitCube3D) :
    (ex1SobolevL3 u : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D] h01ValueL u := by
  let c1 : Lp ℝ 6 (domainMeasure unitCube3D) :=
    MeasureTheory.Lp.const 6 (domainMeasure unitCube3D) (1 : ℝ)
  have hmul : ex1SobolevL3 u = (ContinuousLinearMap.mul ℝ ℝ).holder 3 c1 (ex1SobolevL6 u) := rfl
  rw [hmul]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (μ := domainMeasure unitCube3D)
      (r := 3) c1 (ex1SobolevL6 u),
    MeasureTheory.Lp.coeFn_const 6 (domainMeasure unitCube3D) (1 : ℝ),
    ex1SobolevL6_ae u] with x hx1 hconst h6
  rw [hx1]
  change c1 x * ex1SobolevL6 u x = h01ValueL u x
  rw [hconst, Function.const_apply, one_mul, h6]

private def ex1L2ToHMinus1 : L2Scalar 3 unitCube3D →L[ℝ] HMinus1 3 unitCube3D :=
  (ContinuousLinearMap.precomp ℝ (h01ValueL (d := 3) (Ω := unitCube3D))).comp
    (innerSL ℝ : L2Scalar 3 unitCube3D →L[ℝ] L2Scalar 3 unitCube3D →L[ℝ] ℝ)

private lemma inner_l2Scalar_eq_integral (f g : L2Scalar 3 unitCube3D) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂(domainMeasure unitCube3D) := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Local $L^2(\Omega)$ multiplication pairing $(u, v, w) \mapsto \int_\Omega u v w\,\mathrm{d}x$
realized as a continuous bilinear operator
$H_0^1((0,1)^3) \toL[\mathbb{R}] (H_0^1((0,1)^3) \toL[\mathbb{R}] H^{-1}((0,1)^3))$ via the 3D
Sobolev embeddings $H_0^1 \hookrightarrow L^6$ and $H_0^1 \hookrightarrow L^3$. -/
def ex1LocalCubicOp :
    H01 3 unitCube3D →L[ℝ] H01 3 unitCube3D →L[ℝ] HMinus1 3 unitCube3D :=
  let mul36 : H01 3 unitCube3D →L[ℝ]
      Lp ℝ 6 (domainMeasure unitCube3D) →L[ℝ] L2Scalar 3 unitCube3D :=
    ((ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure unitCube3D) 3 6 2).comp ex1SobolevL3
  (ContinuousLinearMap.postcomp (H01 3 unitCube3D) ex1L2ToHMinus1).comp
    ((ContinuousLinearMap.precomp (L2Scalar 3 unitCube3D) ex1SobolevL6).comp mul36)

private lemma ex1HolderMul_ae (u v : H01 3 unitCube3D) :
    (((ContinuousLinearMap.mul ℝ ℝ).holder 2 (ex1SobolevL3 u) (ex1SobolevL6 v) :
        L2Scalar 3 unitCube3D) : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D]
      fun x => h01ValueL u x * h01ValueL v x := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (μ := domainMeasure unitCube3D)
      (r := 2) (ex1SobolevL3 u) (ex1SobolevL6 v),
    ex1SobolevL3_ae u, ex1SobolevL6_ae v] with x hp hu hv
  exact hp.trans (congrArg₂ (· * ·) hu hv)

private lemma ex1LocalCubicOp_eq_inner (u v w : H01 3 unitCube3D) :
    ex1LocalCubicOp u v w =
      ⟪(ContinuousLinearMap.mul ℝ ℝ).holder 2 (ex1SobolevL3 u) (ex1SobolevL6 v),
        h01ValueL w⟫_ℝ := rfl

/-- Integrability of the pointwise product $u v w$ on $\Omega = (0,1)^3$ for $u, v, w \in
H_0^1((0,1)^3)$. -/
theorem integrable_mul_mul_unitCube3D (u v w : H01 3 unitCube3D) :
    Integrable (fun x => h01ValueL u x * h01ValueL v x * h01ValueL w x)
      (domainMeasure unitCube3D) := by
  refine (L2.integrable_inner (𝕜 := ℝ)
    ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (ex1SobolevL3 u) (ex1SobolevL6 v))
    (h01ValueL w)).congr ?_
  filter_upwards [ex1HolderMul_ae u v] with x hx
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
  exact congrArg (· * h01ValueL w x) hx

/-- Integral evaluation of `ex1LocalCubicOp` on $u, v, w \in H_0^1((0,1)^3)$. -/
@[simp, grind =] theorem ex1LocalCubicOp_apply (u v w : H01 3 unitCube3D) :
    ex1LocalCubicOp u v w =
      ∫ x, h01ValueL u x * h01ValueL v x * h01ValueL w x ∂(domainMeasure unitCube3D) := by
  rw [ex1LocalCubicOp_eq_inner, inner_l2Scalar_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ex1HolderMul_ae u v] with x hx
  exact congrArg (· * h01ValueL w x) hx

/-- Continuous $L^2(\Omega)$ bilinear pairing $(v, w) \mapsto \int_\Omega v w\,\mathrm{d}x$ on
$\Omega = (0,1)^3$. -/
def ex1L2Bilin : H01 3 unitCube3D →L[ℝ] HMinus1 3 unitCube3D :=
  ex1L2ToHMinus1.comp h01ValueL

/-- Integral evaluation of `ex1L2Bilin`. -/
@[simp, grind =] theorem ex1L2Bilin_apply (v w : H01 3 unitCube3D) :
    ex1L2Bilin v w = ∫ x, h01ValueL v x * h01ValueL w x ∂(domainMeasure unitCube3D) :=
  inner_l2Scalar_eq_integral (h01ValueL v) (h01ValueL w)

/-- Exact interaction operator $\Phi_{\mathrm{ex1}}$ of Example 1 from eq. (2.3) with
$b = 10^{-3}$ and $\alpha = -1$:
$\langle \Phi_{\mathrm{ex1}}(u) v, w \rangle = 10^{-3} \int_\Omega u v w\,\mathrm{d}x +
(\int_\Omega u\,\mathrm{d}y) \int_\Omega v w\,\mathrm{d}x$. -/
def ex1ExactInteractionOp (u : H01 3 unitCube3D) :
    H01 3 unitCube3D →L[ℝ] HMinus1 3 unitCube3D :=
  (1e-3 : ℝ) • ex1LocalCubicOp u + ex1MeanFunctional u • ex1L2Bilin

private lemma ex1ExactInteractionOp_clm_eq (u v w : H01 3 unitCube3D) :
    ex1ExactInteractionOp u v w =
      (1e-3 : ℝ) * ex1LocalCubicOp u v w + ex1MeanFunctional u * ex1L2Bilin v w := by
  dsimp only [ex1ExactInteractionOp]; simp only [add_apply, smul_apply, smul_eq_mul]

/-- Integral evaluation of `ex1ExactInteractionOp`. -/
@[simp, grind =] theorem ex1ExactInteractionOp_apply (u v w : H01 3 unitCube3D) :
    ex1ExactInteractionOp u v w =
      1e-3 * ∫ x, h01ValueL u x * h01ValueL v x * h01ValueL w x ∂(domainMeasure unitCube3D) +
        ex1MeanFunctional u * ∫ x, h01ValueL v x * h01ValueL w x ∂(domainMeasure unitCube3D) :=
  (ex1ExactInteractionOp_clm_eq u v w).trans
    (congrArg₂ HAdd.hAdd
      (congrArg ((1e-3 : ℝ) * ·) (ex1LocalCubicOp_apply u v w))
      (congrArg (ex1MeanFunctional u * ·) (ex1L2Bilin_apply v w)))

/-- At zero density $u = 0$, `ex1ExactInteractionOp` vanishes. -/
@[simp, grind =] theorem ex1ExactInteractionOp_zero : ex1ExactInteractionOp 0 = 0 := by
  dsimp only [ex1ExactInteractionOp]
  simp only [map_zero, smul_zero, zero_smul, add_zero]

private lemma ex1_kernel_pt_alg (a b u0 v0 w0 m : ℝ) (ha : a = (1e-3 : ℝ)) (hb : -b = m) :
    (a * u0 - b) * (v0 * w0) = (1e-3 : ℝ) * (u0 * v0 * w0) + m * (v0 * w0) := by
  subst ha; rw [sub_eq_add_neg, hb]; ring

private lemma ex1_kernel_integral_helper {t : ℝ} {uf vf wf : Euc 3 → ℝ} {m : ℝ}
    (hm : ∫ y, uf y ∂(domainMeasure unitCube3D) = m)
    (huvw : Integrable (fun x => uf x * vf x * wf x) (domainMeasure unitCube3D))
    (hvw : Integrable (fun x => vf x * wf x) (domainMeasure unitCube3D)) :
    (1e-3 : ℝ) * ∫ x, uf x * vf x * wf x ∂(domainMeasure unitCube3D) +
        m * ∫ x, vf x * wf x ∂(domainMeasure unitCube3D) =
      ∫ x, (ex1LimitationB x t * uf x -
          ∫ y, ex1InteractionAlpha x y t * uf y ∂(domainMeasure unitCube3D)) *
        (vf x * wf x) ∂(domainMeasure unitCube3D) := by
  have hinner : ∀ x : Euc 3,
      -∫ y, ex1InteractionAlpha x y t * uf y ∂(domainMeasure unitCube3D) = m := fun x => by
    calc -∫ y, ex1InteractionAlpha x y t * uf y ∂(domainMeasure unitCube3D)
        = -∫ y, (-1 : ℝ) * uf y ∂(domainMeasure unitCube3D) := by
          simp only [ex1InteractionAlpha_apply]
      _ = -((-1 : ℝ) * ∫ y, uf y ∂(domainMeasure unitCube3D)) := by rw [integral_const_mul]
      _ = m := by rw [hm]; ring
  have hcongr :
      (fun x => (ex1LimitationB x t * uf x -
          ∫ y, ex1InteractionAlpha x y t * uf y ∂(domainMeasure unitCube3D)) *
        (vf x * wf x)) =
      fun x => (1e-3 : ℝ) * (uf x * vf x * wf x) + m * (vf x * wf x) := by
    ext x; exact ex1_kernel_pt_alg _ _ _ _ _ _ (ex1LimitationB_apply x t) (hinner x)
  rw [hcongr, integral_add (huvw.const_mul _) (hvw.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Identification of `ex1ExactInteractionOp` with the weak bilinearized PLM interaction integral
of eq. (2.3) for Example 1's coefficients `ex1LimitationB` ($b = 10^{-3}$) and
`ex1InteractionAlpha` ($\alpha = -1$). -/
theorem ex1ExactInteractionOp_apply_eq_kernel_integral (t : ℝ) (u v w : H01 3 unitCube3D) :
    ex1ExactInteractionOp u v w =
      ∫ x, (ex1LimitationB x t * h01ValueL u x -
          ∫ y, ex1InteractionAlpha x y t * h01ValueL u y ∂(domainMeasure unitCube3D)) *
        (h01ValueL v x * h01ValueL w x) ∂(domainMeasure unitCube3D) := by
  have hint_vw :
      Integrable (fun x => h01ValueL v x * h01ValueL w x) (domainMeasure unitCube3D) :=
    (L2.integrable_inner (𝕜 := ℝ) (h01ValueL v) (h01ValueL w)).congr
      (Eventually.of_forall fun x => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  exact (ex1ExactInteractionOp_apply u v w).trans
    (ex1_kernel_integral_helper (ex1MeanFunctional_apply u).symm
      (integrable_mul_mul_unitCube3D u v w) hint_vw)

/-- Non-negativity of `ex1ExactInteractionOp` on the positive cone $H_{0,+}^1((0,1)^3)$. -/
theorem ex1ExactInteractionOp_nonneg_of_mem_H01Nonneg {u : H01 3 unitCube3D}
    (hu : u ∈ H01Nonneg 3 unitCube3D) (v : H01 3 unitCube3D) :
    0 ≤ ex1ExactInteractionOp u v v := by
  rw [ex1ExactInteractionOp_apply]
  have hmean := ex1MeanFunctional_nonneg_of_mem_H01Nonneg hu
  have h1 : 0 ≤ ∫ x, h01ValueL u x * h01ValueL v x * h01ValueL v x ∂(domainMeasure unitCube3D) :=
    integral_nonneg_of_ae ((mem_H01Nonneg_iff.mp hu).mono fun x hx => by
      dsimp only; rw [mul_assoc]; exact mul_nonneg hx (mul_self_nonneg _))
  have h2 : 0 ≤ ∫ x, h01ValueL v x * h01ValueL v x ∂(domainMeasure unitCube3D) :=
    integral_nonneg fun x => mul_self_nonneg _
  positivity

/-- Failure of non-negativity of `ex1ExactInteractionOp` on the full Hilbert space
$H_0^1((0,1)^3)$ (erratum relative to Assumption 3.2 at lines 716 and 731 when $X_k$ is $H_0^1$). -/
theorem not_nonneg_ex1ExactInteractionOp :
    ¬ ∀ u v : H01 3 unitCube3D, 0 ≤ ex1ExactInteractionOp u v v := by
  intro hnn
  obtain ⟨u₀, hu₀_cone, _, hu₀_val_pos, hu₀_mean, _⟩ := exists_ex1_positive_initial_witness
  have hval := hnn (-u₀) u₀
  have hcubic :
      0 ≤ ∫ x, h01ValueL u₀ x * h01ValueL u₀ x * h01ValueL u₀ x ∂(domainMeasure unitCube3D) :=
    integral_nonneg_of_ae ((mem_H01Nonneg_iff.mp hu₀_cone).mono fun x hx => by
      dsimp only; rw [mul_assoc]; exact mul_nonneg hx (mul_self_nonneg _))
  have hneg_cubic :
      ∫ x, h01ValueL (-u₀) x * h01ValueL u₀ x * h01ValueL u₀ x ∂(domainMeasure unitCube3D) =
        -∫ x, h01ValueL u₀ x * h01ValueL u₀ x * h01ValueL u₀ x ∂(domainMeasure unitCube3D) := by
    refine (integral_congr_ae ?_).trans (integral_neg _)
    filter_upwards [Lp.coeFn_neg (h01ValueL u₀)] with x hneg
    have hpt : h01ValueL (-u₀) x = -h01ValueL u₀ x :=
      (congrArg (fun q : L2Scalar 3 unitCube3D => q x) (map_neg h01ValueL u₀)).trans hneg
    rw [hpt]; ring
  have hmean_neg : ex1MeanFunctional (-u₀) = -ex1InitialState.abundance :=
    (map_neg ex1MeanFunctional u₀).trans (congrArg Neg.neg hu₀_mean)
  have hl2 : ∫ x, h01ValueL u₀ x * h01ValueL u₀ x ∂(domainMeasure unitCube3D) =
      ‖h01ValueL u₀‖ ^ 2 :=
    (inner_l2Scalar_eq_integral (h01ValueL u₀) (h01ValueL u₀)).symm.trans
      (real_inner_self_eq_norm_sq (h01ValueL u₀))
  have hval_eq := (ex1ExactInteractionOp_apply (-u₀) u₀ u₀).trans
    (congrArg₂ HAdd.hAdd (congrArg (1e-3 * ·) hneg_cubic) (congrArg₂ HMul.hMul hmean_neg hl2))
  have hval_le : 0 ≤ 1e-3 *
      (-∫ x, h01ValueL u₀ x * h01ValueL u₀ x * h01ValueL u₀ x ∂(domainMeasure unitCube3D)) +
        (-ex1InitialState.abundance) * ‖h01ValueL u₀‖ ^ 2 := hval_eq ▸ hval
  have hl2_pos : 0 < ‖h01ValueL u₀‖ ^ 2 := sq_pos_of_pos hu₀_val_pos
  have hab : ex1InitialState.abundance = 1 / 5 := ex1InitialState_abundance
  have hterm1 :
      (1e-3 : ℝ) *
          (-∫ x, h01ValueL u₀ x * h01ValueL u₀ x * h01ValueL u₀ x ∂(domainMeasure unitCube3D)) ≤
        0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hcubic)
  have hterm2 : (-ex1InitialState.abundance) * ‖h01ValueL u₀‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by rw [hab]; norm_num) hl2_pos
  exact not_le_of_gt (add_lt_of_le_of_neg hterm1 hterm2) hval_le

private def testFuncToH01 (φ : 𝓓(unitCube3D, ℝ)) : H01 3 unitCube3D :=
  h01OfTestFunction φ

private lemma testFuncToH01_ae (φ : 𝓓(unitCube3D, ℝ)) :
    ∀ᵐ x ∂domainMeasure unitCube3D, h01ValueL (testFuncToH01 φ) x = (φ : Euc 3 → ℝ) x :=
  h01ValueL_h01OfTestFunction_ae φ

private lemma volume_real_ball_euc3 (c : Euc 3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = r ^ 3 * (Real.pi * 4 / 3) := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

private lemma integral_ge_ball_of_eq_one {F : Euc 3 → ℝ} {c : Euc 3} {r : ℝ}
    (hr : 0 ≤ r) (hcont : Continuous F) (hcomp : HasCompactSupport F)
    (hnn : ∀ x, 0 ≤ F x) (hsub : Metric.ball c r ⊆ (unitCube3D : Set (Euc 3)))
    (hone : ∀ x ∈ Metric.ball c r, F x = 1) :
    r ^ 3 * (Real.pi * 4 / 3) ≤ ∫ x, F x ∂(domainMeasure unitCube3D) := by
  have hint : IntegrableOn F (unitCube3D : Set (Euc 3)) volume :=
    (hcont.integrable_of_hasCompactSupport hcomp).integrableOn
  have hmono := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Eventually.of_forall hnn) hint
  have hcongr : ∫ x in Metric.ball c r, F x ∂volume = ∫ _ in Metric.ball c r, (1 : ℝ) ∂volume :=
    setIntegral_congr_fun measurableSet_ball fun x hx => hone x hx
  rwa [hcongr, setIntegral_one_eq_measureReal, volume_real_ball_euc3 c hr] at hmono

private lemma integral_sq_ge_ball_of_eq_one {b : Euc 3 → ℝ} {c : Euc 3} {r : ℝ}
    (hr : 0 ≤ r) (hcont : Continuous b) (hcomp : HasCompactSupport b)
    (hsub : Metric.ball c r ⊆ (unitCube3D : Set (Euc 3)))
    (hone : ∀ x ∈ Metric.ball c r, b x = 1) :
    r ^ 3 * (Real.pi * 4 / 3) ≤ ∫ x, b x * b x ∂(domainMeasure unitCube3D) :=
  integral_ge_ball_of_eq_one hr (hcont.mul hcont) hcomp.mul_left
    (fun _ => mul_self_nonneg _) hsub fun x hx => by simp [hone x hx]

private lemma integral_le_ball_of_le_one {F : Euc 3 → ℝ} {c : Euc 3} {r : ℝ}
    (hr : 0 ≤ r) (hcont : Continuous F) (hcomp : HasCompactSupport F)
    (hle : ∀ x, F x ≤ 1) (hsub : tsupport F ⊆ (unitCube3D : Set (Euc 3)))
    (hzero : ∀ x ∉ Metric.ball c r, F x = 0) :
    ∫ x, F x ∂(domainMeasure unitCube3D) ≤ r ^ 3 * (Real.pi * 4 / 3) := by
  have hu : ∫ x, F x ∂(domainMeasure unitCube3D) = ∫ x, F x ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)
  rw [hu, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hfi : IntegrableOn F (Metric.ball c r) volume :=
    (hcont.integrable_of_hasCompactSupport hcomp).integrableOn
  have h1i : IntegrableOn (fun _ : Euc 3 => (1 : ℝ)) (Metric.ball c r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hmono := setIntegral_mono_on hfi h1i measurableSet_ball fun x _ => hle x
  rwa [setIntegral_one_eq_measureReal, volume_real_ball_euc3 c hr] at hmono

private lemma integral_mul_le_of_le_one {b : Euc 3 → ℝ} (hb_cont : Continuous b)
    (hb_comp : HasCompactSupport b) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) :
    ∫ x, b x * b x ∂(domainMeasure unitCube3D) ≤ ∫ x, b x ∂(domainMeasure unitCube3D) :=
  integral_mono ((hb_cont.mul hb_cont).integrable_of_hasCompactSupport hb_comp.mul_left).restrict
    (hb_cont.integrable_of_hasCompactSupport hb_comp).restrict
    fun x => by nlinarith [hb0 x, hb1 x]

private lemma integral_cube_le_sq_of_le_one {b : Euc 3 → ℝ} (hb_cont : Continuous b)
    (hb_comp : HasCompactSupport b) (hb1 : ∀ x, b x ≤ 1) :
    ∫ x, b x * b x * b x ∂(domainMeasure unitCube3D) ≤
      ∫ x, b x * b x ∂(domainMeasure unitCube3D) :=
  integral_mono
    (((hb_cont.mul hb_cont).mul hb_cont).integrable_of_hasCompactSupport
      hb_comp.mul_left.mul_right).restrict
    ((hb_cont.mul hb_cont).integrable_of_hasCompactSupport hb_comp.mul_left).restrict
    fun x => by nlinarith [sq_nonneg (b x), hb1 x]

private lemma closedBall_subset_unitCube3D_of_bounds {c : Euc 3} {r : ℝ}
    (hlo : ∀ i : Fin 3, 0 < c i - r) (hhi : ∀ i : Fin 3, c i + r < 1) :
    Metric.closedBall c r ⊆ (unitCube3D : Set (Euc 3)) := by
  intro x hx
  rw [SetLike.mem_coe, mem_unitCube3D_iff]
  intro i
  have hdist : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hcoord : |x i - c i| ≤ r := by
    have h := PiLp.norm_apply_le (x - c) i
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using h.trans hdist
  obtain ⟨hl, hu⟩ := abs_sub_le_iff.mp hcoord
  exact ⟨by linarith [hlo i], by linarith [hhi i]⟩

private lemma ex1_pi_vol_upper : (1 / 100 : ℝ) ^ 3 * (Real.pi * 4 / 3) ≤ 6e-6 := by
  nlinarith [Real.pi_lt_four]

private lemma ex1_pi_vol_lower : (17 / 100 : ℝ) < (7 / 20 : ℝ) ^ 3 * (Real.pi * 4 / 3) := by
  nlinarith [Real.pi_gt_three]

private lemma ex1_disjoint_bumps_ineq {v Vf Qf Cf Vg Qg : ℝ}
    (hv_pos : 0 < v) (hv_le : v ≤ 6e-6)
    (hVf_pos : 0 < Vf) (hQf_pos : 0 < Qf) (hVg_pos : 0 < Vg) (hQg_pos : 0 < Qg)
    (hQf_ge : v ≤ Qf) (hVf_le : Vf ≤ 8 * v) (hCf_le_Qf : Cf ≤ Qf)
    (hVg_ge : (17 / 100 : ℝ) < Vg) (hQg_le_Vg : Qg ≤ Vg) :
    8 * ((1e-3 : ℝ) * Cf + Vf * Qf) * Vf * Qg < Vg ^ 2 * Qf ^ 2 := by
  have h1 : (1e-3 : ℝ) * Cf + Vf * Qf ≤ (1e-3 + 8 * v) * Qf := by
    have h1a := mul_le_mul_of_nonneg_left hCf_le_Qf (by norm_num : (0 : ℝ) ≤ 1e-3)
    have h1b := mul_le_mul_of_nonneg_right hVf_le hQf_pos.le
    linarith
  have h2 :
      8 * ((1e-3 : ℝ) * Cf + Vf * Qf) * Vf * Qg ≤
        64 * (1e-3 + 8 * v) * v * Qf * Vg := by
    calc 8 * ((1e-3 : ℝ) * Cf + Vf * Qf) * Vf * Qg
        ≤ 8 * ((1e-3 + 8 * v) * Qf) * (8 * v) * Qg := by
          refine mul_le_mul ?_ le_rfl hQg_pos.le (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hVf_le hVf_pos.le
            (by positivity)
      _ = 64 * (1e-3 + 8 * v) * v * Qf * Qg := by ring
      _ ≤ 64 * (1e-3 + 8 * v) * v * Qf * Vg :=
          mul_le_mul_of_nonneg_left hQg_le_Vg (by positivity)
  have h3 : 64 * (1e-3 + 8 * v) < Vg := by linarith
  have h4 : 64 * (1e-3 + 8 * v) * v < Vg * Qf :=
    (mul_lt_mul_of_pos_right h3 hv_pos).trans_le (mul_le_mul_of_nonneg_left hQf_ge hVg_pos.le)
  have h5 := mul_lt_mul_of_pos_right h4 (mul_pos hQf_pos hVg_pos)
  nlinarith [show 64 * (1e-3 + 8 * v) * v * Qf * Vg =
      (64 * (1e-3 + 8 * v) * v) * (Qf * Vg) by ring,
    show Vg ^ 2 * Qf ^ 2 = (Vg * Qf) * (Qf * Vg) by ring]

private lemma ex1_disjoint_bumps_witness :
    ∃ f g : H01 3 unitCube3D,
      f ∈ H01Nonneg 3 unitCube3D ∧
      g ∈ H01Nonneg 3 unitCube3D ∧
      0 < ex1MeanFunctional f ∧
      0 < ex1L2Bilin f f ∧
      0 < ex1MeanFunctional g ∧
      0 < ex1L2Bilin g g ∧
      (∀ᵐ x ∂domainMeasure unitCube3D, h01ValueL f x * h01ValueL g x = 0) ∧
      8 * ((1e-3 : ℝ) * ex1LocalCubicOp f f f + ex1MeanFunctional f * ex1L2Bilin f f) *
          ex1MeanFunctional f * ex1L2Bilin g g <
        ex1MeanFunctional g ^ 2 * ex1L2Bilin f f ^ 2 := by
  let cf : Euc 3 := !₂[1 / 20, 1 / 20, 1 / 20]
  let cg : Euc 3 := !₂[11 / 20, 11 / 20, 11 / 20]
  let bf : ContDiffBump cf := ⟨1 / 100, 1 / 50, by norm_num, by norm_num⟩
  let bg : ContDiffBump cg := ⟨7 / 20, 2 / 5, by norm_num, by norm_num⟩
  have hf_sub : Metric.closedBall cf bf.rOut ⊆ (unitCube3D : Set (Euc 3)) :=
    closedBall_subset_unitCube3D_of_bounds
      (fun i => by fin_cases i <;> simp [cf, bf] <;> norm_num)
      (fun i => by fin_cases i <;> simp [cf, bf] <;> norm_num)
  have hg_sub : Metric.closedBall cg bg.rOut ⊆ (unitCube3D : Set (Euc 3)) :=
    closedBall_subset_unitCube3D_of_bounds
      (fun i => by fin_cases i <;> simp [cg, bg] <;> norm_num)
      (fun i => by fin_cases i <;> simp [cg, bg] <;> norm_num)
  let φf : 𝓓(unitCube3D, ℝ) :=
    ⟨bf, bf.contDiff, bf.hasCompactSupport, bf.tsupport_eq.subset.trans hf_sub⟩
  let φg : 𝓓(unitCube3D, ℝ) :=
    ⟨bg, bg.contDiff, bg.hasCompactSupport, bg.tsupport_eq.subset.trans hg_sub⟩
  let f : H01 3 unitCube3D := testFuncToH01 φf
  let g : H01 3 unitCube3D := testFuncToH01 φg
  have hf_cone : f ∈ H01Nonneg 3 unitCube3D :=
    mem_H01Nonneg_iff.mpr ((testFuncToH01_ae φf).mono fun _ h => h.symm ▸ bf.nonneg)
  have hg_cone : g ∈ H01Nonneg 3 unitCube3D :=
    mem_H01Nonneg_iff.mpr ((testFuncToH01_ae φg).mono fun _ h => h.symm ▸ bg.nonneg)
  have hdisj : ∀ x : Euc 3, bf x * bg x = 0 := by
    intro x
    by_cases hfx : x ∈ Metric.ball cf bf.rOut
    · have hgx : x ∉ Metric.ball cg bg.rOut := by
        intro hmem
        have h0f : |x 0 - cf 0| ≤ bf.rOut := by
          have := (PiLp.norm_apply_le (x - cf) 0).trans (mem_ball_iff_norm.mp hfx).le
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using this
        have h0g : |x 0 - cg 0| ≤ bg.rOut := by
          have := (PiLp.norm_apply_le (x - cg) 0).trans (mem_ball_iff_norm.mp hmem).le
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using this
        have hup : x 0 ≤ 7 / 100 := by
          have := (abs_sub_le_iff.mp h0f).1; simp [cf, bf] at this; linarith
        have hlo : 3 / 20 ≤ x 0 := by
          have := (abs_sub_le_iff.mp h0g).2; simp [cg, bg] at this; linarith
        linarith
      rw [show bg x = 0 by rwa [← Function.notMem_support, bg.support_eq], mul_zero]
    · rw [show bf x = 0 by rwa [← Function.notMem_support, bf.support_eq], zero_mul]
  have hfg_ae : ∀ᵐ x ∂domainMeasure unitCube3D, h01ValueL f x * h01ValueL g x = 0 :=
    ((testFuncToH01_ae φf).and (testFuncToH01_ae φg)).mono fun x ⟨hfx, hgx⟩ => by
      rw [hfx, hgx]; exact hdisj x
  have hf_mean_eq : ex1MeanFunctional f = ∫ x, bf x ∂(domainMeasure unitCube3D) :=
    (ex1MeanFunctional_apply f).trans (integral_congr_ae (testFuncToH01_ae φf))
  have hf_l2_eq : ex1L2Bilin f f = ∫ x, bf x * bf x ∂(domainMeasure unitCube3D) :=
    (ex1L2Bilin_apply f f).trans (integral_congr_ae ((testFuncToH01_ae φf).mono fun _ h =>
      congrArg₂ (· * ·) h h))
  have hf_cub_eq : ex1LocalCubicOp f f f = ∫ x, bf x * bf x * bf x ∂(domainMeasure unitCube3D) :=
    (ex1LocalCubicOp_apply f f f).trans (integral_congr_ae ((testFuncToH01_ae φf).mono fun _ h =>
      congrArg₂ (· * ·) (congrArg₂ (· * ·) h h) h))
  have hg_mean_eq : ex1MeanFunctional g = ∫ x, bg x ∂(domainMeasure unitCube3D) :=
    (ex1MeanFunctional_apply g).trans (integral_congr_ae (testFuncToH01_ae φg))
  have hg_l2_eq : ex1L2Bilin g g = ∫ x, bg x * bg x ∂(domainMeasure unitCube3D) :=
    (ex1L2Bilin_apply g g).trans (integral_congr_ae ((testFuncToH01_ae φg).mono fun _ h =>
      congrArg₂ (· * ·) h h))
  let v : ℝ := (1 / 100 : ℝ) ^ 3 * (Real.pi * 4 / 3)
  have hv_pos : 0 < v := by positivity [Real.pi_pos]
  have hf_in_sub : Metric.ball cf (1 / 100) ⊆ (unitCube3D : Set (Euc 3)) :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans hf_sub)
  have hg_in_sub : Metric.ball cg (7 / 20) ⊆ (unitCube3D : Set (Euc 3)) :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans hg_sub)
  have hQf_ge : v ≤ ex1L2Bilin f f := by
    rw [hf_l2_eq]
    exact integral_sq_ge_ball_of_eq_one (by norm_num) bf.continuous bf.hasCompactSupport
      hf_in_sub fun x hx => bf.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hVf_le : ex1MeanFunctional f ≤ 8 * v := by
    rw [hf_mean_eq]
    have hle := integral_le_ball_of_le_one (c := cf) (r := 1 / 50) (by norm_num)
      bf.continuous bf.hasCompactSupport (fun _ => bf.le_one)
      (bf.tsupport_eq.subset.trans hf_sub)
      fun x hx => by rwa [← Function.notMem_support, bf.support_eq]
    exact hle.trans_eq (by dsimp only [v]; ring)
  have hCf_le_Qf : ex1LocalCubicOp f f f ≤ ex1L2Bilin f f := by
    rw [hf_cub_eq, hf_l2_eq]
    exact integral_cube_le_sq_of_le_one bf.continuous bf.hasCompactSupport (fun _ => bf.le_one)
  have hVg_ge : (17 / 100 : ℝ) < ex1MeanFunctional g := by
    rw [hg_mean_eq]
    have h1 := integral_ge_ball_of_eq_one (by norm_num) bg.continuous
      bg.hasCompactSupport (fun _ => bg.nonneg) hg_in_sub fun x hx =>
        bg.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    exact ex1_pi_vol_lower.trans_le h1
  have hQg_le_Vg : ex1L2Bilin g g ≤ ex1MeanFunctional g := by
    rw [hg_l2_eq, hg_mean_eq]
    exact integral_mul_le_of_le_one bg.continuous bg.hasCompactSupport
      (fun _ => bg.nonneg) (fun _ => bg.le_one)
  have hQf_le_Vf : ex1L2Bilin f f ≤ ex1MeanFunctional f := by
    rw [hf_l2_eq, hf_mean_eq]
    exact integral_mul_le_of_le_one bf.continuous bf.hasCompactSupport
      (fun _ => bf.nonneg) (fun _ => bf.le_one)
  have hQf_pos : 0 < ex1L2Bilin f f := lt_of_lt_of_le hv_pos hQf_ge
  have hVf_pos : 0 < ex1MeanFunctional f := lt_of_lt_of_le hQf_pos hQf_le_Vf
  have hVg_pos : 0 < ex1MeanFunctional g := lt_trans (by norm_num) hVg_ge
  have hQg_pos : 0 < ex1L2Bilin g g := by
    rw [hg_l2_eq]
    have h1 := integral_sq_ge_ball_of_eq_one (by norm_num) bg.continuous bg.hasCompactSupport
      hg_in_sub fun x hx => bg.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    exact lt_of_lt_of_le (by positivity [Real.pi_pos]) h1
  exact ⟨f, g, hf_cone, hg_cone, hVf_pos, hQf_pos, hVg_pos, hQg_pos, hfg_ae,
    ex1_disjoint_bumps_ineq hv_pos ex1_pi_vol_upper hVf_pos hQf_pos hVg_pos hQg_pos
      hQf_ge hVf_le hCf_le_Qf hVg_ge hQg_le_Vg⟩

private lemma ex1ExactInteractionOp_vanish_of_disjoint {f g : H01 3 unitCube3D}
    (hfg : ∀ᵐ x ∂domainMeasure unitCube3D, h01ValueL f x * h01ValueL g x = 0) :
    ex1L2Bilin f g = 0 ∧ ex1L2Bilin g f = 0 ∧
    ex1LocalCubicOp f f g = 0 ∧ ex1LocalCubicOp f g f = 0 ∧ ex1LocalCubicOp f g g = 0 ∧
    ex1LocalCubicOp g f f = 0 ∧ ex1LocalCubicOp g f g = 0 ∧ ex1LocalCubicOp g g f = 0 := by
  have hiz : ∀ {F : Euc 3 → ℝ},
      (∀ᵐ x ∂domainMeasure unitCube3D, F x = 0) →
        ∫ x, F x ∂(domainMeasure unitCube3D) = 0 := fun hf =>
    (integral_congr_ae hf).trans (by simp)
  refine ⟨(ex1L2Bilin_apply f g).trans (hiz hfg),
    (ex1L2Bilin_apply g f).trans (hiz (hfg.mono fun x hx => (mul_comm _ _).trans hx)),
    (ex1LocalCubicOp_apply f f g).trans (hiz (hfg.mono fun x hx => by
      rw [mul_assoc, hx, mul_zero])),
    (ex1LocalCubicOp_apply f g f).trans (hiz (hfg.mono fun x hx => by rw [hx, zero_mul])),
    (ex1LocalCubicOp_apply f g g).trans (hiz (hfg.mono fun x hx => by rw [hx, zero_mul])),
    (ex1LocalCubicOp_apply g f f).trans (hiz (hfg.mono fun x hx => by
      rw [mul_comm (h01ValueL g x) (h01ValueL f x), hx, zero_mul])),
    (ex1LocalCubicOp_apply g f g).trans (hiz (hfg.mono fun x hx => by
      rw [mul_comm (h01ValueL g x) (h01ValueL f x), hx, zero_mul])),
    (ex1LocalCubicOp_apply g g f).trans (hiz (hfg.mono fun x hx => by
      rw [mul_assoc, mul_comm (h01ValueL g x) (h01ValueL f x), hx, mul_zero]))⟩

private lemma rankTwo_combo_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E →L[ℝ] StrongDual ℝ E) (B : E →L[ℝ] StrongDual ℝ E) (M : E →L[ℝ] ℝ)
    {f g : E} (h2fg : B f g = 0) (h2gf : B g f = 0)
    (h3ffg : T f f g = 0) (h3fgf : T f g f = 0) (h3fgg : T f g g = 0)
    (h3gff : T g f f = 0) (h3gfg : T g f g = 0) (h3ggf : T g g f = 0) (s ρ : ℝ) :
    let Φ : E → E →L[ℝ] StrongDual ℝ E := fun u => (1e-3 : ℝ) • T u + M u • B
    (Φ f f - Φ ((1 - s) • f + ρ • g) ((1 - s) • f + ρ • g)) (f - ((1 - s) • f + ρ • g)) =
      ((1e-3 : ℝ) * s * T f f f + s * M f * B f f) -
        ((1e-3 : ℝ) * (s * (1 - s) ^ 2 * T f f f - ρ ^ 3 * T g g g) +
          ((1 - s) * M f + ρ * M g) * (s * (1 - s) * B f f - ρ ^ 2 * B g g)) := by
  intro Φ
  have huv : f - ((1 - s) • f + ρ • g) = s • f - ρ • g := by module
  rw [sub_apply, huv]
  dsimp only [Φ]
  simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_sub, map_smul,
    h2fg, h2gf, h3ffg, h3fgf, h3fgg, h3gff, h3gfg, h3ggf]
  ring

/-- **Failure of monotonicity of `ex1ExactInteractionOp` even on the positive cone
$H_{0,+}^1((0,1)^3)$**: there exist $u, v \in H_{0,+}^1((0,1)^3)$ such that
$\langle \Phi_{\mathrm{ex1}}(u)u - \Phi_{\mathrm{ex1}}(v)v, u - v \rangle < 0$, refuting the
assertion at lines 716 and 731 of `arXiv:2102.04746v2` that Example 1 satisfies Assumption 3.2. -/
theorem not_monotone_on_H01Nonneg_ex1ExactInteractionOp :
    ¬ ∀ u ∈ H01Nonneg 3 unitCube3D, ∀ v ∈ H01Nonneg 3 unitCube3D,
      0 ≤ (ex1ExactInteractionOp u u - ex1ExactInteractionOp v v) (u - v) := by
  intro hmono
  obtain ⟨f, g, hf_cone, hg_cone, hVf, hQf, hVg, hQg, hfg_ae, hineq⟩ :=
    ex1_disjoint_bumps_witness
  let Vf := ex1MeanFunctional f
  let Qf := ex1L2Bilin f f
  let Cf := ex1LocalCubicOp f f f
  let Vg := ex1MeanFunctional g
  let Qg := ex1L2Bilin g g
  let Cg := ex1LocalCubicOp g g g
  let c : ℝ := Vg * Qf / (2 * Vf * Qg)
  have hc_pos : 0 < c := by positivity
  let A : ℝ := 2 * ((1e-3 : ℝ) * Cf + Vf * Qf) - c * Vg * Qf + c ^ 2 * Vf * Qg
  have hA_neg : A < 0 := by
    have hA_eq : A = (8 * ((1e-3 : ℝ) * Cf + Vf * Qf) * Vf * Qg - Vg ^ 2 * Qf ^ 2) /
        (4 * Vf * Qg) := by
      dsimp only [A, c]
      field_simp [show Vf ≠ 0 from hVf.ne', show Qg ≠ 0 from hQg.ne']; ring
    rw [hA_eq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hineq) (by positivity)
  let B : ℝ := -(1e-3 : ℝ) * Cf + (1e-3 : ℝ) * c ^ 3 * Cg - Vf * Qf -
    c ^ 2 * Vf * Qg + c ^ 3 * Vg * Qg + c * Vg * Qf
  let s : ℝ := min (1 / 2 : ℝ) (-A / (2 * (|B| + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (neg_pos.mpr hA_neg) (by positivity))
  have h1ms_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  let ρ : ℝ := c * s
  have hρ_pos : 0 < ρ := mul_pos hc_pos hs_pos
  let v : H01 3 unitCube3D := (1 - s) • f + ρ • g
  have hv_cone : v ∈ H01Nonneg 3 unitCube3D :=
    add_mem_H01Nonneg (smul_mem_H01Nonneg h1ms_nonneg hf_cone)
      (smul_mem_H01Nonneg hρ_pos.le hg_cone)
  have hdiff_eq :
      (ex1ExactInteractionOp f f - ex1ExactInteractionOp v v) (f - v) = s ^ 2 * (A + s * B) := by
    have hvan := ex1ExactInteractionOp_vanish_of_disjoint hfg_ae
    have hcombo := rankTwo_combo_diff ex1LocalCubicOp ex1L2Bilin ex1MeanFunctional
      hvan.1 hvan.2.1 hvan.2.2.1 hvan.2.2.2.1 hvan.2.2.2.2.1
      hvan.2.2.2.2.2.1 hvan.2.2.2.2.2.2.1 hvan.2.2.2.2.2.2.2 s ρ
    have hsub : (ex1ExactInteractionOp f f - ex1ExactInteractionOp v v) (f - v) =
        ((1e-3 : ℝ) * s * Cf + s * Vf * Qf) -
          ((1e-3 : ℝ) * (s * (1 - s) ^ 2 * Cf - ρ ^ 3 * Cg) +
            ((1 - s) * Vf + ρ * Vg) * (s * (1 - s) * Qf - ρ ^ 2 * Qg)) := by
      dsimp only [v, Vf, Qf, Cf, Vg, Qg, Cg]; exact hcombo
    rw [hsub]; dsimp only [ρ, A, B]; ring
  have hAB_neg : A + s * B < 0 := by
    have hB1_pos : 0 < |B| + 1 := by positivity
    have hmul : (-A / (2 * (|B| + 1))) * |B| = (-A / 2) * (|B| / (|B| + 1)) := by
      field_simp [hB1_pos.ne']
    have hsB : s * B ≤ -A / 2 := by
      calc s * B ≤ s * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hs_pos.le
        _ ≤ (-A / (2 * (|B| + 1))) * |B| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg B)
        _ = (-A / 2) * (|B| / (|B| + 1)) := hmul
        _ ≤ (-A / 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hB1_pos).mpr (by linarith)) (by linarith)
        _ = -A / 2 := mul_one _
    linarith
  have hneg : (ex1ExactInteractionOp f f - ex1ExactInteractionOp v v) (f - v) < 0 := by
    rw [hdiff_eq]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hs_pos) hAB_neg
  exact absurd (hmono f hf_cone v hv_cone) (not_le_of_gt hneg)

/-- For any `StepCoeff 3 unitCube3D`, no `NonlinearAssum c` instance can have its nonlinear
operator $\Phi$ equal to `ex1ExactInteractionOp` (erratum relative to lines 716 and 731 of
`arXiv:2102.04746v2`). -/
theorem not_exists_nonlinearAssum_ex1ExactInteractionOp (c : StepCoeff 3 unitCube3D) :
    ¬ ∃ a : NonlinearAssum c, a.Φ = ex1ExactInteractionOp := by
  rintro ⟨a, ha⟩
  apply not_monotone_on_H01Nonneg_ex1ExactInteractionOp
  intro u _ v _
  rw [← ha]; exact a.monotone u v

end Papers.arxiv_2102_04746
