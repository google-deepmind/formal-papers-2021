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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2108_04522.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# General Weighted Distributional-Divergence Remainder Inequality

This module formalizes the general weighted `|∇δ|^p / δ^p` remainder inequality for nonnegative
`C²` functions `δ` satisfying `-div(W |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0` in the sense of distributions on
an open domain `Ω`, in Lean with standard axioms for `arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.weighted_delta_remainder_le`:
  weighted `|∇δ|^p / δ^p` lower bound for `∫_Ω W ‖∇ψ‖^p` under
  `-div(W |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0` in the sense of distributions for nonnegative `δ ∈ C²(Ω)`.

## Source correspondence

* `main.tex` (`arXiv:2108.04522v1`):
  * Section 3, proof of Theorem 3.3 / Section 4, proof of Theorem 4.2:
    `weighted_delta_remainder_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private lemma hasGradientAt_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv (by simp [map_add, map_smul])

private lemma contDiff_mul_ite_of_contDiffOn {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {m : ℕ∞} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ m f Ω)
    (hg_diff : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_Ω : tsupport g ⊆ Ω) :
    ContDiff ℝ m
        (fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (Classical.propDecidable _) (f x * g x) 0) ∧
      HasCompactSupport
        (fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (Classical.propDecidable _) (f x * g x) 0) ∧
      tsupport
        (fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (Classical.propDecidable _) (f x * g x) 0) ⊆ Ω := by
  let h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (Classical.propDecidable _) (f x * g x) 0
  have hh_supp : Function.support h ⊆ tsupport g := fun x hx ↦ by
    by_contra hnot
    apply hx
    dsimp [h]
    split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot]
  have hts : tsupport h ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (closure_minimal hh_supp (isClosed_tsupport _)).trans hg_Ω
  have hcomp : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact hg_supp hh_supp
  have hdiff : ContDiff ℝ m h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have heq : h =ᶠ[𝓝 x] fun y ↦ f y * g y := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        dsimp only [h]
        split_ifs; rfl
      have hfd : ContDiffAt ℝ m f x := hf.contDiffAt (Ω.isOpen.mem_nhds hx)
      exact (hfd.mul hg_diff.contDiffAt).congr_of_eventuallyEq heq
    · have hnot : x ∉ tsupport g := fun hmem ↦ hx (hg_Ω hmem)
      have heq : h =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
        dsimp only [h]
        split_ifs <;> simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport g from hy)]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  exact ⟨hdiff, hcomp, hts⟩

private lemma contDiffOn_norm_grad_rpow_sub_two {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {δ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hδ_diff : ContDiffOn ℝ 2 δ Ω) :
    ContinuousOn (fun x ↦ ‖∇ δ x‖ ^ (p - 2) • ∇ δ x) Ω := by
  have hgrad_cont : ContinuousOn (∇ δ) Ω :=
    ContinuousOn.comp
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousOn)
      (hδ_diff.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num))
      (Set.mapsTo_univ _ _)
  rcases eq_or_lt_of_le hp with rfl | hgt
  · refine ContinuousOn.congr hgrad_cont fun x _ ↦ ?_
    simp
  · have hp2 : 0 < p - 2 := sub_pos.mpr hgt
    exact ((hgrad_cont.norm.rpow_const fun _ _ ↦ Or.inr hp2.le).smul hgrad_cont)

private lemma integrableOn_of_continuousOn_tsupport_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_ts : tsupport g ⊆ Ω) (hg_supp : HasCompactSupport g) :
    IntegrableOn g Ω volume := by
  have hg_int_ts : Integrable g (volume.restrict (tsupport g)) :=
    ((hg_cont.mono hg_ts).integrableOn_compact hg_supp).integrable
  have hg_int : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).mp hg_int_ts
  exact hg_int.integrableOn

private lemma integrableOn_of_continuousOn_support_subset_tsupport {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hu_supp : HasCompactSupport u) (hu_ts : tsupport u ⊆ Ω)
    (hvanish : ∀ x, u x = 0 → g x = 0) :
    IntegrableOn g Ω volume := by
  have hsupp : Function.support g ⊆ tsupport u := fun x hx ↦ by
    by_contra hnot
    exact hx (hvanish x (image_eq_zero_of_notMem_tsupport hnot))
  have hts : tsupport g ⊆ Ω := (closure_minimal hsupp (isClosed_tsupport _)).trans hu_ts
  have hcomp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hu_supp hsupp
  exact integrableOn_of_continuousOn_tsupport_subset hg_cont hts hcomp

private lemma integrableOn_inner_gradient_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV_cont : ContinuousOn V Ω) (hf_diff : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (hf_ts : tsupport f ⊆ Ω) :
    IntegrableOn (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) Ω volume := by
  have hsupp : Function.support (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) ⊆ tsupport f := fun x hx ↦ by
    by_contra hnot
    apply hx
    simp [TauCeti.gradient_of_notMem_tsupport hnot]
  have hts : tsupport (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) ⊆ Ω :=
    (closure_minimal hsupp (isClosed_tsupport _)).trans hf_ts
  have hcomp : HasCompactSupport (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hf_supp hsupp
  exact integrableOn_of_continuousOn_tsupport_subset
    (hV_cont.inner (hf_diff.continuous_gradient one_ne_zero).continuousOn) hts hcomp

private lemma integrableOn_mul_norm_grad_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {W ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_cont : ContinuousOn W Ω) (hψ_diff : ContDiff ℝ 1 ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_Ω : tsupport ψ ⊆ Ω) :
    IntegrableOn (fun x ↦ W x * ‖∇ ψ x‖ ^ p) Ω volume :=
  integrableOn_of_continuousOn_tsupport_subset
    (hW_cont.mul ((hψ_diff.continuous_gradient one_ne_zero).norm.rpow_const
      fun _ ↦ Or.inr hp.le).continuousOn)
    ((closure_minimal (fun x hx ↦ by
      by_contra hnot; apply hx
      simp [TauCeti.gradient_of_notMem_tsupport hnot, Real.zero_rpow hp.ne'])
      (isClosed_tsupport _)).trans hψ_Ω)
    (hψ_supp.gradient.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [h0, Real.zero_rpow hp.ne'])

private lemma weighted_delta_remainder_le_of_pos {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {W δ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_cont : ContinuousOn W Ω) (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x)
    (hδ_diff : ContDiffOn ℝ 2 δ Ω) (hδ_pos : ∀ x ∈ Ω, 0 < δ x)
    (hδ_div : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x))
    (hψ_diff : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) (hψ_Ω : tsupport ψ ⊆ Ω) :
    (1 / p ^ p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W x * ‖∇ ψ x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (W x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x
  let V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ p ^ (1 - p) • V x
  have hV_cont : ContinuousOn V Ω := by
    have hsc : ContinuousOn (fun x ↦ W x / δ x ^ (p - 2)) Ω :=
      hW_cont.div (hδ_diff.continuousOn.rpow_const fun x hx ↦ Or.inl (hδ_pos x hx).ne')
        fun x hx ↦ (Real.rpow_pos_of_pos (hδ_pos x hx) (p - 2)).ne'
    have h1 : ContinuousOn (fun x ↦ (W x / δ x ^ (p - 2)) • (‖∇ δ x‖ ^ (p - 2) • ∇ δ x)) Ω :=
      hsc.smul (contDiffOn_norm_grad_rpow_sub_two hp hδ_diff)
    refine h1.congr fun x _ ↦ ?_
    dsimp only [V]; rw [smul_smul]; congr 1; ring
  let φ₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (Classical.propDecidable _) (δ x ^ (-1 / p) * ψ x) 0
  have hφ₁_reg : ContDiff ℝ 1 φ₁ ∧ HasCompactSupport φ₁ ∧ tsupport φ₁ ⊆ Ω := by
    have hδp : ContDiffOn ℝ (1 : ℕ∞) (fun x ↦ δ x ^ (-1 / p)) Ω := fun x hx ↦
      (((hδ_diff.of_le (by norm_num)).contDiffAt (Ω.isOpen.mem_nhds hx)).rpow_const_of_ne
        (hδ_pos x hx).ne').contDiffWithinAt
    exact contDiff_mul_ite_of_contDiffOn hδp hψ_diff hψ_supp hψ_Ω
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |φ₁ x| ^ p
  have hf_diff : ContDiff ℝ 1 f := (contDiff_abs_rpow hp1).comp hφ₁_reg.1
  have hf_supp : HasCompactSupport f :=
    hφ₁_reg.2.1.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [f, h0, Real.zero_rpow hp0.ne']
  have hf_Ω : tsupport f ⊆ Ω := by
    have hs : Function.support f ⊆ tsupport φ₁ := fun x hx ↦ by
      by_contra hnot; apply hx
      simp [f, image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
    exact (closure_minimal hs (isClosed_tsupport _)).trans hφ₁_reg.2.2
  have hV_nonneg :=
    hδ_div.setIntegral_inner_gradient_nonneg_of_contDiff hV_cont hf_diff hf_supp hf_Ω
      (fun x ↦ by dsimp only [f]; positivity)
  have hV'_nonneg : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪V' x, ∇ f x⟫_ℝ := by
    have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪V' x, ∇ f x⟫_ℝ =
        p ^ (1 - p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪V x, ∇ f x⟫_ℝ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      dsimp only [V']; rw [real_inner_smul_left]
    rw [heq]; exact mul_nonneg (Real.rpow_nonneg hp0.le _) hV_nonneg
  have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p ^ p) * (W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) + ⟪V' x, ∇ f x⟫_ℝ ≤
        W x * ‖∇ ψ x‖ ^ p := by
    intro x hxΩ
    have hδp_x : 0 < δ x := hδ_pos x hxΩ
    have hW_x : 0 ≤ W x := hW_nonneg x hxΩ
    have hδ_at : DifferentiableAt ℝ δ x :=
      (hδ_diff.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by norm_num)
    have hφ₁_eq : φ₁ =ᶠ[𝓝 x] fun y ↦ δ y ^ (-1 / p) * ψ y := by
      filter_upwards [Ω.isOpen.mem_nhds hxΩ] with y hy
      dsimp only [φ₁]; split_ifs; rfl
    have hφ₁_at : DifferentiableAt ℝ φ₁ x := hφ₁_reg.1.differentiable one_ne_zero x
    have hψ_eq : ψ =ᶠ[𝓝 x] fun y ↦ δ y ^ (1 / p) * φ₁ y := by
      filter_upwards [Ω.isOpen.mem_nhds hxΩ] with y hy
      have hy_pos : 0 < δ y := hδ_pos y hy
      have hy_eq : φ₁ y = δ y ^ (-1 / p) * ψ y := by dsimp only [φ₁]; split_ifs; rfl
      rw [hy_eq, ← mul_assoc, ← Real.rpow_add hy_pos, show (1 / p + -1 / p : ℝ) = 0 by ring,
        Real.rpow_zero, one_mul]
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ δ y ^ (1 / p)
    have hw_grad : HasGradientAt w ((1 / p * δ x ^ (1 / p - 1)) • ∇ δ x) x :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne hδp_x.ne' (1 / p)).hasDerivAt).comp_hasGradientAt
        hδ_at.hasGradientAt
    have hψ_grad : ∇ ψ x = ((1 / p * δ x ^ (1 / p - 1) * φ₁ x) • ∇ δ x) + w x • ∇ φ₁ x := by
      have hprod := hasGradientAt_mul hw_grad hφ₁_at.hasGradientAt
      rw [(hprod.congr_of_eventuallyEq hψ_eq).gradient, add_comm, smul_smul]; congr 2; ring
    let a : EuclideanSpace ℝ (Fin n) := (1 / p * δ x ^ (1 / p - 1) * φ₁ x) • ∇ δ x
    let b : EuclideanSpace ℝ (Fin n) := w x • ∇ φ₁ x
    have hlind := lindqvist_norm_add_rpow_ge hp a b
    have hdrop : ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ ≤ ‖a + b‖ ^ p := by
      have hb_nn : 0 ≤ ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) := by
        have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
            (show (0 : ℝ) < p - 1 by linarith)
        exact div_nonneg (Real.rpow_nonneg (norm_nonneg b) p) (by linarith)
      linarith
    have hφ₁_x : φ₁ x = δ x ^ (-1 / p) * ψ x := hφ₁_eq.eq_of_nhds
    have ha_norm : ‖a‖ = (1 / p) * δ x ^ (-1 : ℝ) * |ψ x| * ‖∇ δ x‖ := by
      dsimp [a]
      rw [hφ₁_x, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg hδp_x.le _),
        abs_of_nonneg (Real.rpow_nonneg hδp_x.le _)]
      have hδ_exp : δ x ^ (1 / p - 1) * δ x ^ (-1 / p) = δ x ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hδp_x]; congr 1; ring
      calc 1 / p * δ x ^ (1 / p - 1) * (δ x ^ (-1 / p) * |ψ x|) * ‖∇ δ x‖
          = (1 / p) * (δ x ^ (1 / p - 1) * δ x ^ (-1 / p)) * |ψ x| * ‖∇ δ x‖ := by ring
        _ = (1 / p) * δ x ^ (-1 : ℝ) * |ψ x| * ‖∇ δ x‖ := by rw [hδ_exp]
    have ha_p : ‖a‖ ^ p = (1 / p ^ p) * ((‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) := by
      rw [ha_norm, Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hδp_x.le _),
        ← Real.rpow_mul hδp_x.le, show (-1 : ℝ) * p = -p by ring,
        Real.rpow_neg hδp_x.le, one_div, Real.inv_rpow hp0.le, div_eq_mul_inv]
      ring
    have hcross : W x * (p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ) = ⟪V' x, ∇ f x⟫_ℝ := by
      rw [gradient_abs_rpow hp1 hφ₁_at]
      dsimp [V', V, a, b]
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]
      rcases eq_or_ne (ψ x) 0 with hψ0 | hψ_ne
      · have hφ0 : φ₁ x = 0 := by rw [hφ₁_x, hψ0, mul_zero]
        simp [hφ0, absRpowDeriv_zero]
      · have hδ_exp : (δ x ^ (-1 : ℝ)) ^ (p - 2) * δ x ^ (1 / p - 1) * w x =
            δ x ^ (-(p - 2)) * (δ x ^ (-1 / p)) ^ (p - 2) := by
          dsimp [w]
          rw [← Real.rpow_mul hδp_x.le, ← Real.rpow_mul hδp_x.le, ← Real.rpow_add hδp_x,
            ← Real.rpow_add hδp_x, ← Real.rpow_add hδp_x]
          congr 1; field_simp; ring
        have hp_rw : p * (1 / p) ^ (p - 2) * (1 / p) = p * p ^ (1 - p) := by
          rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.rpow_neg_one p,
            mul_assoc, ← Real.rpow_add hp0]
          congr 2; ring
        rw [absRpowDeriv_eq_of_two_le hp (φ₁ x), ha_norm,
          Real.mul_rpow (by positivity) (norm_nonneg _),
          Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hδp_x.le _),
          hφ₁_x, abs_mul, abs_of_nonneg (Real.rpow_nonneg hδp_x.le _),
          Real.mul_rpow (Real.rpow_nonneg hδp_x.le _) (abs_nonneg _)]
        have hpow_rw : δ x ^ (-(p - 2)) = (δ x ^ (p - 2))⁻¹ := Real.rpow_neg hδp_x.le _
        calc W x * (p * ((1 / p) ^ (p - 2) * (δ x ^ (-1 : ℝ)) ^ (p - 2) * |ψ x| ^ (p - 2) *
              ‖∇ δ x‖ ^ (p - 2)) * (1 / p * δ x ^ (1 / p - 1) * (δ x ^ (-1 / p) * ψ x) *
              (w x * ⟪∇ δ x, ∇ φ₁ x⟫_ℝ)))
            = (p * (1 / p) ^ (p - 2) * (1 / p)) * W x * ‖∇ δ x‖ ^ (p - 2) *
                ((δ x ^ (-1 : ℝ)) ^ (p - 2) * δ x ^ (1 / p - 1) * w x) *
                (|ψ x| ^ (p - 2) * (δ x ^ (-1 / p) * ψ x)) * ⟪∇ δ x, ∇ φ₁ x⟫_ℝ := by ring
          _ = (p * p ^ (1 - p)) * W x * ‖∇ δ x‖ ^ (p - 2) *
                (δ x ^ (-(p - 2)) * (δ x ^ (-1 / p)) ^ (p - 2)) *
                (|ψ x| ^ (p - 2) * (δ x ^ (-1 / p) * ψ x)) * ⟪∇ δ x, ∇ φ₁ x⟫_ℝ := by
              rw [hp_rw, hδ_exp]
          _ = p ^ (1 - p) * (W x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2)) *
                (p * ((δ x ^ (-1 / p)) ^ (p - 2) * |ψ x| ^ (p - 2)) * (δ x ^ (-1 / p) * ψ x) *
                  ⟪∇ δ x, ∇ φ₁ x⟫_ℝ)) := by
              rw [hpow_rw, div_eq_mul_inv]; ring
    have hscal := mul_le_mul_of_nonneg_left hdrop hW_x
    calc (1 / p ^ p) * (W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) + ⟪V' x, ∇ f x⟫_ℝ
        = W x * (‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ) := by
          rw [mul_add, ← hcross, ha_p]; ring
      _ ≤ W x * ‖a + b‖ ^ p := hscal
      _ = W x * ‖∇ ψ x‖ ^ p := by rw [← hψ_grad]
  have hint_lhs1 : IntegrableOn
      (fun x ↦ W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) Ω volume := by
    refine integrableOn_of_continuousOn_support_subset_tsupport ?_ hψ_supp hψ_Ω
      (fun x hx ↦ by simp [hx, Real.zero_rpow hp0.ne'])
    have hgrad_cont : ContinuousOn (∇ δ) Ω := ContinuousOn.comp
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousOn)
      (hδ_diff.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)) (Set.mapsTo_univ _ _)
    refine (hW_cont.mul ?_).mul
      (hψ_diff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
    exact ((hgrad_cont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).div
      (hδ_diff.continuousOn.rpow_const fun x hx ↦ Or.inl (hδ_pos x hx).ne')
      fun x hx ↦ (Real.rpow_pos_of_pos (hδ_pos x hx) p).ne')
  have hint_lhs2 : IntegrableOn (fun x ↦ ⟪V' x, ∇ f x⟫_ℝ) Ω volume :=
    integrableOn_inner_gradient_of_continuousOn (hV_cont.const_smul (p ^ (1 - p)))
      hf_diff hf_supp hf_Ω
  have hint_rhs := integrableOn_mul_norm_grad_rpow hp0 hW_cont hψ_diff hψ_supp hψ_Ω
  have hmono_int := setIntegral_mono_on
    ((hint_lhs1.const_mul (1 / p ^ p)).fun_add hint_lhs2) hint_rhs Ω.isOpen.measurableSet hpt
  rw [integral_add (hint_lhs1.const_mul _) hint_lhs2, integral_const_mul] at hmono_int
  linarith

private lemma hasNonnegNegDistributionalDiv_mono {n : ℕ}
    {U Ω : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ Ω)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : HasNonnegNegDistributionalDiv Ω V) : HasNonnegNegDistributionalDiv U V := by
  intro η hη
  let η' : 𝓓(Ω, ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, η.tsupport_subset.trans hU⟩
  have h0 : ∀ s : Opens (EuclideanSpace ℝ (Fin n)),
      (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (s : Set (EuclideanSpace ℝ (Fin n))) →
      ∫ x in (s : Set (EuclideanSpace ℝ (Fin n))),
        ⟪V x, ∇ (η : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      ∫ x, ⟪V x, ∇ (η : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := fun s hs ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hnot : x ∉ tsupport (η : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hm ↦ hx (hs (η.tsupport_subset hm))
      rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right]
  rw [h0 U Subset.rfl, ← h0 Ω (show (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
    (Ω : Set (EuclideanSpace ℝ (Fin n))) from hU)]
  exact hV η' hη

private lemma rpow_add_le_convex_split {p θ A B : ℝ} (hp : 2 ≤ p) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B) ^ p ≤ θ ^ (1 - p) * A ^ p + (1 - θ) ^ (1 - p) * B ^ p := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hconv := (convexOn_rpow (by linarith : 1 ≤ p)).2
    (show 0 ≤ A / θ by positivity) (show 0 ≤ B / (1 - θ) by positivity) hθ0.le h1θ.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hsum : θ * (A / θ) + (1 - θ) * (B / (1 - θ)) = A + B := by
    field_simp [hθ0.ne', h1θ.ne']
  have hpow (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) : t * (x / t) ^ p = t ^ (1 - p) * x ^ p := by
    rw [Real.div_rpow hx ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    calc t * (x ^ p * t ^ (-p))
        = (t ^ (1 : ℝ) * t ^ (-p)) * x ^ p := by rw [Real.rpow_one]; ring
      _ = t ^ (1 - p) * x ^ p := by rw [← Real.rpow_add ht, sub_eq_add_neg]
  rwa [hsum, hpow θ A hθ0 hA, hpow (1 - θ) B h1θ hB] at hconv

private lemma deriv_smoothTransition_sub_one_bound :
    let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - 1)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (∀ t : ℝ, |deriv η t| ≤ C₀) ∧
      (∀ t : ℝ, t < 1 ∨ 2 < t → deriv η t = 0) := by
  intro η
  have hη_cd : ContDiff ℝ 1 η :=
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)
  have hzero : ∀ t : ℝ, t < 1 ∨ 2 < t → deriv η t = 0 := by
    intro t ht
    rcases ht with hlt | hgt
    · have heq : η =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        exact Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hs])
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq).deriv
    · have heq : η =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        exact Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hs])
      exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq).deriv
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((hη_cd.continuous_deriv le_rfl).abs.continuousOn : ContinuousOn (fun t ↦ |deriv η t|)
      (Set.Icc (1 : ℝ) 2))
  refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_, hzero⟩
  by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
  · exact (hM (Set.mem_image_of_mem _ ht)).trans (le_max_left M 0)
  · have hlt_gt : t < 1 ∨ 2 < t := by
      rcases lt_or_ge t 1 with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun hle ↦ ht ⟨h, hle⟩)
    rw [hzero t hlt_gt, abs_zero]
    exact le_max_right M 0

/-- Weighted `|∇δ|ᵖ / δᵖ` remainder inequality on `Ω` for `2 ≤ p`: if `W ≥ 0` is continuous on `Ω`,
`δ ≥ 0` is `C²` on `Ω`, and `-div(W |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0` in the sense of distributions on
`Ω`, then `p⁻ᵖ ∫_Ω W (‖∇δ‖ᵖ / δᵖ) |ψ|ᵖ ≤ ∫_Ω W ‖∇ψ‖ᵖ` for every `ψ ∈ 𝓓(Ω, ℝ)`. -/
theorem weighted_delta_remainder_le {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {W δ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_cont : ContinuousOn W Ω) (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x)
    (hδ_diff : ContDiffOn ℝ 2 δ Ω) (hδ_nonneg : ∀ x ∈ Ω, 0 ≤ δ x)
    (hδ_div : HasNonnegNegDistributionalDiv Ω
      (fun x ↦ (W x * (‖∇ δ x‖ ^ (p - 2) / δ x ^ (p - 2))) • ∇ δ x))
    (ψ : 𝓓(Ω, ℝ))
    (hF_intΩ : IntegrableOn
      (fun x ↦ W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) Ω volume) :
    (1 / p ^ p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W x * ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let E := EuclideanSpace ℝ (Fin n)
  let U : Opens E := ⟨{x ∈ (Ω : Set E) | 0 < δ x}, isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.inter_mem (Ω.isOpen.mem_nhds hx.1)
      ((hδ_diff.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx.1)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hx.2))⟩
  have hU_sub : U ≤ Ω := fun _ hx ↦ hx.1
  let F : E → ℝ := fun x ↦ W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p
  have hF_ind : (Ω : Set E).indicator F = (U : Set E).indicator F := by
    ext x
    by_cases hxΩ : x ∈ (Ω : Set E)
    · by_cases hxU : x ∈ (U : Set E)
      · simp [hxΩ, hxU]
      · have hδ0 : δ x = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hxU ⟨hxΩ, hpos⟩) (hδ_nonneg x hxΩ)
        simp [F, hxΩ, hxU, hδ0, Real.zero_rpow hp0.ne']
    · have hnotU : x ∉ (U : Set E) := fun h ↦ hxΩ h.1
      simp [hxΩ, hnotU]
  have hint_eq : ∫ x in (Ω : Set E), F x = ∫ x in (U : Set E), F x := by
    rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator U.isOpen.measurableSet,
      hF_ind]
  have hint_iff : IntegrableOn F Ω volume ↔ IntegrableOn F U volume := by
    rw [← integrable_indicator_iff Ω.isOpen.measurableSet,
      ← integrable_indicator_iff U.isOpen.measurableSet, hF_ind]
  have hF_int : IntegrableOn F U volume := hint_iff.mp hF_intΩ
  rw [hint_eq]
  · let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - 1)
    have hη_cd : ContDiff ℝ 1 η :=
      (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)
    obtain ⟨C₀, hC₀_nn, hC₀_bound, hderiv_zero⟩ := deriv_smoothTransition_sub_one_bound
    have hδ_div_U := hasNonnegNegDistributionalDiv_mono hU_sub hδ_div
    have hint_rhs := integrableOn_mul_norm_grad_rpow hp0 hW_cont (ψ.contDiff.of_le (by simp))
      ψ.hasCompactSupport ψ.tsupport_subset
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ψ_k : ℕ → E → ℝ := fun k x ↦
      @ite ℝ (x ∈ (Ω : Set E)) (Classical.propDecidable _) (η (δ x / ε k) * ψ x) 0
    have hψk_reg : ∀ k : ℕ,
        ContDiff ℝ 1 (ψ_k k) ∧ HasCompactSupport (ψ_k k) ∧ tsupport (ψ_k k) ⊆ U := by
      intro k
      have hε_pos : 0 < ε k := by positivity
      have hηδ : ContDiffOn ℝ 1 (fun x ↦ η (δ x / ε k)) Ω :=
        hη_cd.comp_contDiffOn ((hδ_diff.of_le (by norm_num)).div_const (ε k))
      have hreg := contDiff_mul_ite_of_contDiffOn hηδ (ψ.contDiff.of_le (by simp))
        ψ.hasCompactSupport ψ.tsupport_subset
      let S : Set E := tsupport (ψ : E → ℝ) ∩ δ ⁻¹' Set.Ici (ε k)
      have hS_closed : IsClosed S :=
        (hδ_diff.continuousOn.mono ψ.tsupport_subset).preimage_isClosed_of_isClosed
          ψ.hasCompactSupport.isClosed isClosed_Ici
      have hsupp : Function.support (ψ_k k) ⊆ S := fun x hx ↦ by
        rw [Function.mem_support] at hx
        by_cases hxΩ : x ∈ (Ω : Set E)
        · have hxψ : ψ x ≠ 0 := fun h0 ↦ hx (by simp [ψ_k, hxΩ, h0])
          have hxη : η (δ x / ε k) ≠ 0 := fun h0 ↦ hx (by simp [ψ_k, hxΩ, h0])
          have hgt1 : 1 < δ x / ε k := lt_of_not_ge fun hle ↦
            hxη (Real.smoothTransition.zero_of_nonpos (by linarith))
          exact ⟨subset_tsupport _ hxψ,
            (one_mul (ε k)).symm.trans_le ((lt_div_iff₀ hε_pos).mp hgt1).le⟩
        · exact absurd (by simp [ψ_k, hxΩ]) hx
      have hS_U : S ⊆ (U : Set E) := fun x hx ↦
        ⟨ψ.tsupport_subset hx.1, hε_pos.trans_le hx.2⟩
      exact ⟨hreg.1, hreg.2.1, (closure_minimal hsupp hS_closed).trans hS_U⟩
    have hθ_bound : ∀ θ : ℝ, 0 < θ → θ < 1 →
        (1 / p ^ p) * ∫ x in (U : Set E), F x ≤
          θ ^ (1 - p) * ∫ x in (Ω : Set E), W x * ‖∇ (ψ : E → ℝ) x‖ ^ p := by
      intro θ hθ0 hθ1
      let lhsInt : ℕ → ℝ := fun k ↦
        ∫ x in (U : Set E), W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ_k k x| ^ p
      let bInt : ℕ → ℝ := fun k ↦
        ∫ x in (U : Set E), W x * ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖ ^ p
      have hstep : ∀ k : ℕ, (1 / p ^ p) * lhsInt k ≤
          θ ^ (1 - p) * (∫ x in (Ω : Set E), W x * ‖∇ (ψ : E → ℝ) x‖ ^ p) +
            (1 - θ) ^ (1 - p) * bInt k := by
        intro k
        have hε_pos : 0 < ε k := by positivity
        have hbase := weighted_delta_remainder_le_of_pos hp (hW_cont.mono hU_sub)
          (fun x hx ↦ hW_nonneg x (hU_sub hx)) (hδ_diff.mono hU_sub) (fun _ hx ↦ hx.2)
          hδ_div_U (hψk_reg k).1 (hψk_reg k).2.1 (hψk_reg k).2.2
        let A_k : E → ℝ := fun x ↦ ‖η (δ x / ε k) • ∇ (ψ : E → ℝ) x‖
        let B_k : E → ℝ := fun x ↦ ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖
        have hpt_U : ∀ x ∈ (U : Set E),
            W x * ‖∇ (ψ_k k) x‖ ^ p ≤
              θ ^ (1 - p) * (W x * A_k x ^ p) + (1 - θ) ^ (1 - p) * (W x * B_k x ^ p) := by
          intro x hxU
          have hψk_eq : ψ_k k =ᶠ[𝓝 x] fun y ↦ η (δ y / ε k) * ψ y := by
            filter_upwards [Ω.isOpen.mem_nhds (hU_sub hxU)] with y hy
            simp [ψ_k, hy]
          have hδ_at : HasGradientAt δ (∇ δ x) x :=
            ((hδ_diff.contDiffAt (Ω.isOpen.mem_nhds (hU_sub hxU))).differentiableAt
              (by norm_num)).hasGradientAt
          have hdiv_at : HasGradientAt (fun y ↦ δ y / ε k) ((ε k)⁻¹ • ∇ δ x) x := by
            simpa [Function.comp_def, div_eq_mul_inv, one_div] using
              ((hasDerivAt_id (δ x)).div_const (ε k)).comp_hasGradientAt (g := δ) hδ_at
          have hη_at : HasDerivAt η (deriv η (δ x / ε k)) (δ x / ε k) :=
            ((hη_cd.differentiable one_ne_zero) (δ x / ε k)).hasDerivAt
          have hηδ_at : HasGradientAt (fun y ↦ η (δ y / ε k))
              ((deriv η (δ x / ε k) / ε k) • ∇ δ x) x := by
            simpa [Function.comp_def, smul_smul, div_eq_mul_inv] using
              hη_at.comp_hasGradientAt (g := fun y ↦ δ y / ε k) hdiv_at
          have hψ_at : HasGradientAt (ψ : E → ℝ) (∇ (ψ : E → ℝ) x) x :=
            (ψ.contDiff.differentiable (by simp) x).hasGradientAt
          have hgrad_k : ∇ (ψ_k k) x = η (δ x / ε k) • ∇ (ψ : E → ℝ) x +
              (ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x := by
            rw [((hasGradientAt_mul hηδ_at hψ_at).congr_of_eventuallyEq hψk_eq).gradient,
              smul_smul]
          have hnorm_le : ‖∇ (ψ_k k) x‖ ^ p ≤ (A_k x + B_k x) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (by rw [hgrad_k]; exact norm_add_le _ _) hp0.le
          have hconv := rpow_add_le_convex_split (A := A_k x) (B := B_k x) hp hθ0 hθ1
            (norm_nonneg _) (norm_nonneg _)
          calc W x * ‖∇ (ψ_k k) x‖ ^ p
              ≤ W x * (θ ^ (1 - p) * A_k x ^ p + (1 - θ) ^ (1 - p) * B_k x ^ p) :=
                mul_le_mul_of_nonneg_left (hnorm_le.trans hconv) (hW_nonneg x (hU_sub hxU))
            _ = θ ^ (1 - p) * (W x * A_k x ^ p) + (1 - θ) ^ (1 - p) * (W x * B_k x ^ p) := by
                ring
        have hgrad_δ_cont : ContinuousOn (∇ δ) U := ContinuousOn.comp
          ((toDual ℝ E).symm.continuous.continuousOn)
          ((hδ_diff.mono hU_sub).continuousOn_fderiv_of_isOpen U.isOpen (by norm_num))
          (Set.mapsTo_univ _ _)
        have hA_cont : ContinuousOn (fun x ↦ W x * A_k x ^ p) U := by
          have h1 : ContinuousOn (fun x ↦ η (δ x / ε k) • ∇ (ψ : E → ℝ) x) U :=
            (hη_cd.continuous.comp_continuousOn
              ((hδ_diff.continuousOn.mono hU_sub).div_const _)).smul
              (ψ.contDiff.of_le (by simp) |>.continuous_gradient one_ne_zero).continuousOn
          exact (hW_cont.mono hU_sub).mul (h1.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
        have hA_le : ∀ x ∈ (U : Set E), W x * A_k x ^ p ≤ W x * ‖∇ (ψ : E → ℝ) x‖ ^ p := by
          intro x hxU
          have hη_abs : |η (δ x / ε k)| ≤ 1 := abs_le.mpr
            ⟨by linarith [Real.smoothTransition.nonneg (δ x / ε k - 1)],
             Real.smoothTransition.le_one _⟩
          have hA : A_k x ^ p ≤ ‖∇ (ψ : E → ℝ) x‖ ^ p := by
            refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
            simpa [A_k, norm_smul, Real.norm_eq_abs] using
              mul_le_of_le_one_left (norm_nonneg _) hη_abs
          exact mul_le_mul_of_nonneg_left hA (hW_nonneg x (hU_sub hxU))
        have hA_int : IntegrableOn (fun x ↦ W x * A_k x ^ p) U volume :=
          (hint_rhs.mono_set hU_sub).mono' (hA_cont.aestronglyMeasurable U.isOpen.measurableSet)
            ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hW_nonneg x (hU_sub hxU))
                (Real.rpow_nonneg (norm_nonneg _) p))]
              exact hA_le x hxU)
        have hB_cont : ContinuousOn (fun x ↦ W x * B_k x ^ p) U := by
          have h1 : ContinuousOn (fun x ↦ (ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x) U :=
            ((ψ.contDiff.continuous.continuousOn.mul
              (((hη_cd.continuous_deriv le_rfl).comp_continuousOn
                ((hδ_diff.continuousOn.mono hU_sub).div_const _)).div_const _))).smul hgrad_δ_cont
          exact (hW_cont.mono hU_sub).mul (h1.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
        have hB_le : ∀ x ∈ (U : Set E), W x * B_k x ^ p ≤ (2 * C₀) ^ p * F x := by
          intro x hxU
          have hW_x := hW_nonneg x (hU_sub hxU)
          by_cases hd0 : deriv η (δ x / ε k) = 0
          · have hF_nn : 0 ≤ F x := by
              dsimp only [F]
              exact mul_nonneg (mul_nonneg hW_x (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg hxU.2.le _))) (Real.rpow_nonneg (abs_nonneg _) _)
            simp only [B_k, hd0, zero_div, mul_zero, zero_smul, norm_zero, Real.zero_rpow hp0.ne']
            exact mul_nonneg (Real.rpow_nonneg (by linarith) p) hF_nn
          · have h12 : 1 ≤ δ x / ε k ∧ δ x / ε k ≤ 2 := by
              by_contra hnot
              exact hd0 (hderiv_zero (δ x / ε k) (by
                rcases lt_or_ge (δ x / ε k) 1 with h1 | h1
                · exact Or.inl h1
                · exact Or.inr (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)))
            have hinv : (ε k)⁻¹ ≤ 2 / δ x := by
              have hle2 : δ x ≤ 2 * ε k := (div_le_iff₀ hε_pos).mp h12.2
              rw [le_div_iff₀ hxU.2, inv_mul_eq_div, div_le_iff₀ hε_pos]
              linarith
            have hB : B_k x ≤ (2 * C₀) * (‖∇ δ x‖ / δ x) * |ψ x| := by
              have hb1 : B_k x = |ψ x| * |deriv η (δ x / ε k)| * (ε k)⁻¹ * ‖∇ δ x‖ := by
                rw [show B_k x = ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖ from rfl,
                  norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hε_pos,
                  div_eq_mul_inv]
                ring
              rw [hb1]
              calc |ψ x| * |deriv η (δ x / ε k)| * (ε k)⁻¹ * ‖∇ δ x‖
                  ≤ |ψ x| * C₀ * (2 / δ x) * ‖∇ δ x‖ := by
                    gcongr; exact hC₀_bound _
                _ = (2 * C₀) * (‖∇ δ x‖ / δ x) * |ψ x| := by ring
            have hBp : B_k x ^ p ≤ (2 * C₀) ^ p * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p := by
              calc B_k x ^ p ≤ ((2 * C₀) * (‖∇ δ x‖ / δ x) * |ψ x|) ^ p :=
                    Real.rpow_le_rpow (norm_nonneg _) hB hp0.le
                _ = (2 * C₀) ^ p * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p := by
                    rw [Real.mul_rpow (mul_nonneg (by linarith) (div_nonneg (norm_nonneg _)
                        hxU.2.le)) (abs_nonneg _),
                      Real.mul_rpow (by linarith) (div_nonneg (norm_nonneg _) hxU.2.le),
                      Real.div_rpow (norm_nonneg _) hxU.2.le]
            calc W x * B_k x ^ p
                ≤ W x * ((2 * C₀) ^ p * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) :=
                  mul_le_mul_of_nonneg_left hBp hW_x
              _ = (2 * C₀) ^ p * F x := by dsimp only [F]; ring
        have hB_int : IntegrableOn (fun x ↦ W x * B_k x ^ p) U volume :=
          (hF_int.const_mul ((2 * C₀) ^ p)).mono'
            (hB_cont.aestronglyMeasurable U.isOpen.measurableSet)
            ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hW_nonneg x (hU_sub hxU))
                (Real.rpow_nonneg (norm_nonneg _) p))]
              exact hB_le x hxU)
        have hrhs_k := integrableOn_mul_norm_grad_rpow hp0 (hW_cont.mono hU_sub)
          (hψk_reg k).1 (hψk_reg k).2.1 (hψk_reg k).2.2
        have hint_U := setIntegral_mono_on hrhs_k
          ((hA_int.const_mul _).fun_add (hB_int.const_mul _)) U.isOpen.measurableSet hpt_U
        rw [integral_add (hA_int.const_mul _) (hB_int.const_mul _), integral_const_mul,
          integral_const_mul] at hint_U
        have hA_int_le : ∫ x in (U : Set E), W x * A_k x ^ p ≤
            ∫ x in (Ω : Set E), W x * ‖∇ (ψ : E → ℝ) x‖ ^ p :=
          (setIntegral_mono_on hA_int (hint_rhs.mono_set hU_sub) U.isOpen.measurableSet hA_le).trans
            (setIntegral_mono_set hint_rhs
              ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hxΩ ↦
                mul_nonneg (hW_nonneg x hxΩ) (Real.rpow_nonneg (norm_nonneg _) p))
              (Eventually.of_forall fun _ hx ↦ hU_sub hx))
        exact hbase.trans (hint_U.trans (by gcongr))
      have hLHS_lim : Tendsto lhsInt atTop (𝓝 (∫ x in (U : Set E), F x)) := by
        refine tendsto_integral_of_dominated_convergence F (fun k ↦ ?_) hF_int
          (fun k ↦ (ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ ?_)
          ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ ?_)
        · have hgrad_δ : ContinuousOn (∇ δ) U := ContinuousOn.comp
            ((toDual ℝ E).symm.continuous.continuousOn)
            ((hδ_diff.mono hU_sub).continuousOn_fderiv_of_isOpen U.isOpen (by norm_num))
            (Set.mapsTo_univ _ _)
          have h1 : ContinuousOn (fun x ↦ W x * (‖∇ δ x‖ ^ p / δ x ^ p)) U :=
            (hW_cont.mono hU_sub).mul ((hgrad_δ.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).div
              ((hδ_diff.continuousOn.mono hU_sub).rpow_const fun x hx ↦ Or.inl hx.2.ne')
              fun x hx ↦ (Real.rpow_pos_of_pos hx.2 p).ne')
          exact (h1.mul ((hψk_reg k).1.continuous.abs.rpow_const
            fun _ ↦ Or.inr hp0.le).continuousOn).aestronglyMeasurable U.isOpen.measurableSet
        · have hη_le1 : |η (δ x / ε k)| ≤ 1 := abs_le.mpr
            ⟨by linarith [Real.smoothTransition.nonneg (δ x / ε k - 1)],
             Real.smoothTransition.le_one _⟩
          have hψk_le : |ψ_k k x| ^ p ≤ |ψ x| ^ p := by
            refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
            simpa [ψ_k, hU_sub hxU, abs_mul] using mul_le_of_le_one_left (abs_nonneg _) hη_le1
          have hW_x := hW_nonneg x (hU_sub hxU)
          have hF_nn : 0 ≤ F x := mul_nonneg (mul_nonneg hW_x
            (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hxU.2.le _)))
            (Real.rpow_nonneg (abs_nonneg _) _)
          have hlhs_nn : 0 ≤ W x * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ_k k x| ^ p :=
            mul_nonneg (mul_nonneg hW_x
              (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hxU.2.le _)))
              (Real.rpow_nonneg (abs_nonneg _) _)
          rw [Real.norm_of_nonneg hlhs_nn]
          exact mul_le_mul_of_nonneg_left hψk_le
            (mul_nonneg hW_x (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg hxU.2.le _)))
        · obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ x)
          refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
          have hk' : 2 / δ x < (k : ℝ) + 1 := hK.trans_le (by exact_mod_cast (by omega : K ≤ k + 1))
          have h2le : 2 ≤ δ x / ε k := by
            rw [show δ x / ε k = δ x * ((k : ℝ) + 1) by simp [ε, div_eq_mul_inv]]
            exact ((div_lt_iff₀' hxU.2).mp hk').le
          have hη1 : η (δ x / ε k) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ δ x / ε k - 1)
          simp [ψ_k, hU_sub hxU, hη1, F]
      have hB_lim : Tendsto bInt atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ in (U : Set E), (0 : ℝ) by simp]
        refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C₀) ^ p * F x)
          (fun k ↦ ?_) (hF_int.const_mul _)
          (fun k ↦ (ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ ?_)
          ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ ?_)
        · have hgrad_δ : ContinuousOn (∇ δ) U := ContinuousOn.comp
            ((toDual ℝ E).symm.continuous.continuousOn)
            ((hδ_diff.mono hU_sub).continuousOn_fderiv_of_isOpen U.isOpen (by norm_num))
            (Set.mapsTo_univ _ _)
          have h1 : ContinuousOn (fun x ↦ (ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x) U :=
            ((ψ.contDiff.continuous.continuousOn.mul
              (((hη_cd.continuous_deriv le_rfl).comp_continuousOn
                ((hδ_diff.continuousOn.mono hU_sub).div_const _)).div_const _))).smul hgrad_δ
          exact ((hW_cont.mono hU_sub).mul
            (h1.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)).aestronglyMeasurable
            U.isOpen.measurableSet
        · have hε_pos : 0 < ε k := by positivity
          have hW_x := hW_nonneg x (hU_sub hxU)
          rw [Real.norm_of_nonneg (mul_nonneg hW_x (Real.rpow_nonneg (norm_nonneg _) p))]
          by_cases hd0 : deriv η (δ x / ε k) = 0
          · have hF_nn : 0 ≤ F x := by
              dsimp only [F]
              exact mul_nonneg (mul_nonneg hW_x (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg hxU.2.le _))) (Real.rpow_nonneg (abs_nonneg _) _)
            simp only [hd0, zero_div, mul_zero, zero_smul, norm_zero, Real.zero_rpow hp0.ne']
            exact mul_nonneg (Real.rpow_nonneg (by linarith) p) hF_nn
          · have h12 : 1 ≤ δ x / ε k ∧ δ x / ε k ≤ 2 := by
              by_contra hnot
              exact hd0 (hderiv_zero (δ x / ε k) (by
                rcases lt_or_ge (δ x / ε k) 1 with h1 | h1
                · exact Or.inl h1
                · exact Or.inr (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)))
            have hinv : (ε k)⁻¹ ≤ 2 / δ x := by
              have hle2 : δ x ≤ 2 * ε k := (div_le_iff₀ hε_pos).mp h12.2
              rw [le_div_iff₀ hxU.2, inv_mul_eq_div, div_le_iff₀ hε_pos]; linarith
            have hB : ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖ ≤
                (2 * C₀) * (‖∇ δ x‖ / δ x) * |ψ x| := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hε_pos,
                div_eq_mul_inv]
              calc |ψ x| * (|deriv η (δ x / ε k)| * (ε k)⁻¹) * ‖∇ δ x‖
                  ≤ |ψ x| * (C₀ * (2 / δ x)) * ‖∇ δ x‖ := by gcongr; exact hC₀_bound _
                _ = (2 * C₀) * (‖∇ δ x‖ / δ x) * |ψ x| := by ring
            have hBp : ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖ ^ p ≤
                (2 * C₀) ^ p * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p := by
              calc ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖ ^ p
                  ≤ ((2 * C₀) * (‖∇ δ x‖ / δ x) * |ψ x|) ^ p :=
                    Real.rpow_le_rpow (norm_nonneg _) hB hp0.le
                _ = (2 * C₀) ^ p * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p := by
                    rw [Real.mul_rpow (mul_nonneg (by linarith) (div_nonneg (norm_nonneg _)
                        hxU.2.le)) (abs_nonneg _),
                      Real.mul_rpow (by linarith) (div_nonneg (norm_nonneg _) hxU.2.le),
                      Real.div_rpow (norm_nonneg _) hxU.2.le]
            calc W x * ‖(ψ x * (deriv η (δ x / ε k) / ε k)) • ∇ δ x‖ ^ p
                ≤ W x * ((2 * C₀) ^ p * (‖∇ δ x‖ ^ p / δ x ^ p) * |ψ x| ^ p) :=
                  mul_le_mul_of_nonneg_left hBp hW_x
              _ = (2 * C₀) ^ p * F x := by dsimp only [F]; ring
        · obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ x)
          refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
          have hk' : 2 / δ x < (k : ℝ) + 1 := hK.trans_le (by exact_mod_cast (by omega : K ≤ k + 1))
          have h2lt : 2 < δ x / ε k := by
            rw [show δ x / ε k = δ x * ((k : ℝ) + 1) by simp [ε, div_eq_mul_inv]]
            exact (div_lt_iff₀' hxU.2).mp hk'
          rw [show deriv η (δ x / ε k) = 0 from hderiv_zero _ (Or.inr h2lt)]
          simp [Real.zero_rpow hp0.ne']
      have hL := hLHS_lim.const_mul (1 / p ^ p)
      have hR := (tendsto_const_nhds (x := θ ^ (1 - p) *
        ∫ x in (Ω : Set E), W x * ‖∇ (ψ : E → ℝ) x‖ ^ p)).add (hB_lim.const_mul ((1 - θ) ^ (1 - p)))
      simpa using le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hstep)
    have hθ_seq : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) ^ (1 - p) *
        ∫ x in (Ω : Set E), W x * ‖∇ (ψ : E → ℝ) x‖ ^ p) atTop
        (𝓝 (∫ x in (Ω : Set E), W x * ‖∇ (ψ : E → ℝ) x‖ ^ p)) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).comp
            (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) ^ (1 - p)) atTop
          (𝓝 ((1 : ℝ) ^ (1 - p))) :=
        h1.rpow tendsto_const_nhds (Or.inl one_ne_zero)
      simpa using h2.mul_const _
    exact ge_of_tendsto hθ_seq (Eventually.of_forall fun m ↦ hθ_bound _
      (by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hlt1 : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith)
      (by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]))

end Papers.arxiv_2108_04522

end
