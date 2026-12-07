module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youhei Akimoto, "Saddle Point Optimization
   with Approximate Minimization Oracle", arXiv:2103.15985 (v2),
   https://arxiv.org/abs/2103.15985, DOI: https://doi.org/10.1145/3449639.3459266. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15985.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Calculus for Saddle Point Optimization

This module establishes the gradient, Hessian, and second-order convexity/concavity calculus
for Youhei Akimoto, *Saddle Point Optimization with Approximate Minimization Oracle*
(`arXiv:2103.15985v2`):

1. Partial gradient and Hessian block identities, symmetry (Schwarz's theorem), and continuity
   for `C²` functions on `ℝ^m × ℝ^n`.
2. Second-order characterization of strong convexity/concavity and strict saddle points.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2103_15985

open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder Topology RealInnerProductSpace ContDiff

public section

/-! ### Section 1: Gradient and Hessian Calculus for `C²` Functions -/

private lemma euclidean_sum_single {ℓ : ℕ} (v : EuclideanSpace ℝ (Fin ℓ)) :
    v = ∑ i : Fin ℓ, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The inner product with `gradX f (x, y)` equals the partial Fréchet derivative in `x`. -/
theorem inner_gradX_eq_fderiv {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪gradX f (x, y), v⟫ = fderiv ℝ (fun x' => f (x', y)) x v := by
  conv_rhs => rw [euclidean_sum_single v]
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, gradX_ofLp]

/-- The inner product with `gradY f (x, y)` equals the partial Fréchet derivative in `y`. -/
theorem inner_gradY_eq_fderiv {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪gradY f (x, y), w⟫ = fderiv ℝ (fun y' => f (x, y')) y w := by
  conv_rhs => rw [euclidean_sum_single w]
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, gradY_ofLp]

/-- Partial Fréchet derivative of `gradX` with respect to `x` equals multiplication by
`hessXX`. -/
theorem fderiv_gradX_x_eq_hessXX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x' => gradX f (x', y)) x v = WithLp.toLp 2 (hessXX f (x, y) *ᵥ v.ofLp) := by
  ext i
  conv_lhs => rw [euclidean_sum_single v]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, hessXX_apply, Finset.sum_apply, mul_comm]

/-- Partial Fréchet derivative of `gradX` with respect to `y` equals multiplication by
`hessXY`. -/
theorem fderiv_gradX_y_eq_hessXY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y' => gradX f (x, y')) y w = WithLp.toLp 2 (hessXY f (x, y) *ᵥ w.ofLp) := by
  ext i
  conv_lhs => rw [euclidean_sum_single w]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, hessXY_apply, Finset.sum_apply, mul_comm]

/-- Partial Fréchet derivative of `gradY` with respect to `x` equals multiplication by
`hessYX`. -/
theorem fderiv_gradY_x_eq_hessYX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x' => gradY f (x', y)) x v = WithLp.toLp 2 (hessYX f (x, y) *ᵥ v.ofLp) := by
  ext i
  conv_lhs => rw [euclidean_sum_single v]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, hessYX_apply, Finset.sum_apply, mul_comm]

/-- Partial Fréchet derivative of `gradY` with respect to `y` equals multiplication by
`hessYY`. -/
theorem fderiv_gradY_y_eq_hessYY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y' => gradY f (x, y')) y w = WithLp.toLp 2 (hessYY f (x, y) *ᵥ w.ofLp) := by
  ext i
  conv_lhs => rw [euclidean_sum_single w]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, hessYY_apply, Finset.sum_apply, mul_comm]

private lemma fderiv_partial_x_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x' => f (x', p.2)) p.1 v = fderiv ℝ f p (v, 0) := by
  have h1 : HasFDerivAt (fun x' => (x', p.2))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h2 : HasFDerivAt (fun x' => f (x', p.2))
      ((fderiv ℝ f p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) p.1 :=
    hf.hasFDerivAt.comp p.1 h1
  rw [h2.fderiv]
  rfl

private lemma fderiv_partial_y_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y' => f (p.1, y')) p.2 w = fderiv ℝ f p (0, w) := by
  have h1 : HasFDerivAt (fun y' => (p.1, y'))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h2 : HasFDerivAt (fun y' => f (p.1, y'))
      ((fderiv ℝ f p).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) p.2 :=
    hf.hasFDerivAt.comp p.2 h1
  rw [h2.fderiv]
  rfl

private lemma gradX_ofLp_eventuallyEq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (i : Fin m) :
    (fun q => (gradX f q).ofLp i) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f q (EuclideanSpace.single i (1 : ℝ), 0)) := by
  filter_upwards [hf.eventually (by simp)] with q hq
  rw [gradX_ofLp, fderiv_partial_x_eq (hq.differentiableAt (by decide))]

private lemma gradY_ofLp_eventuallyEq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (j : Fin n) :
    (fun q => (gradY f q).ofLp j) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f q (0, EuclideanSpace.single j (1 : ℝ))) := by
  filter_upwards [hf.eventually (by simp)] with q hq
  rw [gradY_ofLp, fderiv_partial_y_eq (hq.differentiableAt (by decide))]

private lemma contDiffAt_fderiv_of_two {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (fderiv ℝ f) p :=
  hf.fderiv_right (m := 1) (by decide)

/-- If `f` is `C²` at `p`, then `gradX f` is `C¹` at `p`. -/
theorem contDiffAt_gradX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (gradX f) p := by
  have h1 := contDiffAt_fderiv_of_two hf
  have hcoord : ∀ i : Fin m, ContDiffAt ℝ 1 (fun q => (gradX f q).ofLp i) p := by
    intro i
    have hev : ContDiffAt ℝ 1
        (fun q => fderiv ℝ f q (EuclideanSpace.single i (1 : ℝ), 0)) p :=
      h1.clm_apply contDiffAt_const
    exact hev.congr_of_eventuallyEq (gradX_ofLp_eventuallyEq hf i)
  have hpi : ContDiffAt ℝ 1 (fun q => (gradX f q).ofLp) p :=
    contDiffAt_pi.mpr hcoord
  exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    p hpi

/-- If `f` is `C²` at `p`, then `gradY f` is `C¹` at `p`. -/
theorem contDiffAt_gradY {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (gradY f) p := by
  have h1 := contDiffAt_fderiv_of_two hf
  have hcoord : ∀ j : Fin n, ContDiffAt ℝ 1 (fun q => (gradY f q).ofLp j) p := by
    intro j
    have hev : ContDiffAt ℝ 1
        (fun q => fderiv ℝ f q (0, EuclideanSpace.single j (1 : ℝ))) p :=
      h1.clm_apply contDiffAt_const
    exact hev.congr_of_eventuallyEq (gradY_ofLp_eventuallyEq hf j)
  have hpi : ContDiffAt ℝ 1 (fun q => (gradY f q).ofLp) p :=
    contDiffAt_pi.mpr hcoord
  exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    p hpi

private lemma fderiv_coord_comp {ℓ k : ℕ}
    {g : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin ℓ)} (hg : DifferentiableAt ℝ g z) (i : Fin k)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    (fderiv ℝ g z v).ofLp i = fderiv ℝ (fun z' => (g z').ofLp i) z v := by
  let proj : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasFDerivAt (fun z' => (g z').ofLp i) (proj.comp (fderiv ℝ g z)) z :=
    proj.hasFDerivAt.comp z hg.hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma hessXX_eq_sndFDeriv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (i j : Fin m) :
    hessXX f p i j =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single j (1 : ℝ), 0)
        (EuclideanSpace.single i (1 : ℝ), 0) := by
  rw [hessXX_apply]
  have hg : DifferentiableAt ℝ (fun x' => gradX f (x', p.2)) p.1 := by
    have h1 := (contDiffAt_gradX hf).differentiableAt (by decide)
    exact h1.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  rw [fderiv_coord_comp hg i]
  have hev : (fun x' => (gradX f (x', p.2)).ofLp i) =ᶠ[𝓝 p.1]
      (fun x' => fderiv ℝ f (x', p.2) (EuclideanSpace.single i (1 : ℝ), 0)) := by
    have hcont : ContinuousAt (fun x' => (x', p.2)) p.1 :=
      continuousAt_id.prodMk continuousAt_const
    exact hcont.eventually (gradX_ofLp_eventuallyEq hf i)
  rw [hev.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiffAt_fderiv_of_two hf).differentiableAt (by decide)
  have hcomp : HasFDerivAt
      (fun x' => fderiv ℝ f (x', p.2) (EuclideanSpace.single i (1 : ℝ), 0))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).comp
        ((fderiv ℝ (fderiv ℝ f) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))))
      p.1 := by
    have h1 : HasFDerivAt (fun x' => (x', p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).hasFDerivAt.comp
      p.1 (hfd.hasFDerivAt.comp p.1 h1)
  rw [hcomp.fderiv]
  rfl

private lemma hessXY_eq_sndFDeriv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (i : Fin m) (j : Fin n) :
    hessXY f p i j =
      fderiv ℝ (fderiv ℝ f) p (0, EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ), 0) := by
  rw [hessXY_apply]
  have hg : DifferentiableAt ℝ (fun y' => gradX f (p.1, y')) p.2 := by
    have h1 := (contDiffAt_gradX hf).differentiableAt (by decide)
    exact h1.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  rw [fderiv_coord_comp hg i]
  have hev : (fun y' => (gradX f (p.1, y')).ofLp i) =ᶠ[𝓝 p.2]
      (fun y' => fderiv ℝ f (p.1, y') (EuclideanSpace.single i (1 : ℝ), 0)) := by
    have hcont : ContinuousAt (fun y' => (p.1, y')) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    exact hcont.eventually (gradX_ofLp_eventuallyEq hf i)
  rw [hev.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiffAt_fderiv_of_two hf).differentiableAt (by decide)
  have hcomp : HasFDerivAt
      (fun y' => fderiv ℝ f (p.1, y') (EuclideanSpace.single i (1 : ℝ), 0))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).comp
        ((fderiv ℝ (fderiv ℝ f) p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))))
      p.2 := by
    have h1 : HasFDerivAt (fun y' => (p.1, y'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).hasFDerivAt.comp
      p.2 (hfd.hasFDerivAt.comp p.2 h1)
  rw [hcomp.fderiv]
  rfl

private lemma hessYX_eq_sndFDeriv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (i : Fin n) (j : Fin m) :
    hessYX f p i j =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single j (1 : ℝ), 0)
        (0, EuclideanSpace.single i (1 : ℝ)) := by
  rw [hessYX_apply]
  have hg : DifferentiableAt ℝ (fun x' => gradY f (x', p.2)) p.1 := by
    have h1 := (contDiffAt_gradY hf).differentiableAt (by decide)
    exact h1.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  rw [fderiv_coord_comp hg i]
  have hev : (fun x' => (gradY f (x', p.2)).ofLp i) =ᶠ[𝓝 p.1]
      (fun x' => fderiv ℝ f (x', p.2) (0, EuclideanSpace.single i (1 : ℝ))) := by
    have hcont : ContinuousAt (fun x' => (x', p.2)) p.1 :=
      continuousAt_id.prodMk continuousAt_const
    exact hcont.eventually (gradY_ofLp_eventuallyEq hf i)
  rw [hev.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiffAt_fderiv_of_two hf).differentiableAt (by decide)
  have hcomp : HasFDerivAt
      (fun x' => fderiv ℝ f (x', p.2) (0, EuclideanSpace.single i (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i (1 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ f) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))))
      p.1 := by
    have h1 : HasFDerivAt (fun x' => (x', p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
      p.1 (hfd.hasFDerivAt.comp p.1 h1)
  rw [hcomp.fderiv]
  rfl

private lemma hessYY_eq_sndFDeriv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    hessYY f p i j =
      fderiv ℝ (fderiv ℝ f) p (0, EuclideanSpace.single j (1 : ℝ))
        (0, EuclideanSpace.single i (1 : ℝ)) := by
  rw [hessYY_apply]
  have hg : DifferentiableAt ℝ (fun y' => gradY f (p.1, y')) p.2 := by
    have h1 := (contDiffAt_gradY hf).differentiableAt (by decide)
    exact h1.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  rw [fderiv_coord_comp hg i]
  have hev : (fun y' => (gradY f (p.1, y')).ofLp i) =ᶠ[𝓝 p.2]
      (fun y' => fderiv ℝ f (p.1, y') (0, EuclideanSpace.single i (1 : ℝ))) := by
    have hcont : ContinuousAt (fun y' => (p.1, y')) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    exact hcont.eventually (gradY_ofLp_eventuallyEq hf i)
  rw [hev.fderiv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiffAt_fderiv_of_two hf).differentiableAt (by decide)
  have hcomp : HasFDerivAt
      (fun y' => fderiv ℝ f (p.1, y') (0, EuclideanSpace.single i (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i (1 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ f) p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))))
      p.2 := by
    have h1 : HasFDerivAt (fun y' => (p.1, y'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
      p.2 (hfd.hasFDerivAt.comp p.2 h1)
  rw [hcomp.fderiv]
  rfl

/-- Symmetry of the `x,x`-Hessian block for `C²` functions (Schwarz's theorem). -/
theorem hessXX_isHermitian {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    (hessXX f p).IsHermitian := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  rw [hessXX_eq_sndFDeriv hf j i, hessXX_eq_sndFDeriv hf i j]
  exact hsymm.eq _ _

/-- Symmetry of the `y,y`-Hessian block for `C²` functions (Schwarz's theorem). -/
theorem hessYY_isHermitian {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    (hessYY f p).IsHermitian := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  rw [hessYY_eq_sndFDeriv hf j i, hessYY_eq_sndFDeriv hf i j]
  exact hsymm.eq _ _

/-- Equality `(H_{x,y})ᵀ = H_{y,x}` for `C²` functions (Schwarz's theorem). -/
theorem hessXY_transpose_eq_hessYX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    (hessXY f p)ᵀ = hessYX f p := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [transpose_apply]
  rw [hessXY_eq_sndFDeriv hf j i, hessYX_eq_sndFDeriv hf i j]
  exact hsymm.eq _ _

private lemma continuousAt_sndFDeriv_eval {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p)
    (u v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun q => fderiv ℝ (fderiv ℝ f) q u v) p := by
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    ((contDiffAt_fderiv_of_two hf).fderiv_right (m := 0) (by decide)).continuousAt
  have h1 : ContinuousAt (fun q => fderiv ℝ (fderiv ℝ f) q u) p :=
    (ContinuousLinearMap.apply ℝ _ u).continuous.continuousAt.comp hcont
  exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp h1

private lemma continuousAt_matrix_of_entries {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {M : X → Matrix (Fin k) (Fin l) ℝ} {p : X}
    (h : ∀ i j, ContinuousAt (fun q => M q i j) p) :
    ContinuousAt M p :=
  (continuousAt_pi (f := fun q i => fun j => M q i j)).mpr fun i =>
    (continuousAt_pi (f := fun q j => M q i j)).mpr (h i)

/-- Continuity of `hessXX f` at `p` when `f` is `C²` at `p`. -/
theorem continuousAt_hessXX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContinuousAt (hessXX f) p := by
  refine continuousAt_matrix_of_entries fun i j => ?_
  have hcont := continuousAt_sndFDeriv_eval hf
    (EuclideanSpace.single j (1 : ℝ), 0) (EuclideanSpace.single i (1 : ℝ), 0)
  refine hcont.congr ?_
  filter_upwards [hf.eventually (by simp)] with q hq
  exact (hessXX_eq_sndFDeriv hq i j).symm

/-- Continuity of `hessXY f` at `p` when `f` is `C²` at `p`. -/
theorem continuousAt_hessXY {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContinuousAt (hessXY f) p := by
  refine continuousAt_matrix_of_entries fun i j => ?_
  have hcont := continuousAt_sndFDeriv_eval hf
    (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0)
  refine hcont.congr ?_
  filter_upwards [hf.eventually (by simp)] with q hq
  exact (hessXY_eq_sndFDeriv hq i j).symm

/-- Continuity of `hessYX f` at `p` when `f` is `C²` at `p`. -/
theorem continuousAt_hessYX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContinuousAt (hessYX f) p := by
  refine continuousAt_matrix_of_entries fun i j => ?_
  have hcont := continuousAt_sndFDeriv_eval hf
    (EuclideanSpace.single j (1 : ℝ), 0) (0, EuclideanSpace.single i (1 : ℝ))
  refine hcont.congr ?_
  filter_upwards [hf.eventually (by simp)] with q hq
  exact (hessYX_eq_sndFDeriv hq i j).symm

/-- Continuity of `hessYY f` at `p` when `f` is `C²` at `p`. -/
theorem continuousAt_hessYY {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) :
    ContinuousAt (hessYY f) p := by
  refine continuousAt_matrix_of_entries fun i j => ?_
  have hcont := continuousAt_sndFDeriv_eval hf
    (0, EuclideanSpace.single j (1 : ℝ)) (0, EuclideanSpace.single i (1 : ℝ))
  refine hcont.congr ?_
  filter_upwards [hf.eventually (by simp)] with q hq
  exact (hessYY_eq_sndFDeriv hq i j).symm

/-! ### Section 2: Strong Convexity/Concavity and Second-Order Conditions -/

private lemma line_sub_quad_hasDerivAt {ℓ : ℕ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {z v : EuclideanSpace ℝ (Fin ℓ)} {μ t : ℝ}
    (hg : DifferentiableAt ℝ g (z + t • v)) :
    HasDerivAt (fun s : ℝ => g (z + s • v) - (μ / 2) * ‖z + s • v‖ ^ 2)
      (fderiv ℝ g (z + t • v) v - μ * (⟪z, v⟫ + t * ‖v‖ ^ 2)) t := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have hg_d : HasDerivAt (fun s : ℝ => g (z + s • v)) (fderiv ℝ g (z + t • v) v) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hline
  have hnorm_eq : (fun s : ℝ => (μ / 2) * ‖z + s • v‖ ^ 2) =
      (fun s : ℝ => (μ / 2) * (‖z‖ ^ 2 + 2 * s * ⟪z, v⟫ + s ^ 2 * ‖v‖ ^ 2)) := by
    ext s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_d : HasDerivAt (fun s : ℝ => (μ / 2) * ‖z + s • v‖ ^ 2)
      (μ * (⟪z, v⟫ + t * ‖v‖ ^ 2)) t := by
    rw [hnorm_eq]
    have h1 : HasDerivAt (fun s : ℝ => ‖z‖ ^ 2 + 2 * s * ⟪z, v⟫ + s ^ 2 * ‖v‖ ^ 2)
        (0 + 2 * 1 * ⟪z, v⟫ + (2 * t ^ (2 - 1)) * ‖v‖ ^ 2) t :=
      ((hasDerivAt_const t _).add (((hasDerivAt_id t).const_mul 2).mul_const _)).add
        ((hasDerivAt_pow 2 t).mul_const _)
    convert h1.const_mul (μ / 2) using 1
    ring
  exact hg_d.sub hnorm_d

private lemma line_fderiv_sub_hasDerivAt {ℓ : ℕ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {z v : EuclideanSpace ℝ (Fin ℓ)} {μ t : ℝ}
    (hg : ContDiffAt ℝ 2 g (z + t • v)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ g (z + s • v) v - μ * (⟪z, v⟫ + s * ‖v‖ ^ 2))
      (fderiv ℝ (fderiv ℝ g) (z + t • v) v v - μ * ‖v‖ ^ 2) t := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (z + t • v) :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (z + s • v) v)
      (fderiv ℝ (fderiv ℝ g) (z + t • v) v v) t := by
    have hcomp :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (z + t • v) hfd_diff.hasFDerivAt
    exact hcomp.comp_hasDerivAt t hline
  have h2 : HasDerivAt (fun s : ℝ => μ * (⟪z, v⟫ + s * ‖v‖ ^ 2)) (μ * ‖v‖ ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ => ⟪z, v⟫ + s * ‖v‖ ^ 2) (0 + 1 * ‖v‖ ^ 2) t :=
      (hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)
    convert hlin.const_mul μ using 1
    ring
  exact h1.sub h2

private lemma second_deriv_nonneg_of_convexOn_line {φ φ' : ℝ → ℝ} {φ'' : ℝ} {ε : ℝ}
    (hε : 0 < ε) (hconv : ConvexOn ℝ (Set.Ioo (-ε) ε) φ)
    (hφ' : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (φ' t) t)
    (hφ'' : HasDerivAt φ' φ'' 0) :
    0 ≤ φ'' := by
  have hslope_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope φ' 0 t := by
    have hmem : Set.Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
    filter_upwards [hmem] with t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
    have ht_mem : t ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.1], ht.2⟩
    have h1 : φ' 0 ≤ slope φ 0 t :=
      hconv.le_slope_of_hasDerivAt h0_mem ht_mem ht.1 (hφ' 0 h0_mem)
    have h2 : slope φ 0 t ≤ φ' t :=
      hconv.slope_le_of_hasDerivAt h0_mem ht_mem ht.1 (hφ' t ht_mem)
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (h1.trans h2)) ht.1.le
  have htend : Tendsto (slope φ' 0) (𝓝[>] (0 : ℝ)) (𝓝 φ'') :=
    (hasDerivAt_iff_tendsto_slope.mp hφ'').mono_left (nhdsWithin_mono 0 (fun _ h => ne_of_gt h))
  exact ge_of_tendsto htend hslope_nonneg

private lemma directional_quad_ge_mu {ℓ : ℕ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin ℓ))} {z : EuclideanSpace ℝ (Fin ℓ)} {μ : ℝ}
    (hg : ContDiffAt ℝ 2 g z) (hE : IsOpen E) (hz : z ∈ E) (hμ : StrongConvexOn E μ g)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) z v v := by
  let ψ : EuclideanSpace ℝ (Fin ℓ) → ℝ := fun u => g u - (μ / 2) * ‖u‖ ^ 2
  have hψ_conv : ConvexOn ℝ E ψ := strongConvexOn_iff_convex.mp hμ
  have hline_cont : Continuous (fun t : ℝ => z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre_open : IsOpen ((fun t : ℝ => z + t • v) ⁻¹' E) := hE.preimage hline_cont
  have h0_pre : (0 : ℝ) ∈ (fun t : ℝ => z + t • v) ⁻¹' E := by simpa using hz
  have hdiff_ev : ∀ᶠ u in 𝓝 z, DifferentiableAt ℝ g u := by
    filter_upwards [hg.eventually (by simp)] with u hu
    exact hu.differentiableAt (by decide)
  have hnhds : {t : ℝ | z + t • v ∈ E ∧ DifferentiableAt ℝ g (z + t • v)} ∈ 𝓝 (0 : ℝ) := by
    have h1 : (fun t : ℝ => z + t • v) ⁻¹' E ∈ 𝓝 (0 : ℝ) := hpre_open.mem_nhds h0_pre
    have h2 : {t : ℝ | DifferentiableAt ℝ g (z + t • v)} ∈ 𝓝 (0 : ℝ) := by
      have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
        simpa [ContinuousAt] using hline_cont.continuousAt (x := 0)
      exact hc.eventually hdiff_ev
    exact Filter.inter_mem h1 h2
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  let φ : ℝ → ℝ := fun t => ψ (z + t • v)
  let φ' : ℝ → ℝ := fun t => fderiv ℝ g (z + t • v) v - μ * (⟪z, v⟫ + t * ‖v‖ ^ 2)
  have hIoo_sub : ∀ t ∈ Set.Ioo (-ε) ε, z + t • v ∈ E ∧ DifferentiableAt ℝ g (z + t • v) := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hφ_conv : ConvexOn ℝ (Set.Ioo (-ε) ε) φ := by
    refine ⟨convex_Ioo (-ε) ε, ?_⟩
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hlin : z + (a * t₁ + b * t₂) • v = a • (z + t₁ • v) + b • (z + t₂ • v) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, add_right_comm (a • z),
        ← add_smul, hab, one_smul, add_assoc, ← add_smul]
    change ψ (z + (a * t₁ + b * t₂) • v) ≤ a * ψ (z + t₁ • v) + b * ψ (z + t₂ • v)
    rw [hlin]
    exact hψ_conv.2 (hIoo_sub t₁ ht₁).1 (hIoo_sub t₂ ht₂).1 ha hb hab
  have hφ_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (φ' t) t :=
    fun t ht => line_sub_quad_hasDerivAt (hIoo_sub t ht).2
  have hφ'_deriv : HasDerivAt φ' (fderiv ℝ (fderiv ℝ g) z v v - μ * ‖v‖ ^ 2) 0 := by
    have hg0 : ContDiffAt ℝ 2 g (z + (0 : ℝ) • v) := by simpa using hg
    simpa using line_fderiv_sub_hasDerivAt (μ := μ) hg0
  have hnonneg := second_deriv_nonneg_of_convexOn_line hε hφ_conv hφ_deriv hφ'_deriv
  linarith

private lemma quadForm_hessXX_eq_sndFDeriv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (v : EuclideanSpace ℝ (Fin m)) :
    v.ofLp ⬝ᵥ (hessXX f (x, y) *ᵥ v.ofLp) =
      fderiv ℝ (fderiv ℝ (fun x' => f (x', y))) x v v := by
  have hslice : ContDiffAt ℝ 2 (fun x' => f (x', y)) x :=
    hf.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hgrad_eq : (fun x' => fderiv ℝ (fun x'' => f (x'', y)) x' v) =
      (fun x' => ⟪gradX f (x', y), v⟫) := by
    ext x'
    exact (inner_gradX_eq_fderiv f x' y v).symm
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun x' => f (x', y))) x :=
    (hslice.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h1 : fderiv ℝ (fderiv ℝ (fun x' => f (x', y))) x v v =
      fderiv ℝ (fun x' => fderiv ℝ (fun x'' => f (x'', y)) x' v) x v := by
    have hc : HasFDerivAt (fun x' => fderiv ℝ (fun x'' => f (x'', y)) x' v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ (fun x' => f (x', y))) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_diff.hasFDerivAt
    exact (DFunLike.congr_fun hc.fderiv v).symm
  rw [h1, hgrad_eq]
  have hgx_diff : DifferentiableAt ℝ (fun x' => gradX f (x', y)) x :=
    ((contDiffAt_gradX hf).differentiableAt (by decide)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have h2 : HasFDerivAt (fun x' => (innerSL ℝ v) (gradX f (x', y)))
      ((innerSL ℝ v).comp (fderiv ℝ (fun x' => gradX f (x', y)) x)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x hgx_diff.hasFDerivAt
  have h4 : (fun x' => ⟪gradX f (x', y), v⟫) = (fun x' => (innerSL ℝ v) (gradX f (x', y))) := by
    ext x'
    simp [real_inner_comm]
  rw [h4, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, fderiv_gradX_x_eq_hessXX]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma quadForm_hessYY_eq_sndFDeriv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (w : EuclideanSpace ℝ (Fin n)) :
    w.ofLp ⬝ᵥ (hessYY f (x, y) *ᵥ w.ofLp) =
      fderiv ℝ (fderiv ℝ (fun y' => f (x, y'))) y w w := by
  have hslice : ContDiffAt ℝ 2 (fun y' => f (x, y')) y :=
    hf.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hgrad_eq : (fun y' => fderiv ℝ (fun y'' => f (x, y'')) y' w) =
      (fun y' => ⟪gradY f (x, y'), w⟫) := by
    ext y'
    exact (inner_gradY_eq_fderiv f x y' w).symm
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun y' => f (x, y'))) y :=
    (hslice.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h1 : fderiv ℝ (fderiv ℝ (fun y' => f (x, y'))) y w w =
      fderiv ℝ (fun y' => fderiv ℝ (fun y'' => f (x, y'')) y' w) y w := by
    have hc : HasFDerivAt (fun y' => fderiv ℝ (fun y'' => f (x, y'')) y' w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp
          (fderiv ℝ (fderiv ℝ (fun y' => f (x, y'))) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y hfd_diff.hasFDerivAt
    exact (DFunLike.congr_fun hc.fderiv w).symm
  rw [h1, hgrad_eq]
  have hgy_diff : DifferentiableAt ℝ (fun y' => gradY f (x, y')) y :=
    ((contDiffAt_gradY hf).differentiableAt (by decide)).comp y
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have h2 : HasFDerivAt (fun y' => (innerSL ℝ w) (gradY f (x, y')))
      ((innerSL ℝ w).comp (fderiv ℝ (fun y' => gradY f (x, y')) y)) y :=
    (innerSL ℝ w).hasFDerivAt.comp y hgy_diff.hasFDerivAt
  have h4 : (fun y' => ⟪gradY f (x, y'), w⟫) = (fun y' => (innerSL ℝ w) (gradY f (x, y'))) := by
    ext y'
    simp [real_inner_comm]
  rw [h4, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, fderiv_gradY_y_eq_hessYY]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Second-order lower bound on `hessXX` from strong convexity in `x`. -/
theorem hessXX_ge_mu_of_strongConvexOn {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hEx : IsOpen Ex) (hx : x ∈ Ex)
    (hμ : StrongConvexOn Ex μ (fun x' => f (x', y))) (v : EuclideanSpace ℝ (Fin m)) :
    μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessXX f (x, y) *ᵥ v.ofLp) := by
  have hslice : ContDiffAt ℝ 2 (fun x' => f (x', y)) x :=
    hf.comp x (contDiffAt_id.prodMk contDiffAt_const)
  rw [quadForm_hessXX_eq_sndFDeriv hf v]
  exact directional_quad_ge_mu hslice hEx hx hμ v

/-- Positive definiteness of `hessXX` from `μ`-strong convexity with `μ > 0`. -/
theorem hessXX_posDef_of_strongConvexOn {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hEx : IsOpen Ex) (hx : x ∈ Ex)
    (hμ_pos : 0 < μ) (hμ : StrongConvexOn Ex μ (fun x' => f (x', y))) :
    (hessXX f (x, y)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hessXX_isHermitian hf) ?_
  intro u hu
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
  have hv : v ≠ 0 := by
    intro h
    apply hu
    have := congrArg WithLp.ofLp h
    simpa [v] using this
  have hge := hessXX_ge_mu_of_strongConvexOn hf hEx hx hμ v
  have hpos : 0 < μ * ‖v‖ ^ 2 := mul_pos hμ_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
  simpa [v] using lt_of_lt_of_le hpos hge

/-- Second-order lower bound on `-hessYY` from strong concavity in `y`. -/
theorem neg_hessYY_ge_mu_of_strongConcaveOn {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ey : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hEy : IsOpen Ey) (hy : y ∈ Ey)
    (hμ : StrongConcaveOn Ey μ (fun y' => f (x, y'))) (w : EuclideanSpace ℝ (Fin n)) :
    μ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ ((-hessYY f (x, y)) *ᵥ w.ofLp) := by
  have hslice : ContDiffAt ℝ 2 (fun y' => -f (x, y')) y :=
    (hf.comp y (contDiffAt_const.prodMk contDiffAt_id)).neg
  have hconv : StrongConvexOn Ey μ (fun y' => -f (x, y')) := hμ.neg
  have hge := directional_quad_ge_mu hslice hEy hy hconv w
  have hneg : fderiv ℝ (fderiv ℝ (fun y' => -f (x, y'))) y w w =
      -fderiv ℝ (fderiv ℝ (fun y' => f (x, y'))) y w w := by
    have hf1 : fderiv ℝ (fun y' => -f (x, y')) = -(fderiv ℝ (fun y'' => f (x, y''))) := by
      ext y' u
      exact DFunLike.congr_fun
        (fderiv_fun_neg (f := fun y'' => f (x, y'')) (x := y')) u
    rw [hf1, fderiv_neg]
    simp
  rw [hneg, ← quadForm_hessYY_eq_sndFDeriv hf w] at hge
  simpa [Matrix.neg_mulVec, dotProduct_neg] using hge

/-- Positive definiteness of `-hessYY` from `μ`-strong concavity with `μ > 0`. -/
theorem neg_hessYY_posDef_of_strongConcaveOn {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ey : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hEy : IsOpen Ey) (hy : y ∈ Ey)
    (hμ_pos : 0 < μ) (hμ : StrongConcaveOn Ey μ (fun y' => f (x, y'))) :
    (-hessYY f (x, y)).PosDef := by
  have hherm : (-hessYY f (x, y)).IsHermitian := (hessYY_isHermitian hf).neg
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro u hu
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have hw : w ≠ 0 := by
    intro h
    apply hu
    have := congrArg WithLp.ofLp h
    simpa [w] using this
  have hge := neg_hessYY_ge_mu_of_strongConcaveOn hf hEy hy hμ w
  have hpos : 0 < μ * ‖w‖ ^ 2 := mul_pos hμ_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
  simpa [w] using lt_of_lt_of_le hpos hge

/-- A local saddle point of a `C²` locally strongly convex–concave function satisfies the
second-order strict saddle point condition `IsStrictC2SaddlePoint`. -/
theorem isStrictC2SaddlePoint_of_localSaddlePoint {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hsad : IsLocalSaddlePoint f xStar yStar)
    (hscc : IsLocallyStrongConvexConcave f xStar yStar) :
    IsStrictC2SaddlePoint f xStar yStar := by
  rcases hsad with ⟨Ex, Ey, hEx_nhds, hEy_nhds, hmin_sad⟩
  rcases hscc with
    ⟨Ex', Ey', μ, hEx'_open, hEy'_open, _, _, hxStar', hyStar', hμ_pos, hconv, hconc⟩
  have hxStar_mem : xStar ∈ Ex := mem_of_mem_nhds hEx_nhds
  have hyStar_mem : yStar ∈ Ey := mem_of_mem_nhds hEy_nhds
  have hmin : IsLocalMin (fun x' => f (x', yStar)) xStar := by
    filter_upwards [hEx_nhds] with x hx
    exact hmin_sad x hx yStar hyStar_mem
  have hmax : IsLocalMax (fun y' => f (xStar, y')) yStar := by
    filter_upwards [hEy_nhds] with y hy
    exact hmin_sad xStar hxStar_mem y hy
  have hgx : gradX f (xStar, yStar) = 0 := by
    ext i
    rw [gradX_ofLp, hmin.fderiv_eq_zero]
    rfl
  have hgy : gradY f (xStar, yStar) = 0 := by
    ext j
    rw [gradY_ofLp, hmax.fderiv_eq_zero]
    rfl
  have hHxx := hessXX_posDef_of_strongConvexOn hf hEx'_open hxStar' hμ_pos (hconv yStar hyStar')
  have hHyy := neg_hessYY_posDef_of_strongConcaveOn hf hEy'_open hyStar' hμ_pos
    (hconc xStar hxStar')
  exact ⟨hgx, hgy, hHxx, hHyy⟩

/-- A global saddle point of a globally strongly convex–concave function is a strict global
saddle point. -/
theorem isStrictGlobalSaddlePoint_of_global {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hsad : IsGlobalSaddlePoint f xStar yStar)
    (hscc : IsStrongConvexConcave μ f) :
    IsStrictGlobalSaddlePoint f xStar yStar := by
  rcases hscc with ⟨hμ_pos, hconv, hconc⟩
  constructor
  · intro x hx
    have hsc : StrictConvexOn ℝ Set.univ (fun x' => f (x', yStar)) :=
      (hconv yStar (Set.mem_univ yStar)).strictConvexOn hμ_pos
    have hlt := hsc.2 (Set.mem_univ xStar) (Set.mem_univ x) hx.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle : f (xStar, yStar) ≤ f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • x, yStar) :=
      hsad _ (Set.mem_univ _) yStar (Set.mem_univ _)
    simp only [smul_eq_mul] at hlt
    linarith
  · intro y hy
    have hsc : StrictConcaveOn ℝ Set.univ (fun y' => f (xStar, y')) :=
      (hconc xStar (Set.mem_univ xStar)).strictConcaveOn hμ_pos
    have hlt := hsc.2 (Set.mem_univ yStar) (Set.mem_univ y) hy.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle : f (xStar, (1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • y) ≤ f (xStar, yStar) :=
      hsad xStar (Set.mem_univ _) _ (Set.mem_univ _)
    simp only [smul_eq_mul] at hlt
    linarith

/-- A global saddle point of a `C²` globally strongly convex–concave function satisfies
`IsStrictC2SaddlePoint`. -/
theorem isStrictC2SaddlePoint_of_global {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hsad : IsGlobalSaddlePoint f xStar yStar)
    (hscc : IsStrongConvexConcave μ f) :
    IsStrictC2SaddlePoint f xStar yStar := by
  refine isStrictC2SaddlePoint_of_localSaddlePoint hf.contDiffAt ?_ ?_
  · exact ⟨Set.univ, Set.univ, Filter.univ_mem, Filter.univ_mem, hsad⟩
  · exact ⟨Set.univ, Set.univ, μ, isOpen_univ, isOpen_univ, convex_univ, convex_univ,
      Set.mem_univ xStar, Set.mem_univ yStar, hscc⟩

private lemma strongConvexOn_of_sndFDeriv_ge_mu {ℓ : ℕ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin ℓ))} {μ : ℝ}
    (hE : Convex ℝ E) (hg : ∀ z ∈ E, ContDiffAt ℝ 2 g z)
    (hH : ∀ z ∈ E, ∀ v : EuclideanSpace ℝ (Fin ℓ), μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) z v v) :
    StrongConvexOn E μ g := by
  rw [strongConvexOn_iff_convex, convexOn_iff_forall_pos]
  refine ⟨hE, fun x₁ hx₁ x₂ hx₂ a b ha hb hab => ?_⟩
  let v : EuclideanSpace ℝ (Fin ℓ) := x₂ - x₁
  let φ : ℝ → ℝ := fun t => g (x₁ + t • v) - (μ / 2) * ‖x₁ + t • v‖ ^ 2
  let φ' : ℝ → ℝ := fun t => fderiv ℝ g (x₁ + t • v) v - μ * (⟪x₁, v⟫ + t * ‖v‖ ^ 2)
  let φ'' : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ g) (x₁ + t • v) v v - μ * ‖v‖ ^ 2
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₁ + t • v ∈ E := by
    intro t ht
    have hlin : x₁ + t • v = (1 - t) • x₁ + t • x₂ := by
      simp only [v, smul_sub, sub_smul, one_smul]
      abel
    rw [hlin]
    exact hE hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht =>
    line_sub_quad_hasDerivAt ((hg _ (hmem t ht)).differentiableAt (by decide))
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hderiv1 t ht).continuousAt.continuousWithinAt
  have hderiv1' : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (φ' t) (interior (Set.Icc (0 : ℝ) 1)) t :=
    fun t ht => (hderiv1 t (interior_subset ht)).hasDerivWithinAt
  have hderiv2' : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt φ' (φ'' t) (interior (Set.Icc (0 : ℝ) 1)) t :=
    fun t ht => (line_fderiv_sub_hasDerivAt (hg _ (hmem t (interior_subset ht)))).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ φ'' t :=
    fun t ht => sub_nonneg.mpr (hH _ (hmem t (interior_subset ht)) v)
  have hconv_line : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont hderiv1' hderiv2' hnonneg
  have hineq := hconv_line.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) ha.le hb.le hab
  have h0 : φ 0 = g x₁ - (μ / 2) * ‖x₁‖ ^ 2 := by simp [φ]
  have h1 : φ 1 = g x₂ - (μ / 2) * ‖x₂‖ ^ 2 := by simp [φ, v]
  have hb_eq : x₁ + (a * 0 + b * 1) • v = a • x₁ + b • x₂ := by
    simp only [mul_zero, mul_one, zero_add, v, smul_sub]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, sub_smul, one_smul]
    abel
  have hab_val : φ (a * 0 + b * 1) =
      g (a • x₁ + b • x₂) - (μ / 2) * ‖a • x₁ + b • x₂‖ ^ 2 := by
    dsimp [φ]
    rw [hb_eq]
  simp only [smul_eq_mul] at hineq
  rw [hab_val, h0, h1] at hineq
  simpa [smul_eq_mul] using hineq

private lemma strongConcaveOn_of_strongConvexOn_neg {ℓ : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin ℓ))} {μ : ℝ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (h : StrongConvexOn E μ (fun z => -g z)) :
    StrongConcaveOn E μ g := by
  refine ⟨h.1, fun z₁ hz₁ z₂ hz₂ a b ha hb hab => ?_⟩
  have hineq := h.2 hz₁ hz₂ ha hb hab
  simp only [smul_eq_mul] at hineq ⊢
  linarith

/-- Second-order sufficient condition for strong convexity in `x` (`gecco.tex:263`):
if `Ex` is convex, `f` is `C²` at `(x, y)` for all `x ∈ Ex`, and
`vᵀ H_{x,x}(x, y) v ≥ μ ‖v‖²` on `Ex`, then `x ↦ f(x, y)` is `μ`-strongly convex on `Ex`. -/
theorem strongConvexOn_of_hessXX_ge_mu {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {y : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hEx : Convex ℝ Ex) (hf : ∀ x ∈ Ex, ContDiffAt ℝ 2 f (x, y))
    (hH : ∀ x ∈ Ex, ∀ v : EuclideanSpace ℝ (Fin m),
      μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessXX f (x, y) *ᵥ v.ofLp)) :
    StrongConvexOn Ex μ (fun x' => f (x', y)) := by
  refine strongConvexOn_of_sndFDeriv_ge_mu hEx
    (fun x hx => (hf x hx).comp x (contDiffAt_id.prodMk contDiffAt_const))
    (fun x hx v => ?_)
  rw [← quadForm_hessXX_eq_sndFDeriv (hf x hx) v]
  exact hH x hx v

/-- Second-order sufficient condition for strong concavity in `y` (`gecco.tex:263`):
if `Ey` is convex, `f` is `C²` at `(x, y)` for all `y ∈ Ey`, and
`wᵀ (-H_{y,y}(x, y)) w ≥ μ ‖w‖²` on `Ey`, then `y ↦ f(x, y)` is `μ`-strongly concave on `Ey`. -/
theorem strongConcaveOn_of_neg_hessYY_ge_mu {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ey : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hEy : Convex ℝ Ey) (hf : ∀ y ∈ Ey, ContDiffAt ℝ 2 f (x, y))
    (hH : ∀ y ∈ Ey, ∀ w : EuclideanSpace ℝ (Fin n),
      μ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ ((-hessYY f (x, y)) *ᵥ w.ofLp)) :
    StrongConcaveOn Ey μ (fun y' => f (x, y')) := by
  refine strongConcaveOn_of_strongConvexOn_neg
    (strongConvexOn_of_sndFDeriv_ge_mu hEy
      (fun y hy => (hf y hy).comp y (contDiffAt_const.prodMk contDiffAt_id) |>.neg)
      (fun y hy w => ?_))
  have hneg : fderiv ℝ (fderiv ℝ (fun y' => -f (x, y'))) y w w =
      -fderiv ℝ (fderiv ℝ (fun y' => f (x, y'))) y w w := by
    have hf1 : fderiv ℝ (fun y' => -f (x, y')) = -(fderiv ℝ (fun y'' => f (x, y''))) := by
      ext y' u
      exact DFunLike.congr_fun
        (fderiv_fun_neg (f := fun y'' => f (x, y'')) (x := y')) u
    rw [hf1, fderiv_neg]
    simp
  rw [hneg, ← quadForm_hessYY_eq_sndFDeriv (hf y hy) w]
  simpa [Matrix.neg_mulVec, dotProduct_neg] using hH y hy w

/-- Second-order characterization of `μ`-strong convexity–concavity on open convex sets
`Ex × Ey` for `C²` functions (`gecco.tex:263`). -/
theorem isStrongConvexConcaveOn_iff_hess {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {Ey : Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ}
    (hEx_open : IsOpen Ex) (hEy_open : IsOpen Ey)
    (hEx_conv : Convex ℝ Ex) (hEy_conv : Convex ℝ Ey)
    (hf : ContDiffOn ℝ 2 f (Ex ×ˢ Ey)) :
    IsStrongConvexConcaveOn Ex Ey μ f ↔
      0 < μ ∧
      (∀ x ∈ Ex, ∀ y ∈ Ey, ∀ v : EuclideanSpace ℝ (Fin m),
        μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessXX f (x, y) *ᵥ v.ofLp)) ∧
      (∀ x ∈ Ex, ∀ y ∈ Ey, ∀ w : EuclideanSpace ℝ (Fin n),
        μ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ ((-hessYY f (x, y)) *ᵥ w.ofLp)) := by
  have hfAt : ∀ x ∈ Ex, ∀ y ∈ Ey, ContDiffAt ℝ 2 f (x, y) := fun x hx y hy =>
    hf.contDiffAt ((hEx_open.prod hEy_open).mem_nhds ⟨hx, hy⟩)
  refine ⟨fun ⟨hμ, hx, hy⟩ => ⟨hμ, fun x hx' y hy' v => ?_, fun x hx' y hy' w => ?_⟩,
    fun ⟨hμ, hx, hy⟩ => ⟨hμ, fun y hy' => ?_, fun x hx' => ?_⟩⟩
  · exact hessXX_ge_mu_of_strongConvexOn (hfAt x hx' y hy') hEx_open hx' (hx y hy') v
  · exact neg_hessYY_ge_mu_of_strongConcaveOn (hfAt x hx' y hy') hEy_open hy' (hy x hx') w
  · exact strongConvexOn_of_hessXX_ge_mu hEx_conv (fun x hx' => hfAt x hx' y hy')
      (fun x hx' v => hx x hx' y hy' v)
  · exact strongConcaveOn_of_neg_hessYY_ge_mu hEy_conv (fun y hy' => hfAt x hx' y hy')
      (fun y hy' w => hy x hx' y hy' w)

/-- Second-order characterization of global `μ`-strong convexity–concavity for `C²` functions
(`gecco.tex:263`). -/
theorem isStrongConvexConcave_iff_hess {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) :
    IsStrongConvexConcave μ f ↔
      0 < μ ∧
      (∀ x y (v : EuclideanSpace ℝ (Fin m)),
        μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessXX f (x, y) *ᵥ v.ofLp)) ∧
      (∀ x y (w : EuclideanSpace ℝ (Fin n)),
        μ * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ ((-hessYY f (x, y)) *ᵥ w.ofLp)) := by
  have h := isStrongConvexConcaveOn_iff_hess (μ := μ)
    isOpen_univ isOpen_univ convex_univ convex_univ hf.contDiffOn
  exact (by simpa using h : IsStrongConvexConcaveOn Set.univ Set.univ μ f ↔ _)

end

end Papers.arxiv_2103_15985
