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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Segment
import Papers.arxiv_2103_15985.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Implicit Response Maps, Global Saddle-Point Existence, and MVT Deviation Bounds

This module formalizes Proposition A.1 (`gecco.tex:1829-1837`), global
saddle-point existence and uniqueness for globally strongly convex–concave `C²` functions
(`gecco.tex:379`), and the mean-value-theorem deviation bounds for the implicit response maps
`x̂(y)` and `ŷ(x)` (`gecco.tex:1840-1915`) from Youhei Akimoto, *Saddle Point Optimization
with Approximate Minimization Oracle* (`arXiv:2103.15985v2`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2103_15985

open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder Topology RealInnerProductSpace ContDiff

public section

/-! ### Section 1: Jacobian, Invertibility, and Strong Convexity Helpers -/

private lemma euclidean_sum_single {ℓ : ℕ} (v : EuclideanSpace ℝ (Fin ℓ)) :
    v = ∑ i : Fin ℓ, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The Fréchet derivative `fderiv ℝ g z` acts on `v` as multiplication by `jacobianMat g z`. -/
theorem fderiv_eq_toLp_jacobianMat_mulVec {ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k))
    (z v : EuclideanSpace ℝ (Fin ℓ)) :
    fderiv ℝ g z v = WithLp.toLp 2 (jacobianMat g z *ᵥ v.ofLp) := by
  ext i
  conv_lhs => rw [euclidean_sum_single v]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, jacobianMat_apply, Finset.sum_apply, mul_comm]

/-- The Fréchet derivative `fderiv ℝ g z` equals `Matrix.toEuclideanLin (jacobianMat g z)`. -/
theorem fderiv_eq_toEuclideanLin_jacobianMat {ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k))
    (z v : EuclideanSpace ℝ (Fin ℓ)) :
    fderiv ℝ g z v = Matrix.toEuclideanLin (jacobianMat g z) v := by
  rw [fderiv_eq_toLp_jacobianMat_mulVec]
  rfl

private lemma fderiv_prod_left {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E₁ × E₂ → F} {x : E₁} {y : E₂} (hh : DifferentiableAt ℝ h (x, y)) (v : E₁) :
    fderiv ℝ h (x, y) (v, 0) = fderiv ℝ (fun x' => h (x', y)) x v := by
  have h1 : HasFDerivAt (fun x' => (x', y)) (ContinuousLinearMap.inl ℝ E₁ E₂) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact ((hh.hasFDerivAt.comp x h1).fderiv ▸ rfl)

private lemma fderiv_prod_right {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E₁ × E₂ → F} {x : E₁} {y : E₂} (hh : DifferentiableAt ℝ h (x, y)) (w : E₂) :
    fderiv ℝ h (x, y) (0, w) = fderiv ℝ (fun y' => h (x, y')) y w := by
  have h1 : HasFDerivAt (fun y' => (x, y')) (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact ((hh.hasFDerivAt.comp y h1).fderiv ▸ rfl)

private lemma fderiv_comp_id_prodMk {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E₁ × E₂ → F} {g : E₁ → E₂} {x : E₁}
    (hh : DifferentiableAt ℝ h (x, g x))
    (hg : DifferentiableAt ℝ g x) (v : E₁) :
    fderiv ℝ (fun x' => h (x', g x')) x v =
      fderiv ℝ h (x, g x) (v, fderiv ℝ g x v) :=
  (hh.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hg.hasFDerivAt)).fderiv ▸ rfl

private lemma isUnit_det_of_neg_posDef {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : (-A).PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp (neg_neg A ▸ hA.isUnit.neg)

private lemma matrix_inv_neg_of_posDef {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : A.PosDef) : (-A)⁻¹ = -A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hndet : IsUnit (-A).det := (Matrix.isUnit_iff_isUnit_det (-A)).mp hA.isUnit.neg
  calc (-A)⁻¹ = (-A)⁻¹ * ((-A) * (-A⁻¹)) := by simp [Matrix.mul_nonsing_inv _ hdet]
    _ = ((-A)⁻¹ * (-A)) * (-A⁻¹) := by rw [Matrix.mul_assoc]
    _ = -A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hndet, Matrix.one_mul]

private lemma toEuclideanCLM_isInvertible_of_isUnit {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : IsUnit A) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)).IsInvertible := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) ?_ ?_ <;>
    · ext x i
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.nonsing_inv_mul _ hdet]

private lemma fderiv_gradY_comp_inr {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    fderiv ℝ (gradY f) (x, y) ∘L ContinuousLinearMap.inr ℝ _ _ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (hessYY f (x, y)) := by
  ext w i
  have hg : DifferentiableAt ℝ (gradY f) (x, y) :=
    (contDiffAt_gradY hf).differentiableAt one_ne_zero
  change ((fderiv ℝ (gradY f) (x, y) (0, w)).ofLp i) =
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hessYY f (x, y)) w).ofLp i)
  rw [fderiv_prod_right hg w, fderiv_gradY_y_eq_hessYY]
  simp

private lemma strongConvexOn_add_fderiv_le {ℓ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin ℓ))} {μ : ℝ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hμ : StrongConvexOn S μ g) {z₀ z : EuclideanSpace ℝ (Fin ℓ)}
    (hz₀ : z₀ ∈ S) (hz : z ∈ S) (hd : DifferentiableAt ℝ g z₀) :
    g z₀ + fderiv ℝ g z₀ (z - z₀) + (μ / 2) * ‖z - z₀‖ ^ 2 ≤ g z := by
  by_cases hzz₀ : z = z₀
  · subst hzz₀; simp
  have hline : HasDerivAt (fun t : ℝ => g (z₀ + t • (z - z₀))) (fderiv ℝ g z₀ (z - z₀)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => z₀ + t • (z - z₀)) (z - z₀) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (z - z₀)).const_add z₀
    exact (by simpa using hd.hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g z₀) (z₀ + (0 : ℝ) • (z - z₀))).comp_hasDerivAt 0 h0
  have htend_lhs : Tendsto (slope (fun t : ℝ => g (z₀ + t • (z - z₀))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g z₀ (z - z₀))) :=
    (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
      (nhdsWithin_mono 0 fun _ ht => ne_of_gt ht)
  have htend_rhs : Tendsto (fun t : ℝ => g z - g z₀ - (μ / 2) * (1 - t) * ‖z - z₀‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (g z - g z₀ - (μ / 2) * ‖z - z₀‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ => g z - g z₀ - (μ / 2) * (1 - t) * ‖z - z₀‖ ^ 2) := by
      fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ => g (z₀ + s • (z - z₀))) 0 t ≤
        g z - g z₀ - (μ / 2) * (1 - t) * ‖z - z₀‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : (1 - t) • z₀ + t • z = z₀ + t • (z - z₀) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hineq := hμ.2 hz₀ hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hcomb, norm_sub_rev z₀ z] at hineq
    simp only [smul_eq_mul] at hineq
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht.1]
    nlinarith
  linarith [tendsto_le_of_eventuallyLE htend_lhs htend_rhs hev]

private lemma isUniqueMinOn_of_strongConvexOn_fderiv_eq_zero {ℓ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin ℓ))} {μ : ℝ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hμ_pos : 0 < μ) (hμ : StrongConvexOn S μ g) {z₀ : EuclideanSpace ℝ (Fin ℓ)}
    (hz₀ : z₀ ∈ S) (hd : DifferentiableAt ℝ g z₀) (hf0 : fderiv ℝ g z₀ = 0) :
    IsUniqueMinOn g S z₀ := by
  refine ⟨hz₀, fun z hz hne => ?_⟩
  have hle := strongConvexOn_add_fderiv_le hμ hz₀ hz hd
  rw [hf0] at hle
  simp only [zero_apply, add_zero] at hle
  have hpos : 0 < (μ / 2) * ‖z - z₀‖ ^ 2 :=
    mul_pos (half_pos hμ_pos) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

private lemma eq_of_strongConvexOn_fderiv_eq_zero {ℓ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin ℓ))} {μ : ℝ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hμ_pos : 0 < μ) (hμ : StrongConvexOn S μ g) {z₁ z₂ : EuclideanSpace ℝ (Fin ℓ)}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hd₁ : DifferentiableAt ℝ g z₁) (hf₁ : fderiv ℝ g z₁ = 0)
    (hd₂ : DifferentiableAt ℝ g z₂) (hf₂ : fderiv ℝ g z₂ = 0) :
    z₁ = z₂ := by
  by_contra hne
  have h12 := (isUniqueMinOn_of_strongConvexOn_fderiv_eq_zero hμ_pos hμ hz₁ hd₁ hf₁).2 z₂ hz₂
    (Ne.symm hne)
  have h21 := (isUniqueMinOn_of_strongConvexOn_fderiv_eq_zero hμ_pos hμ hz₂ hd₂ hf₂).2 z₁ hz₁ hne
  linarith

private lemma exists_unique_isUniqueMinOn_univ_of_strongConvexOn {ℓ : ℕ}
    {μ : ℝ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hμ_pos : 0 < μ) (hμ : StrongConvexOn Set.univ μ g) (hg : Differentiable ℝ g) :
    ∃! z₀ : EuclideanSpace ℝ (Fin ℓ), IsUniqueMinOn g Set.univ z₀ ∧ fderiv ℝ g z₀ = 0 := by
  let R : ℝ := 2 * ‖fderiv ℝ g 0‖ / μ + 1
  have hR_pos : 0 < R := by positivity
  have hcoerc : ∀ z : EuclideanSpace ℝ (Fin ℓ), R < ‖z‖ → g 0 < g z := fun z hz => by
    have hle := strongConvexOn_add_fderiv_le hμ (Set.mem_univ (0 : EuclideanSpace ℝ (Fin ℓ)))
      (Set.mem_univ z) (hg 0)
    rw [sub_zero] at hle
    have hlin : -‖fderiv ℝ g 0‖ * ‖z‖ ≤ fderiv ℝ g 0 z := by
      have hle_op : ‖fderiv ℝ g 0 z‖ ≤ ‖fderiv ℝ g 0‖ * ‖z‖ := (fderiv ℝ g 0).le_opNorm z
      rw [Real.norm_eq_abs] at hle_op
      linarith [neg_abs_le (fderiv ℝ g 0 z)]
    have hquad : ‖fderiv ℝ g 0‖ < (μ / 2) * ‖z‖ := by
      have h2 : 2 * ‖fderiv ℝ g 0‖ < ‖z‖ * μ := (div_lt_iff₀ hμ_pos).mp (by linarith)
      linarith
    have hzn : 0 < ‖z‖ := lt_trans hR_pos hz
    nlinarith
  obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hg.continuous.continuousOn
  have h0_mem : (0 : EuclideanSpace ℝ (Fin ℓ)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR_pos.le
  have hz₀_univ : IsMinOn g Set.univ z₀ := fun z _ => by
    by_cases hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) R
    · exact hz₀_min hz_ball
    · exact le_trans (hz₀_min h0_mem)
        (hcoerc z (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz_ball)).le
  have hloc : IsLocalMin g z₀ := Filter.Eventually.of_forall (fun z => hz₀_univ (Set.mem_univ z))
  have hf0 : fderiv ℝ g z₀ = 0 := hloc.fderiv_eq_zero
  have huniq_min := isUniqueMinOn_of_strongConvexOn_fderiv_eq_zero hμ_pos hμ (Set.mem_univ z₀)
    (hg z₀) hf0
  refine ⟨z₀, ⟨huniq_min, hf0⟩, fun z₁ ⟨hz₁_min, _⟩ => by_contra fun hne_z => ?_⟩
  linarith [huniq_min.2 z₁ (Set.mem_univ z₁) hne_z, hz₁_min.2 z₀ (Set.mem_univ z₀) (Ne.symm hne_z)]

private lemma fderiv_slice_x_eq_zero_iff_gradX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)} :
    fderiv ℝ (fun x' => f (x', y)) x = 0 ↔ gradX f (x, y) = 0 := by
  refine ⟨fun h => by ext i; simp [gradX_ofLp, h], fun h => ?_⟩
  ext v; rw [← inner_gradX_eq_fderiv, h, inner_zero_left]; rfl

private lemma fderiv_slice_y_eq_zero_iff_gradY {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)} :
    fderiv ℝ (fun y' => f (x, y')) y = 0 ↔ gradY f (x, y) = 0 := by
  refine ⟨fun h => by ext j; simp [gradY_ofLp, h], fun h => ?_⟩
  ext w; rw [← inner_gradY_eq_fderiv, h, inner_zero_left]; rfl

private lemma fderiv_neg_slice_y_eq_zero_iff_gradY {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)} :
    fderiv ℝ (fun y' => -f (x, y')) y = 0 ↔ gradY f (x, y) = 0 := by
  rw [fderiv_fun_neg (𝕜 := ℝ), neg_eq_zero]
  exact fderiv_slice_y_eq_zero_iff_gradY

/-! ### Section 2: Swap Reduction and Local Implicit Function Theorem (Proposition A.1) -/

private lemma gradX_negSwap {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    gradX (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => -f (q.2, q.1))
      (y, x) = -gradY f (x, y) := by
  ext j; simp [gradX_ofLp, gradY_ofLp, fderiv_fun_neg (𝕜 := ℝ)]

private lemma gradY_negSwap {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    gradY (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => -f (q.2, q.1))
      (y, x) = -gradX f (x, y) := by
  ext i; simp [gradY_ofLp, gradX_ofLp, fderiv_fun_neg (𝕜 := ℝ)]

private lemma hess_negSwap {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    hessXX (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => -f (q.2, q.1))
        (y, x) = -hessYY f (x, y) ∧
    hessYY (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => -f (q.2, q.1))
        (y, x) = -hessXX f (x, y) ∧
    hessYX (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => -f (q.2, q.1))
        (y, x) = -hessXY f (x, y) := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun q => -f (q.2, q.1)
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · have heq : (fun y' => gradX g (y', x)) = fun y' => -gradY f (x, y') :=
      funext fun y' => gradX_negSwap f y' x
    simp [hessXX_apply, hessYY_apply, g, heq, fderiv_fun_neg (𝕜 := ℝ)]
  · have heq : (fun x' => gradY g (y, x')) = fun x' => -gradX f (x', y) :=
      funext fun x' => gradY_negSwap f y x'
    simp [hessYY_apply, hessXX_apply, g, heq, fderiv_fun_neg (𝕜 := ℝ)]
  · have heq : (fun y' => gradY g (y', x)) = fun y' => -gradX f (x, y') :=
      funext fun y' => gradY_negSwap f y' x
    simp [hessYX_apply, hessXY_apply, g, heq, fderiv_fun_neg (𝕜 := ℝ)]

private lemma jacobianMat_yHat_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 f (x, yHat x))
    (hHyy : (-hessYY f (x, yHat x)).PosDef)
    (hy_diff : DifferentiableAt ℝ yHat x)
    (hy_zero : ∀ᶠ x' in 𝓝 x, gradY f (x', yHat x') = 0) :
    jacobianMat yHat x = -(hessYY f (x, yHat x))⁻¹ * hessYX f (x, yHat x) := by
  have hcomp_deriv : fderiv ℝ (fun x' => gradY f (x', yHat x')) x = 0 := by
    have hev : (fun x' => gradY f (x', yHat x')) =ᶠ[𝓝 x] fun _ => 0 := hy_zero
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : EuclideanSpace ℝ (Fin n))
  have hgradY_diff : DifferentiableAt ℝ (gradY f) (x, yHat x) :=
    (contDiffAt_gradY hf).differentiableAt one_ne_zero
  have hprod_eq : ∀ v : EuclideanSpace ℝ (Fin m),
      (hessYX f (x, yHat x) + hessYY f (x, yHat x) * jacobianMat yHat x) *ᵥ v.ofLp = 0 :=
        fun v => by
    have hv0 : fderiv ℝ (fun x' => gradY f (x', yHat x')) x v = 0 := by rw [hcomp_deriv]; rfl
    rw [fderiv_comp_id_prodMk hgradY_diff hy_diff] at hv0
    have hsplit : (v, fderiv ℝ yHat x v) =
        (v, 0) + ((0 : EuclideanSpace ℝ (Fin m)), fderiv ℝ yHat x v) := by simp
    rw [hsplit, map_add, fderiv_prod_left hgradY_diff v,
      fderiv_prod_right hgradY_diff (fderiv ℝ yHat x v),
      fderiv_gradY_x_eq_hessYX, fderiv_gradY_y_eq_hessYY,
      fderiv_eq_toLp_jacobianMat_mulVec] at hv0
    simpa [Matrix.add_mulVec, Matrix.mulVec_mulVec] using congrArg WithLp.ofLp hv0
  have hmat : hessYX f (x, yHat x) + hessYY f (x, yHat x) * jacobianMat yHat x = 0 := by
    ext i j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      congrFun (hprod_eq (EuclideanSpace.single j (1 : ℝ))) i
  have hmul : hessYY f (x, yHat x) * jacobianMat yHat x = -hessYX f (x, yHat x) :=
    eq_neg_of_add_eq_zero_right hmat
  have hinv := congrArg (fun M => (hessYY f (x, yHat x))⁻¹ * M) hmul
  simpa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_neg_posDef hHyy)] using hinv

private lemma local_yHat_implicit_germ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hgradY0 : gradY f (xStar, yStar) = 0)
    (hHyy_neg : (-hessYY f (xStar, yStar)).PosDef) :
    ∃ yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      yHat xStar = yStar ∧
      ContDiffAt ℝ 1 yHat xStar ∧
      (∀ᶠ x in 𝓝 xStar, gradY f (x, yHat x) = 0) ∧
      (∀ᶠ p in 𝓝 (xStar, yStar), gradY f p = 0 ↔ yHat p.1 = p.2) := by
  have hcd_gradY : ContDiffAt ℝ 1 (gradY f) (xStar, yStar) := contDiffAt_gradY hf
  have hinv_Hyy : IsUnit (hessYY f (xStar, yStar)) :=
    neg_neg (hessYY f (xStar, yStar)) ▸ hHyy_neg.isUnit.neg
  have hinv_deriv :
      (fderiv ℝ (gradY f) (xStar, yStar) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    rw [fderiv_gradY_comp_inr hf]; exact toEuclideanCLM_isInvertible_of_isUnit hinv_Hyy
  let yHat := hcd_gradY.implicitFunction one_ne_zero hinv_deriv
  refine ⟨yHat, hcd_gradY.implicitFunction_apply_self one_ne_zero hinv_deriv,
    hcd_gradY.contDiffAt_implicitFunction one_ne_zero hinv_deriv, ?_, ?_⟩
  · filter_upwards [hcd_gradY.eventually_apply_implicitFunction one_ne_zero hinv_deriv] with x hx
    simpa [hgradY0] using hx
  · filter_upwards [hcd_gradY.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv_deriv]
      with p hp
    simpa [hgradY0] using hp

private lemma local_yHat_box {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {Ey : Set (EuclideanSpace ℝ (Fin n))}
    {yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hEx_open : IsOpen Ex) (hEy_open : IsOpen Ey)
    (hxStar_Ex : xStar ∈ Ex) (hyStar_Ey : yStar ∈ Ey)
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hyStar_eq : yHat xStar = yStar) (hy_cd : ContDiffAt ℝ 1 yHat xStar)
    (hy_ev_zero : ∀ᶠ x in 𝓝 xStar, gradY f (x, yHat x) = 0)
    (hiff_ev : ∀ᶠ p in 𝓝 (xStar, yStar), gradY f p = 0 ↔ yHat p.1 = p.2) :
    ∃ (rx ry : ℝ), 0 < rx ∧ 0 < ry ∧
      Metric.ball xStar rx ⊆ Ex ∧ Metric.ball yStar ry ⊆ Ey ∧
      (∀ x ∈ Metric.ball xStar rx, ∀ y ∈ Metric.ball yStar ry,
        ContDiffAt ℝ 2 f (x, y) ∧ (gradY f (x, y) = 0 ↔ yHat x = y)) ∧
      (∀ x ∈ Metric.ball xStar rx,
        yHat x ∈ Metric.ball yStar ry ∧ ContDiffAt ℝ 1 yHat x ∧ gradY f (x, yHat x) = 0) := by
  have h1 : ∀ᶠ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) in 𝓝 (xStar, yStar),
      p.1 ∈ Ex := continuousAt_fst.preimage_mem_nhds (hEx_open.mem_nhds hxStar_Ex)
  have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) in 𝓝 (xStar, yStar),
      p.2 ∈ Ey := continuousAt_snd.preimage_mem_nhds (hEy_open.mem_nhds hyStar_Ey)
  have hprod := Filter.inter_mem (Filter.inter_mem h1 h2)
    (Filter.inter_mem (hf.eventually (by simp)) hiff_ev)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hprod
  obtain ⟨rx₁, hrx₁, hBx₁⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ry, hry, hBy⟩ := Metric.mem_nhds_iff.mp hV
  have hpre : ∀ᶠ x in 𝓝 xStar, yHat x ∈ Metric.ball yStar ry :=
    hy_cd.continuousAt.preimage_mem_nhds
      (by simpa [hyStar_eq] using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hry))
  have hx_ev := Filter.inter_mem (Metric.ball_mem_nhds xStar hrx₁)
    (Filter.inter_mem hpre (Filter.inter_mem (hy_cd.eventually (by simp)) hy_ev_zero))
  obtain ⟨rx, hrx, hBx⟩ := Metric.mem_nhds_iff.mp hx_ev
  refine ⟨rx, ry, hrx, hry,
    fun x hx => (hUV (Set.mk_mem_prod (hBx₁ (hBx hx).1) (hBy (Metric.mem_ball_self hry)))).1.1,
    fun y hy => (hUV (Set.mk_mem_prod (hBx₁ (Metric.mem_ball_self hrx₁)) (hBy hy))).1.2,
    fun x hx y hy => (hUV (Set.mk_mem_prod (hBx₁ (hBx hx).1) (hBy hy))).2,
    fun x hx => (hBx hx).2⟩

private lemma prop_implicit_local_y_aux {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hsad : IsStrictC2SaddlePoint f xStar yStar)
    (hscc : IsLocallyStrongConvexConcave f xStar yStar) :
    ∃ (Exx : Set (EuclideanSpace ℝ (Fin m))) (Exy : Set (EuclideanSpace ℝ (Fin n)))
      (yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen Exx ∧ IsOpen Exy ∧ Convex ℝ Exx ∧ Convex ℝ Exy ∧
      xStar ∈ Exx ∧ yStar ∈ Exy ∧
      yHat xStar = yStar ∧
      ContDiffOn ℝ 1 yHat Exx ∧
      ContinuousOn yHat Exx ∧
      (∀ x ∈ Exx, yHat x ∈ Exy ∧ gradY f (x, yHat x) = 0) ∧
      (∀ x ∈ Exx, ∀ y ∈ Exy, gradY f (x, y) = 0 → y = yHat x) ∧
      (∀ x ∈ Exx, IsUniqueMinOn (fun y' => -f (x, y')) Exy (yHat x)) ∧
      (∀ x ∈ Exx, jacobianMat yHat x = -(hessYY f (x, yHat x))⁻¹ * hessYX f (x, yHat x)) ∧
      (∀ x ∈ Exx, (-hessYY f (x, yHat x)).PosDef) := by
  rcases hsad with ⟨_, hgradY0, _, hHyy_neg⟩
  rcases hscc with ⟨Ex, Ey, μ, hEx_open, hEy_open, _, _, hxStar_Ex, hyStar_Ey,
    hμ_pos, _, hconc⟩
  obtain ⟨yHat, hyStar_eq, hy_cd, hy_ev_zero, hiff_ev⟩ :=
    local_yHat_implicit_germ hf hgradY0 hHyy_neg
  obtain ⟨rx, ry, hrx, hry, hBx_Ex, hBy_Ey, hbox, hy_box⟩ :=
    local_yHat_box hEx_open hEy_open hxStar_Ex hyStar_Ey hf hyStar_eq hy_cd hy_ev_zero hiff_ev
  let Exx : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball xStar rx
  let Exy : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball yStar ry
  have hHyy_fn : ∀ x ∈ Exx, (-hessYY f (x, yHat x)).PosDef := fun x hx =>
    neg_hessYY_posDef_of_strongConcaveOn (hbox x hx _ (hy_box x hx).1).1 hEy_open
      (hBy_Ey (hy_box x hx).1) hμ_pos (hconc x (hBx_Ex hx))
  refine ⟨Exx, Exy, yHat, Metric.isOpen_ball, Metric.isOpen_ball, convex_ball xStar rx,
    convex_ball yStar ry, Metric.mem_ball_self hrx, Metric.mem_ball_self hry, hyStar_eq,
    fun x hx => (hy_box x hx).2.1.contDiffWithinAt,
    fun x hx => (hy_box x hx).2.1.continuousAt.continuousWithinAt,
    fun x hx => ⟨(hy_box x hx).1, (hy_box x hx).2.2⟩,
    fun x hx y hy hgy => ((hbox x hx y hy).2.mp hgy).symm,
    fun x hx => ?_, fun x hx => ?_, hHyy_fn⟩
  · have hconc_Exy : StrongConvexOn Exy μ (fun y' => -f (x, y')) :=
      ⟨convex_ball yStar ry, fun y₁ hy₁ y₂ hy₂ a b ha hb hab =>
        (hconc x (hBx_Ex hx)).neg.2 (hBy_Ey hy₁) (hBy_Ey hy₂) ha hb hab⟩
    have hdiff_y : DifferentiableAt ℝ (fun y' => -f (x, y')) (yHat x) :=
      (((hbox x hx _ (hy_box x hx).1).1.differentiableAt (by decide)).comp (yHat x)
        ((differentiableAt_const x).prodMk differentiableAt_id)).neg
    exact isUniqueMinOn_of_strongConvexOn_fderiv_eq_zero hμ_pos hconc_Exy (hy_box x hx).1
      hdiff_y (fderiv_neg_slice_y_eq_zero_iff_gradY.mpr (hy_box x hx).2.2)
  · have hy_ev : ∀ᶠ x' in 𝓝 x, gradY f (x', yHat x') = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with x' hx'; exact (hy_box x' hx').2.2
    exact jacobianMat_yHat_eq (hbox x hx _ (hy_box x hx).1).1 (hHyy_fn x hx)
      ((hy_box x hx).2.1.differentiableAt one_ne_zero) hy_ev

/-- Proposition A.1 (Local implicit response `ŷ(x)`, `gecco.tex:1829-1837`):
under the strict `C²` saddle-point and local strong convexity–concavity conditions at `(x*, y*)`,
there exist open convex neighborhoods `Exx` of `x*` and `Exy` of `y*` and a unique `C¹` response
map `yHat : Exx → Exy` solving `∇_y f(x, yHat x) = 0`, maximizing `y' ↦ f(x, y')` uniquely on
`Exy`, and satisfying `J_{yHat}(x) = -H_{y,y}(x, yHat x)⁻¹ H_{y,x}(x, yHat x)`. -/
theorem prop_implicit_local_y {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hsad : IsStrictC2SaddlePoint f xStar yStar)
    (hscc : IsLocallyStrongConvexConcave f xStar yStar) :
    ∃ (Exx : Set (EuclideanSpace ℝ (Fin m))) (Exy : Set (EuclideanSpace ℝ (Fin n)))
      (yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen Exx ∧ IsOpen Exy ∧ Convex ℝ Exx ∧ Convex ℝ Exy ∧
      xStar ∈ Exx ∧ yStar ∈ Exy ∧
      yHat xStar = yStar ∧
      ContDiffOn ℝ 1 yHat Exx ∧
      ContinuousOn yHat Exx ∧
      (∀ x ∈ Exx, yHat x ∈ Exy ∧ gradY f (x, yHat x) = 0) ∧
      (∀ x ∈ Exx, ∀ y ∈ Exy, gradY f (x, y) = 0 → y = yHat x) ∧
      (∀ x ∈ Exx, IsUniqueMinOn (fun y' => -f (x, y')) Exy (yHat x)) ∧
      (∀ x ∈ Exx, jacobianMat yHat x = -(hessYY f (x, yHat x))⁻¹ * hessYX f (x, yHat x)) := by
  obtain ⟨Exx, Exy, yHat, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩ :=
    prop_implicit_local_y_aux hf hsad hscc
  exact ⟨Exx, Exy, yHat, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- Proposition A.1 (Local implicit response `x̂(y)`, `gecco.tex:1829-1837`):
under the strict `C²` saddle-point and local strong convexity–concavity conditions at `(x*, y*)`,
there exist open convex neighborhoods `Eyy` of `y*` and `Eyx` of `x*` and a unique `C¹` response
map `xHat : Eyy → Eyx` solving `∇_x f(xHat y, y) = 0`, minimizing `x' ↦ f(x', y)` uniquely on
`Eyx`, and satisfying `J_{xHat}(y) = -H_{x,x}(xHat y, y)⁻¹ H_{x,y}(xHat y, y)`. -/
theorem prop_implicit_local_x {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hsad : IsStrictC2SaddlePoint f xStar yStar)
    (hscc : IsLocallyStrongConvexConcave f xStar yStar) :
    ∃ (Eyy : Set (EuclideanSpace ℝ (Fin n))) (Eyx : Set (EuclideanSpace ℝ (Fin m)))
      (xHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      IsOpen Eyy ∧ IsOpen Eyx ∧ Convex ℝ Eyy ∧ Convex ℝ Eyx ∧
      yStar ∈ Eyy ∧ xStar ∈ Eyx ∧
      xHat yStar = xStar ∧
      ContDiffOn ℝ 1 xHat Eyy ∧
      ContinuousOn xHat Eyy ∧
      (∀ y ∈ Eyy, xHat y ∈ Eyx ∧ gradX f (xHat y, y) = 0) ∧
      (∀ y ∈ Eyy, ∀ x ∈ Eyx, gradX f (x, y) = 0 → x = xHat y) ∧
      (∀ y ∈ Eyy, IsUniqueMinOn (fun x' => f (x', y)) Eyx (xHat y)) ∧
      (∀ y ∈ Eyy, jacobianMat xHat y = -(hessXX f (xHat y, y))⁻¹ * hessXY f (xHat y, y)) := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun q => -f (q.2, q.1)
  have hg_cd : ContDiffAt ℝ 2 g (yStar, xStar) :=
    (hf.comp (yStar, xStar) (contDiffAt_snd.prodMk contDiffAt_fst)).neg
  have hg_sad : IsStrictC2SaddlePoint g yStar xStar := by
    rcases hsad with ⟨hgx, hgy, hxx, hyy⟩
    obtain ⟨h1, h2, _⟩ := hess_negSwap f yStar xStar
    exact ⟨by simp [g, gradX_negSwap, hgy], by simp [g, gradY_negSwap, hgx],
      by simpa [g, h1] using hyy, by simpa [g, h2] using hxx⟩
  have hg_scc : IsLocallyStrongConvexConcave g yStar xStar := by
    rcases hscc with ⟨Ex, Ey, μ, hEx_open, hEy_open, hEx_conv, hEy_conv,
      hxStar, hyStar, hμ_pos, hconv, hconc⟩
    exact ⟨Ey, Ex, μ, hEy_open, hEx_open, hEy_conv, hEx_conv, hyStar, hxStar,
      hμ_pos, fun x hx => (hconc x hx).neg, fun y hy => (hconv y hy).neg⟩
  obtain ⟨Eyy, Eyx, xHat, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    prop_implicit_local_y_aux hg_cd hg_sad hg_scc
  refine ⟨Eyy, Eyx, xHat, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun y hy => by simpa [g, gradY_negSwap] using h10 y hy,
    fun y hy x hx hgx => h11 y hy x hx (by simp [g, gradY_negSwap, hgx]),
    fun y hy => by simpa [g] using h12 y hy, fun y hy => ?_⟩
  have hjac := h13 y hy
  have hpos := h14 y hy
  obtain ⟨_, h2', h3'⟩ := hess_negSwap f y (xHat y)
  rw [h2', h3'] at hjac
  rw [h2', neg_neg] at hpos
  simpa [matrix_inv_neg_of_posDef hpos] using hjac

/-! ### Section 3: Global Implicit Function Theorem and Global Saddle-Point Existence -/

private lemma prop_implicit_global_y_aux {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hscc : IsStrongConvexConcave μ f) :
    ∃ yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 yHat ∧
      (∀ x, gradY f (x, yHat x) = 0) ∧
      (∀ x y, gradY f (x, y) = 0 → y = yHat x) ∧
      (∀ x, IsUniqueMinOn (fun y' => -f (x, y')) Set.univ (yHat x)) ∧
      (∀ x, jacobianMat yHat x = -(hessYY f (x, yHat x))⁻¹ * hessYX f (x, yHat x)) := by
  rcases hscc with ⟨hμ_pos, _, hconc⟩
  have hex : ∀ x : EuclideanSpace ℝ (Fin m),
      ∃ y₀ : EuclideanSpace ℝ (Fin n),
        IsUniqueMinOn (fun y' => -f (x, y')) Set.univ y₀ ∧ gradY f (x, y₀) = 0 := fun x => by
    have hg_diff : Differentiable ℝ (fun y' => -f (x, y')) :=
      ((hf.differentiable (by decide)).comp
        (differentiable_const x |>.prodMk differentiable_id)).neg
    obtain ⟨y₀, ⟨hmin, hf0⟩, _⟩ := exists_unique_isUniqueMinOn_univ_of_strongConvexOn
      hμ_pos (hconc x (Set.mem_univ x)).neg hg_diff
    exact ⟨y₀, hmin, fderiv_neg_slice_y_eq_zero_iff_gradY.mp hf0⟩
  choose yHat hyHat_min hyHat_grad using hex
  have hyHat_uniq : ∀ x y, gradY f (x, y) = 0 → y = yHat x := fun x y hy => by
    have hslice : Differentiable ℝ (fun y' => -f (x, y')) :=
      ((hf.differentiable (by decide)).comp
        (differentiable_const x |>.prodMk differentiable_id)).neg
    exact eq_of_strongConvexOn_fderiv_eq_zero hμ_pos (hconc x (Set.mem_univ x)).neg
      (Set.mem_univ y) (Set.mem_univ (yHat x)) (hslice y)
      (fderiv_neg_slice_y_eq_zero_iff_gradY.mpr hy) (hslice (yHat x))
      (fderiv_neg_slice_y_eq_zero_iff_gradY.mpr (hyHat_grad x))
  have hyHat_cd : ContDiff ℝ 1 yHat := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hf_at : ContDiffAt ℝ 2 f (x, yHat x) := hf.contDiffAt
    have hcd_gradY : ContDiffAt ℝ 1 (gradY f) (x, yHat x) := contDiffAt_gradY hf_at
    have hHyy_pos : (-hessYY f (x, yHat x)).PosDef :=
      neg_hessYY_posDef_of_strongConcaveOn hf_at isOpen_univ (Set.mem_univ _) hμ_pos
        (hconc x (Set.mem_univ x))
    have hinv_Hyy : IsUnit (hessYY f (x, yHat x)) :=
      neg_neg (hessYY f (x, yHat x)) ▸ hHyy_pos.isUnit.neg
    have hinv_deriv :
        (fderiv ℝ (gradY f) (x, yHat x) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
      rw [fderiv_gradY_comp_inr hf_at]; exact toEuclideanCLM_isInvertible_of_isUnit hinv_Hyy
    let ψ := hcd_gradY.implicitFunction one_ne_zero hinv_deriv
    have hev : yHat =ᶠ[𝓝 x] ψ := by
      filter_upwards [hcd_gradY.eventually_apply_implicitFunction one_ne_zero hinv_deriv]
        with x' hx'
      rw [hyHat_grad x] at hx'
      exact (hyHat_uniq x' (ψ x') hx').symm
    exact (hcd_gradY.contDiffAt_implicitFunction one_ne_zero hinv_deriv).congr_of_eventuallyEq hev
  refine ⟨yHat, hyHat_cd, hyHat_grad, hyHat_uniq, hyHat_min, fun x => ?_⟩
  have hHyy_pos : (-hessYY f (x, yHat x)).PosDef :=
    neg_hessYY_posDef_of_strongConcaveOn hf.contDiffAt isOpen_univ (Set.mem_univ _) hμ_pos
      (hconc x (Set.mem_univ x))
  exact jacobianMat_yHat_eq hf.contDiffAt hHyy_pos
    (hyHat_cd.differentiable one_ne_zero x) (Filter.Eventually.of_forall hyHat_grad)

/-- Proposition A.1 (Global implicit response `ŷ(x)`, `gecco.tex:1836`):
if `f ∈ C²` is globally strongly convex–concave with global saddle point `(x*, y*)`, there exists
a global `C¹` response map `yHat : ℝ^m → ℝ^n` with `yHat x* = y*` satisfying `∇_y f(x, yHat x) = 0`,
global uniqueness, global maximality, and the exact Jacobian formula everywhere. -/
theorem prop_implicit_global_y {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hscc : IsStrongConvexConcave μ f)
    (hsad : IsGlobalSaddlePoint f xStar yStar) :
    ∃ yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      yHat xStar = yStar ∧
      ContDiff ℝ 1 yHat ∧
      (∀ x, gradY f (x, yHat x) = 0) ∧
      (∀ x y, gradY f (x, y) = 0 → y = yHat x) ∧
      (∀ x, IsUniqueMinOn (fun y' => -f (x, y')) Set.univ (yHat x)) ∧
      (∀ x, jacobianMat yHat x = -(hessYY f (x, yHat x))⁻¹ * hessYX f (x, yHat x)) := by
  obtain ⟨yHat, hcd, hgrad, huniq, hmin, hjac⟩ := prop_implicit_global_y_aux hf hscc
  have hc2 := isStrictC2SaddlePoint_of_global hf hsad hscc
  exact ⟨yHat, (huniq xStar yStar hc2.2.1).symm, hcd, hgrad, huniq, hmin, hjac⟩

private lemma prop_implicit_global_x_aux {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hscc : IsStrongConvexConcave μ f) :
    ∃ xHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ 1 xHat ∧
      (∀ y, gradX f (xHat y, y) = 0) ∧
      (∀ y x, gradX f (x, y) = 0 → x = xHat y) ∧
      (∀ y, IsUniqueMinOn (fun x' => f (x', y)) Set.univ (xHat y)) ∧
      (∀ y, jacobianMat xHat y = -(hessXX f (xHat y, y))⁻¹ * hessXY f (xHat y, y)) := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun q => -f (q.2, q.1)
  have hg_cd : ContDiff ℝ 2 g := (hf.comp (contDiff_snd.prodMk contDiff_fst)).neg
  have hg_scc : IsStrongConvexConcave μ g :=
    ⟨hscc.1, fun x _ => (hscc.2.2 x (Set.mem_univ x)).neg,
      fun y _ => (hscc.2.1 y (Set.mem_univ y)).neg⟩
  obtain ⟨xHat, hcd, hgrad, huniq, hmin, hjac⟩ := prop_implicit_global_y_aux hg_cd hg_scc
  refine ⟨xHat, hcd, fun y => by simpa [g, gradY_negSwap] using hgrad y,
    fun y x hgx => huniq y x (by simp [g, gradY_negSwap, hgx]),
    fun y => by simpa [g] using hmin y, fun y => ?_⟩
  have hjy := hjac y
  obtain ⟨_, h2', h3'⟩ := hess_negSwap f y (xHat y)
  rw [h2', h3'] at hjy
  have hHxx : (hessXX f (xHat y, y)).PosDef :=
    hessXX_posDef_of_strongConvexOn hf.contDiffAt isOpen_univ (Set.mem_univ _) hscc.1
      (hscc.2.1 y (Set.mem_univ y))
  simpa [matrix_inv_neg_of_posDef hHxx] using hjy

/-- Proposition A.1 (Global implicit response `x̂(y)`, `gecco.tex:1836`):
if `f ∈ C²` is globally strongly convex–concave with global saddle point `(x*, y*)`, there exists
a global `C¹` response map `xHat : ℝ^n → ℝ^m` with `xHat y* = x*` satisfying `∇_x f(xHat y, y) = 0`,
global uniqueness, global minimality, and the exact Jacobian formula everywhere. -/
theorem prop_implicit_global_x {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hscc : IsStrongConvexConcave μ f)
    (hsad : IsGlobalSaddlePoint f xStar yStar) :
    ∃ xHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      xHat yStar = xStar ∧
      ContDiff ℝ 1 xHat ∧
      (∀ y, gradX f (xHat y, y) = 0) ∧
      (∀ y x, gradX f (x, y) = 0 → x = xHat y) ∧
      (∀ y, IsUniqueMinOn (fun x' => f (x', y)) Set.univ (xHat y)) ∧
      (∀ y, jacobianMat xHat y = -(hessXX f (xHat y, y))⁻¹ * hessXY f (xHat y, y)) := by
  obtain ⟨xHat, hcd, hgrad, huniq, hmin, hjac⟩ := prop_implicit_global_x_aux hf hscc
  have hc2 := isStrictC2SaddlePoint_of_global hf hsad hscc
  exact ⟨xHat, (huniq yStar xStar hc2.1).symm, hcd, hgrad, huniq, hmin, hjac⟩

/-- Existence and uniqueness of the global saddle point for a `C²` globally strongly
convex–concave function (`gecco.tex:268, 379`). -/
theorem exists_unique_global_saddlePoint_of_strongConvexConcave {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hscc : IsStrongConvexConcave μ f) :
    ∃! p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      IsGlobalSaddlePoint f p.1 p.2 := by
  have hscc' := hscc
  rcases hscc with ⟨hμ_pos, hconv, _⟩
  obtain ⟨yHat, hy_cd, hy_grad, _, hy_min, _⟩ := prop_implicit_global_y_aux hf hscc'
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => f (x, yHat x)
  have hφ_conv : StrongConvexOn Set.univ μ φ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
    let yM := yHat (a • x₁ + b • x₂)
    have hconv_yM := (hconv yM (Set.mem_univ yM)).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    have hmax1 : f (x₁, yM) ≤ φ x₁ := by
      by_cases hy : yM = yHat x₁
      · simp [φ, hy]
      · exact neg_le_neg_iff.mp ((hy_min x₁).2 yM (Set.mem_univ yM) hy).le
    have hmax2 : f (x₂, yM) ≤ φ x₂ := by
      by_cases hy : yM = yHat x₂
      · simp [φ, hy]
      · exact neg_le_neg_iff.mp ((hy_min x₂).2 yM (Set.mem_univ yM) hy).le
    simp only [smul_eq_mul] at hconv_yM ⊢
    change f (a • x₁ + b • x₂, yM) ≤ a * φ x₁ + b * φ x₂ - a * b * (μ / 2 * ‖x₁ - x₂‖ ^ 2)
    nlinarith
  have hφ_diff : Differentiable ℝ φ :=
    (hf.differentiable (by decide)).comp
      (differentiable_id.prodMk (hy_cd.differentiable one_ne_zero))
  obtain ⟨xStar, ⟨_, hxStar_deriv⟩, _⟩ :=
    exists_unique_isUniqueMinOn_univ_of_strongConvexOn hμ_pos hφ_conv hφ_diff
  let yStar := yHat xStar
  have hyStar_max : ∀ y, f (xStar, y) ≤ f (xStar, yStar) := fun y => by
    by_cases hy : y = yStar
    · subst hy; rfl
    · exact neg_le_neg_iff.mp ((hy_min xStar).2 y (Set.mem_univ y) hy).le
  have hf_diff : DifferentiableAt ℝ f (xStar, yStar) := (hf.differentiable (by decide)) _
  have hy_diff : DifferentiableAt ℝ yHat xStar := hy_cd.differentiable one_ne_zero xStar
  have hxStar_gradX : gradX f (xStar, yStar) = 0 := by
    refine fderiv_slice_x_eq_zero_iff_gradX.mp ?_
    ext v
    have h0 : fderiv ℝ φ xStar v = 0 := by rw [hxStar_deriv]; rfl
    rw [fderiv_comp_id_prodMk hf_diff hy_diff] at h0
    have hsplit : (v, fderiv ℝ yHat xStar v) = (v, 0) + (0, fderiv ℝ yHat xStar v) := by simp
    rw [hsplit, map_add, fderiv_prod_left hf_diff v,
      fderiv_prod_right hf_diff (fderiv ℝ yHat xStar v),
      fderiv_slice_y_eq_zero_iff_gradY.mpr (hy_grad xStar), zero_apply, add_zero] at h0
    exact h0
  have hxStar_min : ∀ x, f (xStar, yStar) ≤ f (x, yStar) := fun x => by
    have hd : DifferentiableAt ℝ (fun x' => f (x', yStar)) xStar :=
      hf_diff.comp xStar (differentiableAt_id.prodMk (differentiableAt_const yStar))
    have hu := isUniqueMinOn_of_strongConvexOn_fderiv_eq_zero hμ_pos (hconv yStar (Set.mem_univ _))
      (Set.mem_univ xStar) hd (fderiv_slice_x_eq_zero_iff_gradX.mpr hxStar_gradX)
    by_cases hx : x = xStar
    · subst hx; rfl
    · exact (hu.2 x (Set.mem_univ x) hx).le
  have hsad : IsGlobalSaddlePoint f xStar yStar := fun x _ y _ =>
    le_trans (hyStar_max y) (hxStar_min x)
  refine ⟨(xStar, yStar), hsad, fun ⟨x', y'⟩ hsad' => ?_⟩
  have hstrict := isStrictGlobalSaddlePoint_of_global hsad hscc'
  have h1 : f (xStar, y') ≤ f (xStar, yStar) := hsad xStar (Set.mem_univ _) y' (Set.mem_univ _)
  have h2 : f (xStar, yStar) ≤ f (x', yStar) := hsad x' (Set.mem_univ _) yStar (Set.mem_univ _)
  have h3 : f (x', yStar) ≤ f (x', y') := hsad' x' (Set.mem_univ _) yStar (Set.mem_univ _)
  have h4 : f (x', y') ≤ f (xStar, y') := hsad' xStar (Set.mem_univ _) y' (Set.mem_univ _)
  have hx_eq : x' = xStar := by_contra fun hne => absurd (hstrict.1 x' hne) (by linarith)
  have hy_eq : y' = yStar := by_contra fun hne => absurd (hstrict.2 y' hne) (by linarith)
  ext <;> simp [hx_eq, hy_eq]

/-! ### Section 4: Segment MVT Response Deviation Bounds -/

private lemma norm_weighted_response_sub_le {m₁ m₂ : ℕ}
    (S₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (S₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (hS₂ : IsUnit S₂.det)
    {E : Set (EuclideanSpace ℝ (Fin m₂))} (hE : Convex ℝ E)
    {zStar z : EuclideanSpace ℝ (Fin m₂)} (hzStar : zStar ∈ E) (hz : z ∈ E)
    {wStar : EuclideanSpace ℝ (Fin m₁)}
    {φ : EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁)}
    (hφ_diff : ∀ z' ∈ E, DifferentiableAt ℝ φ z')
    (hφ_star : φ zStar = wStar)
    (M : EuclideanSpace ℝ (Fin m₂) → Matrix (Fin m₁) (Fin m₂) ℝ)
    (M₀ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (hφ_jac : ∀ z' ∈ E, jacobianMat φ z' = -M z')
    {δ : ℝ} (hδ_bound : ∀ z' ∈ segment ℝ zStar z, ‖S₁ * (M z' - M₀) * S₂⁻¹‖ ≤ δ) :
    ‖WithLp.toLp 2 (S₁ *ᵥ (φ z - wStar).ofLp) +
        WithLp.toLp 2 ((S₁ * M₀ * S₂⁻¹) *ᵥ (S₂ *ᵥ (z - zStar).ofLp))‖ ≤
      δ * ‖WithLp.toLp 2 (S₂ *ᵥ (z - zStar).ofLp)‖ := by
  let L₁ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₁) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S₁
  let d : EuclideanSpace ℝ (Fin m₂) := z - zStar
  let c : EuclideanSpace ℝ (Fin m₁) := WithLp.toLp 2 ((S₁ * M₀) *ᵥ d.ofLp)
  let Φ : ℝ → EuclideanSpace ℝ (Fin m₁) := fun t => L₁ (φ (zStar + t • d) - wStar) + t • c
  have hc_eq : c = WithLp.toLp 2 ((S₁ * M₀ * S₂⁻¹) *ᵥ (S₂ *ᵥ d.ofLp)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (S₁ * M₀) S₂⁻¹ S₂, Matrix.nonsing_inv_mul _ hS₂,
      Matrix.mul_one]
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hφ_star]
  have hΦ1 : Φ 1 = WithLp.toLp 2 (S₁ *ᵥ (φ z - wStar).ofLp) +
      WithLp.toLp 2 ((S₁ * M₀ * S₂⁻¹) *ᵥ (S₂ *ᵥ d.ofLp)) := by
    have hzd : zStar + (1 : ℝ) • d = z := by simp [d]
    have hL : L₁ (φ z - wStar) = WithLp.toLp 2 (S₁ *ᵥ (φ z - wStar).ofLp) := rfl
    dsimp only [Φ]; rw [hzd, hL, one_smul, hc_eq]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, zStar + t • d ∈ segment ℝ zStar z := fun t ht =>
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t,
      by simp only [d, smul_sub, sub_smul, one_smul]; abel⟩
  have hE_seg : segment ℝ zStar z ⊆ E := hE.segment_subset hzStar hz
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ
        (-WithLp.toLp 2 ((S₁ * (M (zStar + t • d) - M₀) * S₂⁻¹) *ᵥ (S₂ *ᵥ d.ofLp)))
        (Set.Icc (0 : ℝ) 1) t := fun t ht => by
    let z' := zStar + t • d
    have hz'_E : z' ∈ E := hE_seg (hseg t ht)
    have hline : HasDerivAt (fun s : ℝ => zStar + s • d) d t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add zStar
    have hL_d := L₁.hasFDerivAt.comp_hasDerivAt t
      (((hφ_diff z' hz'_E).hasFDerivAt.comp_hasDerivAt t hline).sub_const wStar)
    have hc_d : HasDerivAt (fun s : ℝ => s • c) c t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const c
    have hsum : HasDerivAt Φ (L₁ (fderiv ℝ φ z' d) + c) t := hL_d.add hc_d
    have hval : L₁ (fderiv ℝ φ z' d) + c =
        -WithLp.toLp 2 ((S₁ * (M z' - M₀) * S₂⁻¹) *ᵥ (S₂ *ᵥ d.ofLp)) := by
      rw [fderiv_eq_toLp_jacobianMat_mulVec, hφ_jac z' hz'_E]
      ext i
      have hL1 : (L₁ (WithLp.toLp 2 ((-M z') *ᵥ d.ofLp))).ofLp i =
          (-(S₁ * M z') *ᵥ d.ofLp) i := by
        change (S₁ *ᵥ ((-M z') *ᵥ d.ofLp)) i = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mulVec]
      have hinv : ((S₁ * (M z' - M₀) * S₂⁻¹) *ᵥ (S₂ *ᵥ d.ofLp)) =
          (S₁ * (M z' - M₀)) *ᵥ d.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (S₁ * (M z' - M₀)) S₂⁻¹ S₂,
          Matrix.nonsing_inv_mul _ hS₂, Matrix.mul_one]
      have hsub : (-(S₁ * M z') *ᵥ d.ofLp) i + ((S₁ * M₀) *ᵥ d.ofLp) i =
          -(((S₁ * (M z' - M₀)) *ᵥ d.ofLp) i) := by
        simp only [Matrix.mul_sub, Matrix.neg_mulVec, Matrix.sub_mulVec, Pi.neg_apply,
          Pi.sub_apply]
        ring
      simp only [PiLp.add_apply, PiLp.neg_apply]; rw [hL1, hinv]; exact hsub
    rw [hval] at hsum; exact hsum.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖-WithLp.toLp 2 ((S₁ * (M (zStar + t • d) - M₀) * S₂⁻¹) *ᵥ (S₂ *ᵥ d.ofLp))‖ ≤
        δ * ‖WithLp.toLp 2 (S₂ *ᵥ d.ofLp)‖ := fun t ht => by
    rw [norm_neg]
    have hle1 : ‖WithLp.toLp 2
        ((S₁ * (M (zStar + t • d) - M₀) * S₂⁻¹) *ᵥ
          (WithLp.toLp 2 (S₂ *ᵥ d.ofLp)).ofLp)‖ ≤
        ‖S₁ * (M (zStar + t • d) - M₀) * S₂⁻¹‖ * ‖WithLp.toLp 2 (S₂ *ᵥ d.ofLp)‖ :=
      Matrix.l2_opNorm_mulVec _ _
    exact hle1.trans (mul_le_mul_of_nonneg_right
      (hδ_bound (zStar + t • d) (hseg t (Set.Ico_subset_Icc_self ht))) (norm_nonneg _))
  simpa only [hΦ0, hΦ1, sub_zero, d] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

/-- Segment mean-value bound for the weighted deviation of `x̂(y)` from its linearization at
`(x*, y*)` (`gecco.tex:1897-1899`). -/
theorem norm_weighted_xHat_sub_le {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Eyy : Set (EuclideanSpace ℝ (Fin n))}
    {xHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (Sx : Matrix (Fin m) (Fin m) ℝ) (Sy : Matrix (Fin n) (Fin n) ℝ)
    (hSy : IsUnit Sy.det)
    (hEyy : Convex ℝ Eyy) (hyStar : yStar ∈ Eyy) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Eyy)
    (hxHat_diff : ∀ y' ∈ Eyy, DifferentiableAt ℝ xHat y')
    (hxHat_star : xHat yStar = xStar)
    (hxHat_jac : ∀ y' ∈ Eyy,
      jacobianMat xHat y' = -(hessXX f (xHat y', y'))⁻¹ * hessXY f (xHat y', y'))
    {δ : ℝ}
    (hδ_bound : ∀ y' ∈ segment ℝ yStar y,
      ‖Sx * deltaXY f xStar yStar (xHat y') y' * Sy⁻¹‖ ≤ δ) :
    ‖WithLp.toLp 2 (Sx *ᵥ (xHat y - xStar).ofLp) +
        WithLp.toLp 2 ((Sx * (hessXX f (xStar, yStar))⁻¹ * hessXY f (xStar, yStar) * Sy⁻¹) *ᵥ
          (Sy *ᵥ (y - yStar).ofLp))‖ ≤
      δ * ‖WithLp.toLp 2 (Sy *ᵥ (y - yStar).ofLp)‖ := by
  simpa only [Matrix.mul_assoc] using norm_weighted_response_sub_le Sx Sy hSy hEyy hyStar hy
    hxHat_diff hxHat_star (fun y' => (hessXX f (xHat y', y'))⁻¹ * hessXY f (xHat y', y'))
    ((hessXX f (xStar, yStar))⁻¹ * hessXY f (xStar, yStar))
    (fun y' hy' => by simpa [Matrix.neg_mul] using hxHat_jac y' hy')
    (fun y' hy' => by simpa only [deltaXY_def] using hδ_bound y' hy')

/-- Segment mean-value bound for the weighted deviation of `ŷ(x)` from its linearization at
`(x*, y*)` (`gecco.tex:1911-1914`). -/
theorem norm_weighted_yHat_sub_le {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Exx : Set (EuclideanSpace ℝ (Fin m))}
    {yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (Sx : Matrix (Fin m) (Fin m) ℝ) (Sy : Matrix (Fin n) (Fin n) ℝ)
    (hSx : IsUnit Sx.det)
    (hExx : Convex ℝ Exx) (hxStar : xStar ∈ Exx) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Exx)
    (hyHat_diff : ∀ x' ∈ Exx, DifferentiableAt ℝ yHat x')
    (hyHat_star : yHat xStar = yStar)
    (hyHat_jac : ∀ x' ∈ Exx,
      jacobianMat yHat x' = -(hessYY f (x', yHat x'))⁻¹ * hessYX f (x', yHat x'))
    {δ : ℝ}
    (hδ_bound : ∀ x' ∈ segment ℝ xStar x,
      ‖Sy * deltaYX f xStar yStar x' (yHat x') * Sx⁻¹‖ ≤ δ) :
    ‖WithLp.toLp 2 (Sy *ᵥ (yHat x - yStar).ofLp) +
        WithLp.toLp 2 ((Sy * (hessYY f (xStar, yStar))⁻¹ * hessYX f (xStar, yStar) * Sx⁻¹) *ᵥ
          (Sx *ᵥ (x - xStar).ofLp))‖ ≤
      δ * ‖WithLp.toLp 2 (Sx *ᵥ (x - xStar).ofLp)‖ := by
  simpa only [Matrix.mul_assoc] using norm_weighted_response_sub_le Sy Sx hSx hExx hxStar hx
    hyHat_diff hyHat_star (fun x' => (hessYY f (x', yHat x'))⁻¹ * hessYX f (x', yHat x'))
    ((hessYY f (xStar, yStar))⁻¹ * hessYX f (xStar, yStar))
    (fun x' hx' => by simpa [Matrix.neg_mul] using hyHat_jac x' hx')
    (fun x' hx' => by simpa only [deltaYX_def] using hδ_bound x' hx')

end

end Papers.arxiv_2103_15985
