module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2106_10663.GeodesicMetric
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.MeanInequalities

/-!
# Concrete Geodesic Metric Families and Minkowski Support-Function Repair

Concrete control-set fields and support Hamiltonians from Remark 2.2 and Remark 2.4 of
Camilli–Festa (`arXiv:2106.10663v3`): conformal isotropic control sets $C(x) = a(x) B(0, 1)$,
Euclidean distance ($a \equiv 1$), Riemannian control sets $C(x) = A(x) B(0, 1)$ and positive
definite matrix square roots $C(x) = A(x)^{1/2} B(0, 1)$ (including the anisotropic metric
`anidistMetricMatrix` of Figure `anidist.png`), Minkowski $L^s$ unit balls ($1 \le s$, $s = 1$,
$s = \infty$ Chebyshev ball, and non-convexity for $s = 1/2$ in Figure `Minkowski.eps`) with
their exact geodesic distances and dual-norm support Hamiltonians alongside a counterexample to
Remark 2.4(1)'s printed formula $|p|^2 / \|p\|_s$, and pointwise maxima
$H(x, p) = \max_n H_n(x, p)$ with their convex-hull union control fields.

## Main declarations

* `conformalControlField`, `supportHamiltonian_conformal`, `isAdmissible_conformalControlField`,
  `euclideanControlField`, `isAdmissible_euclideanControlField`, `geodesicDist_euclidean`:
  conformal isotropic and Euclidean specialization ($d_C(x, y) = \mathrm{dist}(x, y)$,
  $H(x, p) = \|p\|$).
* `riemannianControlField`, `supportHamiltonian_riemannian`, `riemannianControlFieldOfMatrix`,
  `supportHamiltonian_riemannianOfMatrix`, `isAdmissible_riemannianControlField`,
  `closedBall_subset_riemannianControlFieldOfMatrix`,
  `isAdmissible_riemannianControlFieldOfMatrix`,
  `anidistMetricMatrix`, `anidistMetricMatrix_posDef`, `supportHamiltonian_anidist`:
  Riemannian control fields $C(x) = A(x) \overline{B}(0, 1)$ and
  $C(x) = A(x)^{1/2} \overline{B}(0, 1)$, quadratic-form Hamiltonians, admissibility, and the
  2D discontinuous anisotropic metric example.
* `lpNorm`, `lpNorm_eq_piLp_norm`, `minkowskiBall`, `mem_minkowskiBall_iff`,
  `isAdmissible_minkowskiBall`,
  `geodesicDist_minkowski`, `supportHamiltonian_minkowski_sharp`,
  `supportHamiltonian_minkowski_one`, `chebyshevBall`, `mem_chebyshevBall_iff`,
  `supportHamiltonian_chebyshev`, `geodesicDist_chebyshev`, `not_convex_lpUnitBall_half`,
  `minkowski_printed_hamiltonian_counterexample`: Minkowski $L^s$ admissibility, geodesic
  distance $d_C(x, y) = \|x - y\|_s$, sharp dual-norm support Hamiltonian ($s > 1$ and $s = 1$),
  $L^\infty$ Chebyshev ball ($s = \infty$), non-convexity at $s = 1/2$, and counterexample at
  $d = 2, s = 3, p = (1, 2)$.
* `pointwiseMaxHamiltonian`, `pointwiseMaxHamiltonian_properties`,
  `convexHullUnionControlField`, `mem_convexHullUnionControlField_iff`,
  `supportHamiltonian_convexHullUnion`, `isAdmissible_convexHullUnionControlField`: closure of
  nonnegativity, positive homogeneity, convexity, and Lipschitz continuity under finite pointwise
  maxima, and their realizing convex-hull union control fields.

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Remark 2.2: `euclideanControlField`, `isAdmissible_euclideanControlField`,
  `geodesicDist_euclidean`.
* Remark 2.4 (`\label{rem:ex_dist}` and Figure `\label{figmi}`): `conformalControlField`,
  `supportHamiltonian_conformal`, `isAdmissible_conformalControlField`,
  `riemannianControlField`, `supportHamiltonian_riemannian`, `riemannianControlFieldOfMatrix`,
  `supportHamiltonian_riemannianOfMatrix`, `isAdmissible_riemannianControlField`,
  `closedBall_subset_riemannianControlFieldOfMatrix`,
  `isAdmissible_riemannianControlFieldOfMatrix`,
  `anidistMetricMatrix`, `anidistMetricMatrix_posDef`, `supportHamiltonian_anidist`,
  `lpNorm_eq_piLp_norm`, `isAdmissible_minkowskiBall`, `geodesicDist_minkowski`,
  `supportHamiltonian_minkowski_sharp`,
  `supportHamiltonian_minkowski_one`, `chebyshevBall`, `supportHamiltonian_chebyshev`,
  `geodesicDist_chebyshev`, `not_convex_lpUnitBall_half`,
  `minkowski_printed_hamiltonian_counterexample`, `pointwiseMaxHamiltonian`,
  `pointwiseMaxHamiltonian_properties`, `convexHullUnionControlField`,
  `supportHamiltonian_convexHullUnion`, `isAdmissible_convexHullUnionControlField`.

## Formalization notes

Remark 2.4(1) states that for
$C(x) = \{q \in \mathbb{R}^d : \|q\|_s \le 1\}$ with $s > 1$, $H(x, p) = |p|^2 / \|p\|_s$.
The true support function is the dual norm $\|p\|_{s'}$ ($1/s + 1/s' = 1$);
`minkowski_printed_hamiltonian_counterexample` refutes the printed formula at
$d = 2, s = 3, p = (1, 2)$ and `supportHamiltonian_minkowski_sharp` establishes the exact one.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section ConformalAndRiemannian

variable {d : ℕ}

/-- Closed unit Euclidean ball in `EuclideanSpace ℝ (Fin d)` packaged as a `ConvexBody`. -/
def unitClosedBallBody : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := Metric.closedBall 0 1
  isCompact' := isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)
  convex' := convex_closedBall 0 1
  nonempty' := Metric.nonempty_closedBall.mpr zero_le_one

/-- Conformal isotropic control field `C(x) = a(x) • closedBall 0 1` (`0 < a x`, Remark 2.4(2)). -/
def conformalControlField
    (a : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
  a x • unitClosedBallBody

/-- Support Hamiltonian of the conformal isotropic control field is `a(x) * ‖p‖`
(Remark 2.4(2)). -/
theorem supportHamiltonian_conformal
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (ha : ∀ x, 0 < a x)
    (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (conformalControlField a) x p = a x * ‖p‖ := by
  rw [supportHamiltonian_def]
  have hunit :
      ((unitClosedBallBody (d := d) : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) =
        Metric.closedBall 0 1 := rfl
  have hset : ((conformalControlField a x : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.closedBall 0 (a x) := by
    rw [conformalControlField, ConvexBody.coe_smul, hunit]
    ext q
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, fun hq ↦ ⟨(a x)⁻¹ • q, ?_, by rw [smul_smul, mul_inv_cancel₀ (ha x).ne', one_smul]⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (ha x).le]
      exact (mul_le_mul_of_nonneg_left hw (ha x).le).trans_eq (mul_one _)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ha x).le)]
      exact (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (ha x).le)).trans_eq
        (inv_mul_cancel₀ (ha x).ne')
  rw [hset]
  have hbdd :
      BddAbove ((fun q ↦ ⟪p, q⟫) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a x)) :=
    ((isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := a x)).image
      (continuous_const.inner continuous_id)).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Metric.nonempty_closedBall.mpr (ha x).le).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    exact (real_inner_le_norm p q).trans
      ((mul_le_mul_of_nonneg_left hq (norm_nonneg p)).trans_eq (mul_comm _ _))
  · by_cases hp : p = 0
    · subst hp; simp only [norm_zero, mul_zero]
      exact le_csSup hbdd ⟨0, Metric.mem_closedBall_self (ha x).le, by simp⟩
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      refine le_csSup hbdd ⟨(a x / ‖p‖) • p, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg (ha x).le hp_pos.le), div_mul_cancel₀ _ hp_pos.ne']
      · dsimp only
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hp_pos.ne']

/-- Euclidean control field `C(x) = closedBall 0 1` (Remark 2.2 and Remark 2.4(2) with `a ≡ 1`). -/
def euclideanControlField :
    EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)) :=
  fun _ ↦ unitClosedBallBody

/-- The Euclidean control field is `(1, 1)`-admissible and centrally symmetric. -/
theorem isAdmissible_euclideanControlField :
    IsAdmissibleControlField (euclideanControlField (d := d)) 1 1 ∧
      IsCentrallySymmetricControl (euclideanControlField (d := d)) := by
  refine ⟨⟨zero_lt_one, zero_lt_one, fun _ ↦ ?_,
    fun _ _ ↦ by simp [euclideanControlField, dist_self], fun _ ↦ Subset.rfl⟩,
    fun _ q hq ↦ ?_⟩
  · change (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 1; simp [zero_le_one]
  · change -q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    change q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 at hq
    simpa [Metric.mem_closedBall, dist_zero_right] using hq

/-- In the Euclidean case `C(x) = closedBall 0 1`, `d_C(x, y) = dist x y` and `H(x, p) = ‖p‖`
(Remark 2.2). -/
theorem geodesicDist_euclidean (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist euclideanControlField x y = dist x y ∧
      supportHamiltonian euclideanControlField x y = ‖y‖ := by
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  refine ⟨le_antisymm (by simpa using geodesicDist_le_inv_mul_dist hadm x y) ?_, ?_⟩
  · have hlow := dist_le_mul_geodesicDist_of_bounded hadm zero_lt_one (fun _ ↦ by
      change Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ Metric.closedBall 0 1
      exact Subset.rfl) x y
    simpa using hlow
  · have hconf := supportHamiltonian_conformal (d := d) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) x y
    rw [show conformalControlField (d := d) (fun _ ↦ 1) =
      euclideanControlField from by ext z w; simp [conformalControlField, euclideanControlField]]
      at hconf
    simpa using hconf

/-- Riemannian control field `C(x) = A(x) (closedBall 0 1)` (Remark 2.4(3), where `A(x)` is the
symmetric positive-definite square root of the metric tensor). -/
def riemannianControlField
    (A : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := (A x) '' Metric.closedBall 0 1
  isCompact' :=
    (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).image (A x).continuous
  convex' := (convex_closedBall 0 1).linear_image (A x).toLinearMap
  nonempty' := (Metric.nonempty_closedBall.mpr zero_le_one).image _

/-- Support Hamiltonian of the Riemannian control field `C(x) = A(x) (closedBall 0 1)` is
`Real.sqrt ⟪((A x) * ContinuousLinearMap.adjoint (A x)) p, p⟫` (Remark 2.4(3)). -/
theorem supportHamiltonian_riemannian
    (A : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (riemannianControlField A) x p =
      Real.sqrt ⟪((A x) * ContinuousLinearMap.adjoint (A x)) p, p⟫ := by
  let qstar : EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.adjoint (A x) p
  have hinner_sq : ⟪((A x) * ContinuousLinearMap.adjoint (A x)) p, p⟫ = ‖qstar‖ ^ 2 := by
    change ⟪(A x) (ContinuousLinearMap.adjoint (A x) p), p⟫ = ‖qstar‖ ^ 2
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hinner_sq, Real.sqrt_sq (norm_nonneg qstar), supportHamiltonian_def]
  change sSup ((fun q ↦ ⟪p, q⟫) '' ((A x) '' Metric.closedBall 0 1)) = ‖qstar‖
  have hbdd : BddAbove ((fun q ↦ ⟪p, q⟫) '' ((A x) '' Metric.closedBall 0 1)) :=
    (((isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).image
      (A x).continuous).image (continuous_const.inner continuous_id)).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (((Metric.nonempty_closedBall.mpr zero_le_one).image _).image _) ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    dsimp only; rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (real_inner_le_norm qstar w).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg qstar)).trans_eq (mul_one _))
  · by_cases hq0 : qstar = 0
    · simp only [hq0, norm_zero]
      exact le_csSup hbdd ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩, by simp⟩
    · have hq_pos : 0 < ‖qstar‖ := norm_pos_iff.mpr hq0
      refine le_csSup hbdd ⟨A x ((‖qstar‖⁻¹) • qstar), ⟨(‖qstar‖⁻¹) • qstar, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
      · dsimp only
        rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hq_pos.ne']; rfl

private lemma hausdorffDist_le_of_symm
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u w, ∀ q ∈ (C u : Set (EuclideanSpace ℝ (Fin d))),
      ∃ q' ∈ (C w : Set (EuclideanSpace ℝ (Fin d))), dist q q' ≤ L * dist u w)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (C x) (C y) ≤ L * dist x y := by
  rw [← ConvexBody.hausdorffDist_coe]
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hL dist_nonneg) (h x y) fun q hq ↦ ?_
  obtain ⟨q', hq', hdist⟩ := h y x q hq
  exact ⟨q', hq', by rw [dist_comm y x] at hdist; exact hdist⟩

/-- The conformal isotropic control field `C(x) = a(x) • closedBall 0 1` is `(L, δ)`-admissible
whenever `0 < L`, `0 < δ ≤ a(x)` for all `x`, and `a` is `L`-Lipschitz (Remark 2.4(2)). -/
theorem isAdmissible_conformalControlField
    {a : EuclideanSpace ℝ (Fin d) → ℝ} {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ a x) (hlip : LipschitzWith ⟨L, hL.le⟩ a) :
    IsAdmissibleControlField (conformalControlField a) L δ := by
  have hunit :
      ((unitClosedBallBody (d := d) : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) =
        Metric.closedBall 0 1 := rfl
  refine ⟨hL, hδ, fun x ↦ ?_, hausdorffDist_le_of_symm hL.le (fun u v q hq ↦ ?_),
    fun x q hq ↦ ?_⟩
  · rw [← SetLike.mem_coe, conformalControlField, ConvexBody.coe_smul, hunit]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  · rw [conformalControlField, ConvexBody.coe_smul, hunit] at hq ⊢
    rcases hq with ⟨w, hw, rfl⟩
    refine ⟨a v • w, ⟨w, hw, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    exact (mul_le_mul (hlip.dist_le_mul u v) (mem_closedBall_zero_iff.mp hw) (norm_nonneg w)
      (mul_nonneg hL.le dist_nonneg)).trans_eq (mul_one _)
  · rw [Metric.mem_closedBall, dist_zero_right] at hq
    rw [conformalControlField, ConvexBody.coe_smul, hunit]
    have hax : 0 < a x := hδ.trans_le (hlow x)
    refine ⟨(a x)⁻¹ • q, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hax.ne', one_smul]⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hax.le)]
    exact (mul_le_mul_of_nonneg_left (hq.trans (hlow x)) (inv_nonneg.mpr hax.le)).trans_eq
      (inv_mul_cancel₀ hax.ne')

/-- Riemannian control field `C(x) = A(x)^{1/2} (closedBall 0 1)` induced by a matrix field `A(x)`
(Remark 2.4(3)). -/
def riemannianControlFieldOfMatrix
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
  riemannianControlField (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A z))) x

/-- Support Hamiltonian of `riemannianControlFieldOfMatrix A` for positive definite `A` is
`Real.sqrt ⟪Matrix.toEuclideanLin (A x) p, p⟫` (Remark 2.4(3)). -/
theorem supportHamiltonian_riemannianOfMatrix
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x, (A x).PosDef)
    (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (riemannianControlFieldOfMatrix A) x p =
      Real.sqrt ⟪Matrix.toEuclideanLin (A x) p, p⟫ := by
  change supportHamiltonian
    (fun z ↦ riemannianControlField (fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A w))) z)
    x p = _
  rw [supportHamiltonian_riemannian, Matrix.adjoint_toEuclideanCLM, ← map_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, (hA x).posSemidef.sqrt_mul_transpose_sqrt,
    Matrix.toEuclideanCLM_apply]

/-- Uniform ball inclusion `closedBall 0 δ ⊆ riemannianControlFieldOfMatrix A x` for a uniformly
`δ`-coercive positive-definite matrix field `A` (Remark 2.4(3)). -/
theorem closedBall_subset_riemannianControlFieldOfMatrix
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ x, (A x).PosDef) {δ : ℝ} (hδ : 0 < δ)
    (hcoerc : ∀ x ξ, δ ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
      (riemannianControlFieldOfMatrix A x : Set (EuclideanSpace ℝ (Fin d))) := by
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A x))
  have hS_adj : S.adjoint = S := by
    rw [Matrix.adjoint_toEuclideanCLM,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A x))).isHermitian.eq]
  have hS_mul : S * S = Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) := by
    rw [← map_mul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)),
      CFC.sqrt_mul_sqrt_self (A x) (hA x).posSemidef.nonneg]
  have hcoerc_S : ∀ ξ : EuclideanSpace ℝ (Fin d), δ * ‖ξ‖ ≤ ‖S ξ‖ := by
    intro ξ
    have hsq : (δ * ‖ξ‖) ^ 2 ≤ ‖S ξ‖ ^ 2 := by
      calc (δ * ‖ξ‖) ^ 2 = δ ^ 2 * ‖ξ‖ ^ 2 := by ring
        _ ≤ ⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫ := hcoerc x ξ
        _ = ⟪(S * S) ξ, ξ⟫ := by rw [hS_mul, Matrix.toEuclideanCLM_apply]
        _ = ⟪S ξ, S.adjoint ξ⟫ := (ContinuousLinearMap.adjoint_inner_right S (S ξ) ξ).symm
        _ = ⟪S ξ, S ξ⟫ := by rw [hS_adj]
        _ = ‖S ξ‖ ^ 2 := real_inner_self_eq_norm_sq (S ξ)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hinj : Function.Injective S.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hSξ : S ξ = 0 := hξ
    have h0 : δ * ‖ξ‖ ≤ 0 := (hcoerc_S ξ).trans (by simp [hSξ])
    have hnorm0 : ‖ξ‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg ξ))
  have hsurj : Function.Surjective S := LinearMap.surjective_of_injective hinj
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right] at hq
  obtain ⟨ξ, rfl⟩ := hsurj q
  refine ⟨ξ, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (mul_le_mul_iff_right₀ hδ).mp ((hcoerc_S ξ).trans (hq.trans_eq (mul_one δ).symm))

/-- A Riemannian control field `C(x) = B(x) (closedBall 0 1)` induced by `L`-Lipschitz and
uniformly `δ`-coercive linear automorphisms `B(x)` is `(L, δ)`-admissible (Remark 2.4(3)). -/
theorem isAdmissible_riemannianControlField
    {B : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hlip : ∀ x y,
      ‖(B x : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        (B y : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ L * dist x y)
    (hcoerc : ∀ x ξ, δ * ‖ξ‖ ≤ ‖B x ξ‖) :
    IsAdmissibleControlField
      (fun x ↦ riemannianControlField
        (fun z ↦ (B z : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) x)
      L δ := by
  refine ⟨hL, hδ, fun x ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩,
    hausdorffDist_le_of_symm hL.le (fun u v _ hmem ↦ ?_), fun x q hq ↦ ?_⟩
  · rcases hmem with ⟨w, hw, rfl⟩
    refine ⟨B v w, ⟨w, hw, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact ((ContinuousLinearMap.le_opNorm
      ((B u : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        (B v : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) w).trans
      (mul_le_mul (hlip u v) (mem_closedBall_zero_iff.mp hw) (norm_nonneg w)
        (mul_nonneg hL.le dist_nonneg))).trans_eq (mul_one _)
  · rw [Metric.mem_closedBall, dist_zero_right] at hq
    refine ⟨(B x).symm q, ?_, (B x).apply_symm_apply q⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mul_le_mul_iff_right₀ hδ).mp ((hcoerc x ((B x).symm q)).trans
      (by rw [(B x).apply_symm_apply]; exact hq.trans_eq (mul_one δ).symm))

private lemma inner_sqrt_ge_of_coercive
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (hcoerc : ∀ ξ : EuclideanSpace ℝ (Fin d), δ ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin A ξ, ξ⟫)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    δ * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) ξ, ξ⟫ := by
  let SMat : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hSMat_psd : SMat.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hSMat_herm : SMat.IsHermitian := hSMat_psd.isHermitian
  let b := hSMat_herm.eigenvectorBasis
  have hS_sq : SMat * SMat = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSMat_symm : (Matrix.toEuclideanLin SMat).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hSMat_herm
  have heig : ∀ i : Fin d, δ ≤ hSMat_herm.eigenvalues i := fun i ↦ by
    have hnn : 0 ≤ hSMat_herm.eigenvalues i := hSMat_psd.eigenvalues_nonneg i
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hmul : Matrix.toEuclideanLin SMat (b i) = hSMat_herm.eigenvalues i • b i := by
      rw [Matrix.toLpLin_apply, hSMat_herm.mulVec_eigenvectorBasis i]; rfl
    have hsq : δ ^ 2 ≤ (hSMat_herm.eigenvalues i) ^ 2 := by
      calc δ ^ 2 = δ ^ 2 * ‖b i‖ ^ 2 := by rw [hnorm, one_pow, mul_one]
        _ ≤ ⟪Matrix.toEuclideanLin A (b i), b i⟫ := hcoerc (b i)
        _ = ⟪Matrix.toEuclideanLin SMat (Matrix.toEuclideanLin SMat (b i)), b i⟫ := by
            rw [← hS_sq, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = ⟪Matrix.toEuclideanLin SMat (b i), Matrix.toEuclideanLin SMat (b i)⟫ :=
            hSMat_symm (Matrix.toEuclideanLin SMat (b i)) (b i)
        _ = (hSMat_herm.eigenvalues i) ^ 2 := by
            rw [hmul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
              hnorm]
            ring
    nlinarith [sq_nonneg (hSMat_herm.eigenvalues i - δ)]
  have hrepr : ξ = ∑ i : Fin d, ⟪b i, ξ⟫ • b i := (b.sum_repr' ξ).symm
  have hS_apply : Matrix.toEuclideanCLM (𝕜 := ℝ) SMat ξ =
      ∑ i : Fin d, (hSMat_herm.eigenvalues i * ⟪b i, ξ⟫) • b i := by
    conv_lhs => rw [hrepr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      hSMat_herm.mulVec_eigenvectorBasis i]
    change ⟪b i, ξ⟫ • ((hSMat_herm.eigenvalues i : ℝ) • b i) = _
    rw [smul_smul, mul_comm]
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, ⟪b i, ξ⟫ ^ 2 := (b.sum_sq_inner_right ξ).symm
  have hinner_eq : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) SMat ξ, ξ⟫ =
      ∑ i : Fin d, hSMat_herm.eigenvalues i * ⟪b i, ξ⟫ ^ 2 := by
    rw [hS_apply]
    conv_lhs => arg 2; rw [hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, b.inner_eq_one i]
      ring
    · intro j _ hji
      rw [real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner_eq, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)

private lemma opNorm_sqrt_sub_sqrt_le
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (hcoerc₁ : ∀ ξ : EuclideanSpace ℝ (Fin d), δ ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin A₁ ξ, ξ⟫)
    (hcoerc₂ : ∀ ξ : EuclideanSpace ℝ (Fin d), δ ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin A₂ ξ, ξ⟫) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A₁) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A₂)‖ ≤
      (2 * δ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖ := by
  let S₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A₁)
  let S₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A₂)
  let XMat : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A₁ - CFC.sqrt A₂
  have hS₁_herm : (CFC.sqrt A₁).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A₁)).isHermitian
  have hS₂_herm : (CFC.sqrt A₂).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A₂)).isHermitian
  have hX_herm : XMat.IsHermitian := hS₁_herm.sub hS₂_herm
  let b := hX_herm.eigenvectorBasis
  have hX_sq : S₁ * (S₁ - S₂) + (S₁ - S₂) * S₂ = Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂) := by
    have h₁ : S₁ * S₁ = Matrix.toEuclideanCLM (𝕜 := ℝ) A₁ := by
      rw [← map_mul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)),
        CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg]
    have h₂ : S₂ * S₂ = Matrix.toEuclideanCLM (𝕜 := ℝ) A₂ := by
      rw [← map_mul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)),
        CFC.sqrt_mul_sqrt_self A₂ hA₂.posSemidef.nonneg]
    calc S₁ * (S₁ - S₂) + (S₁ - S₂) * S₂
        = (S₁ * S₁ - S₁ * S₂) + (S₁ * S₂ - S₂ * S₂) := by rw [mul_sub, sub_mul]
      _ = S₁ * S₁ - S₂ * S₂ := sub_add_sub_cancel _ _ _
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) A₁ - Matrix.toEuclideanCLM (𝕜 := ℝ) A₂ := by rw [h₁, h₂]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂) := (map_sub _ _ _).symm
  have hS₁_adj : S₁.adjoint = S₁ := by
    rw [Matrix.adjoint_toEuclideanCLM, hS₁_herm.eq]
  have heig : ∀ i : Fin d,
      |hX_herm.eigenvalues i| ≤ (2 * δ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖ :=
    fun i ↦ by
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      have hmul : (S₁ - S₂) (b i) = hX_herm.eigenvalues i • b i := by
        rw [← map_sub (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)), Matrix.toEuclideanCLM_apply,
          Matrix.toLpLin_apply, hX_herm.mulVec_eigenvectorBasis i]; rfl
      have hinner_diff :
          hX_herm.eigenvalues i * (⟪S₁ (b i), b i⟫ + ⟪S₂ (b i), b i⟫) =
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂) (b i), b i⟫ := by
        have hterm₁ : hX_herm.eigenvalues i * ⟪S₁ (b i), b i⟫ =
            ⟪(S₁ * (S₁ - S₂)) (b i), b i⟫ := by
          calc hX_herm.eigenvalues i * ⟪S₁ (b i), b i⟫
              = ⟪S₁ (b i), hX_herm.eigenvalues i • b i⟫ := by
                  rw [real_inner_smul_right, real_inner_comm]
            _ = ⟪S₁ (b i), (S₁ - S₂) (b i)⟫ := by rw [hmul]
            _ = ⟪S₁.adjoint ((S₁ - S₂) (b i)), b i⟫ := by
                  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
            _ = ⟪(S₁ * (S₁ - S₂)) (b i), b i⟫ := by rw [hS₁_adj]; rfl
        have hterm₂ : hX_herm.eigenvalues i * ⟪S₂ (b i), b i⟫ =
            ⟪((S₁ - S₂) * S₂) (b i), b i⟫ := by
          have hX_adj : (S₁ - S₂).adjoint = S₁ - S₂ := by
            rw [← map_sub (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)),
              Matrix.adjoint_toEuclideanCLM, hX_herm.eq]
          calc hX_herm.eigenvalues i * ⟪S₂ (b i), b i⟫
              = ⟪hX_herm.eigenvalues i • b i, S₂ (b i)⟫ := by
                  rw [real_inner_smul_left, real_inner_comm]
            _ = ⟪(S₁ - S₂) (b i), S₂ (b i)⟫ := by rw [hmul]
            _ = ⟪b i, (S₁ - S₂).adjoint (S₂ (b i))⟫ := by
                  rw [← ContinuousLinearMap.adjoint_inner_right]
            _ = ⟪((S₁ - S₂) * S₂) (b i), b i⟫ := by
                  rw [hX_adj, real_inner_comm]; rfl
        calc hX_herm.eigenvalues i * (⟪S₁ (b i), b i⟫ + ⟪S₂ (b i), b i⟫)
            = hX_herm.eigenvalues i * ⟪S₁ (b i), b i⟫ +
                hX_herm.eigenvalues i * ⟪S₂ (b i), b i⟫ := by ring
          _ = ⟪(S₁ * (S₁ - S₂)) (b i), b i⟫ + ⟪((S₁ - S₂) * S₂) (b i), b i⟫ := by
              rw [hterm₁, hterm₂]
          _ = ⟪(S₁ * (S₁ - S₂) + (S₁ - S₂) * S₂) (b i), b i⟫ := by
              rw [add_apply, inner_add_left]
          _ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂) (b i), b i⟫ := by rw [hX_sq]
      have hpos_sum : 2 * δ ≤ ⟪S₁ (b i), b i⟫ + ⟪S₂ (b i), b i⟫ := by
        have h1 := inner_sqrt_ge_of_coercive hA₁ hδ hcoerc₁ (b i)
        have h2 := inner_sqrt_ge_of_coercive hA₂ hδ hcoerc₂ (b i)
        rw [hnorm, one_pow, mul_one] at h1 h2
        linarith
      have habs_le :
          |hX_herm.eigenvalues i| * (2 * δ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖ := by
        calc |hX_herm.eigenvalues i| * (2 * δ)
            ≤ |hX_herm.eigenvalues i| * |⟪S₁ (b i), b i⟫ + ⟪S₂ (b i), b i⟫| := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [abs_of_nonneg (by linarith)]
                exact hpos_sum
          _ = |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂) (b i), b i⟫| := by
              rw [← abs_mul, hinner_diff]
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂) (b i)‖ * ‖b i‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖ * ‖b i‖) * ‖b i‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖ := by rw [hnorm, mul_one, mul_one]
      exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * δ)).mpr (by rw [mul_comm]; exact habs_le)
  let C : ℝ := (2 * δ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A₁ - A₂)‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  have hrepr : ξ = ∑ i : Fin d, ⟪b i, ξ⟫ • b i := (b.sum_repr' ξ).symm
  have hX_apply : (S₁ - S₂) ξ = ∑ i : Fin d, (hX_herm.eigenvalues i * ⟪b i, ξ⟫) • b i := by
    conv_lhs => rw [hrepr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← map_sub (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)),
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, hX_herm.mulVec_eigenvectorBasis i]
    change ⟪b i, ξ⟫ • ((hX_herm.eigenvalues i : ℝ) • b i) = _
    rw [smul_smul, mul_comm]
  have hX_norm_sq : ‖(S₁ - S₂) ξ‖ ^ 2 = ∑ i : Fin d, (hX_herm.eigenvalues i * ⟪b i, ξ⟫) ^ 2 := by
    rw [hX_apply, ← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, b.inner_eq_one i, mul_one]
    · intro j _ hji
      rw [real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, ⟪b i, ξ⟫ ^ 2 := (b.sum_sq_inner_right ξ).symm
  have hsq : ‖(S₁ - S₂) ξ‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
    calc ‖(S₁ - S₂) ξ‖ ^ 2
        = ∑ i : Fin d, (hX_herm.eigenvalues i) ^ 2 * ⟪b i, ξ⟫ ^ 2 := by
            rw [hX_norm_sq]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin d, C ^ 2 * ⟪b i, ξ⟫ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs (hX_herm.eigenvalues i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
      _ = C ^ 2 * ‖ξ‖ ^ 2 := by rw [← Finset.mul_sum, ← hnorm_sq]
      _ = (C * ‖ξ‖) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg ξ)) hsq

/-- A Riemannian control field `C(x) = A(x)^{1/2} (closedBall 0 1)` induced by a uniformly
positive definite, Lipschitz symmetric matrix field `A(x)` is `(L_A / (2 * δ), δ)`-admissible
(Remark 2.4(3)). -/
theorem isAdmissible_riemannianControlFieldOfMatrix
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_pd : ∀ x, (A x).PosDef) {L_A δ : ℝ} (hLA : 0 < L_A) (hδ : 0 < δ)
    (hcoerc : ∀ x ξ, δ ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫)
    (hlip : ∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x - A y)‖ ≤ L_A * dist x y) :
    IsAdmissibleControlField (riemannianControlFieldOfMatrix A) (L_A / (2 * δ)) δ := by
  refine ⟨div_pos hLA (by positivity), hδ,
    fun x ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩,
    hausdorffDist_le_of_symm (div_pos hLA (by positivity)).le (fun u v q hq ↦ ?_),
    fun x ↦ closedBall_subset_riemannianControlFieldOfMatrix hA_pd hδ hcoerc x⟩
  rcases hq with ⟨w, hw, rfl⟩
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A v)) w, ⟨w, hw, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← sub_apply]
  have hnorm_w : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hdiff := opNorm_sqrt_sub_sqrt_le (hA_pd u) (hA_pd v) hδ (hcoerc u) (hcoerc v)
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A u)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A v))) w‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A u)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A v))‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((2 * δ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A u - A v)‖) * 1 :=
        mul_le_mul hdiff hnorm_w (norm_nonneg w) (by positivity)
    _ ≤ ((2 * δ)⁻¹ * (L_A * dist u v)) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlip u v) (by positivity))
          zero_le_one
    _ = L_A / (2 * δ) * dist u v := by ring

/-- Anisotropic 2D metric tensor `A(x) = diag(1, (1 - 0.8 * χ_{|x_2| < 0.2})^2)` from Figure
`anidist.png` (Remark 2.4). -/
def anidistMetricMatrix (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, (1 - 0.8 * if |x 1| < 0.2 then (1 : ℝ) else 0) ^ 2]

/-- `anidistMetricMatrix x` is positive definite for every `x ∈ ℝ^2`. -/
theorem anidistMetricMatrix_posDef (x : EuclideanSpace ℝ (Fin 2)) :
    (anidistMetricMatrix x).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · exact zero_lt_one
  · dsimp; split_ifs <;> norm_num

/-- Support Hamiltonian of the anisotropic metric tensor `anidistMetricMatrix` (Figure
`anidist.png`). -/
theorem supportHamiltonian_anidist (x p : EuclideanSpace ℝ (Fin 2)) :
    supportHamiltonian
      (riemannianControlFieldOfMatrix anidistMetricMatrix) x p =
      Real.sqrt
        ((p 0) ^ 2 + (1 - 0.8 * if |x 1| < 0.2 then (1 : ℝ) else 0) ^ 2 * (p 1) ^ 2) := by
  rw [supportHamiltonian_riemannianOfMatrix anidistMetricMatrix anidistMetricMatrix_posDef]
  congr 1
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [anidistMetricMatrix, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  ring

end ConformalAndRiemannian

section MinkowskiAndMax

variable {d : ℕ}

/-- Finite-dimensional `L^s` norm `‖q‖_s = (∑ i, |q i| ^ s) ^ (1 / s)` for `0 < s`. -/
def lpNorm (s : ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, |q i| ^ s) ^ (1 / s)

lemma lpNorm_nonneg (s : ℝ) (q : EuclideanSpace ℝ (Fin d)) : 0 ≤ lpNorm s q :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

lemma lpNorm_zero {s : ℝ} (hs : 0 < s) : lpNorm (d := d) s 0 = 0 := by
  unfold lpNorm
  simp [Real.zero_rpow hs.ne', one_div, Real.zero_rpow (inv_ne_zero hs.ne')]

/-- The finite-dimensional `L^s` norm `lpNorm s q` agrees with the canonical `PiLp` norm at
exponent `ENNReal.ofReal s` for `1 ≤ s`. -/
theorem lpNorm_eq_piLp_norm {s : ℝ} (hs : 1 ≤ s) (q : EuclideanSpace ℝ (Fin d)) :
    have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
    lpNorm s q = ‖(WithLp.linearEquiv (ENNReal.ofReal s) ℝ (Fin d → ℝ)).symm q.ofLp‖ := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
  rw [PiLp.norm_eq_sum (by simp [ENNReal.toReal_ofReal hs_pos.le, hs_pos])]
  simp [lpNorm, ENNReal.toReal_ofReal hs_pos.le]

lemma continuous_lpNorm {s : ℝ} (hs : 0 < s) : Continuous (lpNorm (d := d) s) := by
  unfold lpNorm
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
  have hsum : ∀ F : Finset (Fin d),
      Continuous (fun q : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ F, |q i| ^ s) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a F ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((continuous_apply a).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).abs.rpow_const
        (fun _ ↦ Or.inr hs.le)).add ih
  exact hsum Finset.univ

lemma convexOn_lpNorm {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ Set.univ (lpNorm (d := d) s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hscale : ∀ (c : ℝ) (z : EuclideanSpace ℝ (Fin d)), 0 ≤ c →
      (∑ i : Fin d, |c * z i| ^ s) ^ (1 / s) = c * lpNorm s z := fun c z hc ↦ by
    unfold lpNorm
    have h1 : ∀ i : Fin d, |c * z i| ^ s = c ^ s * |z i| ^ s := fun i ↦ by
      rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
    simp_rw [h1, ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hc _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hc, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  simp only [smul_eq_mul]
  rw [← hscale a x ha, ← hscale b y hb]
  unfold lpNorm
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    Real.Lp_add_le (Finset.univ : Finset (Fin d)) (fun i ↦ a * x i) (fun i ↦ b * y i) hs

private lemma norm_le_sqrt_dim_of_forall_abs_le_one
    {q : EuclideanSpace ℝ (Fin d)} (hq : ∀ i : Fin d, |q i| ≤ 1) :
    ‖q‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖q i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]; exact hq i
    _ = d := by simp

/-- Minkowski `L^s` unit ball `{q : EuclideanSpace ℝ (Fin d) | lpNorm s q ≤ 1}` for `1 ≤ s`. -/
def minkowskiBall (s : ℝ) (hs : 1 ≤ s) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {q | lpNorm s q ≤ 1}
  isCompact' := by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_lpNorm hs_pos) continuous_const)
      (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d, fun q (hq : lpNorm s q ≤ 1) ↦
        norm_le_sqrt_dim_of_forall_abs_le_one fun i ↦ by
          have hpow : (|q i| ^ s) ^ (1 / s) ≤ 1 :=
            (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
              (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (Finset.mem_univ i)) (by positivity)).trans hq
          rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hs_pos.ne',
            Real.rpow_one] at hpow⟩)
  convex' := by simpa using (convexOn_lpNorm hs).convex_le 1
  nonempty' := ⟨0, by change lpNorm s 0 ≤ 1; rw [lpNorm_zero (zero_lt_one.trans_le hs)]; norm_num⟩

lemma mem_minkowskiBall_iff {s : ℝ} (hs : 1 ≤ s) (q : EuclideanSpace ℝ (Fin d)) :
    q ∈ (minkowskiBall (d := d) s hs : Set (EuclideanSpace ℝ (Fin d))) ↔ lpNorm s q ≤ 1 :=
  Iff.rfl

/-- Sharp support Hamiltonian of the Minkowski `L^s` unit ball (`1 < s`): equals the dual norm
`lpNorm s' p` where `1 / s + 1 / s' = 1` (correcting Remark 2.4(1)). -/
theorem supportHamiltonian_minkowski_sharp
    {s s' : ℝ} (hs : 1 < s) (hconj : s.HolderConjugate s')
    (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (fun _ ↦ minkowskiBall s hs.le) x p = lpNorm s' p := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs'_pos : 0 < s' := hconj.symm.pos
  rw [supportHamiltonian_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (((minkowskiBall s hs.le).nonempty).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_minkowskiBall_iff hs.le] at hq
    dsimp only; rw [PiLp.inner_apply]
    have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d)) (fun i ↦ |p i|)
      (fun i ↦ |q i|) hconj.symm
    simp only [abs_abs] at hholder
    calc ∑ i : Fin d, RCLike.re ⟪p i, q i⟫
        ≤ ∑ i : Fin d, |p i| * |q i| := Finset.sum_le_sum fun i _ ↦ by
            simp only [RCLike.re_to_real, real_inner_eq_re_inner]
            exact (real_inner_le_norm (p i) (q i)).trans_eq (by rw [Real.norm_eq_abs,
              Real.norm_eq_abs])
      _ ≤ lpNorm s' p * lpNorm s q := hholder
      _ ≤ lpNorm s' p * 1 := mul_le_mul_of_nonneg_left hq (lpNorm_nonneg s' p)
      _ = lpNorm s' p := mul_one _
  · by_cases hp : p = 0
    · subst hp; rw [lpNorm_zero hs'_pos]
      exact le_csSup (bddAbove_inner_convexBody (minkowskiBall (d := d) s hs.le) 0)
        ⟨0, (mem_minkowskiBall_iff hs.le 0).mpr (by rw [lpNorm_zero hs_pos]; exact zero_le_one),
          by simp⟩
    · have hnorm_pos : 0 < lpNorm s' p := by
        dsimp only [lpNorm]
        refine Real.rpow_pos_of_pos (Finset.sum_pos'
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_) _
        have hex : ∃ i : Fin d, p i ≠ 0 := by
          by_contra hall; push Not at hall; exact hp (PiLp.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos (abs_pos.mpr hi₀) _⟩
      let N : ℝ := lpNorm s' p
      let q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
        (if 0 ≤ p i then (1 : ℝ) else -1) * (|p i| / N) ^ (s' - 1)
      have hq_apply : ∀ i : Fin d,
          q i = (if 0 ≤ p i then (1 : ℝ) else -1) * (|p i| / N) ^ (s' - 1) := fun _ ↦ rfl
      have hrel : (s' - 1) * s = s' := by
        have h1 := hconj.inv_add_inv_eq_one
        field_simp [hs_pos.ne', hs'_pos.ne'] at h1; linarith
      have hNpow : ∑ i : Fin d, |p i| ^ s' = N ^ s' := by
        dsimp only [N, lpNorm]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hs'_pos.ne', Real.rpow_one]
      have hq_norm : lpNorm s q = 1 := by
        unfold lpNorm
        have hterm : ∀ i : Fin d, |q i| ^ s = |p i| ^ s' / N ^ s' := fun i ↦ by
          rw [hq_apply i]
          have hsgn : |(if 0 ≤ p i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          rw [abs_mul, hsgn, one_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity), hrel, Real.div_rpow (abs_nonneg _) hnorm_pos.le]
        simp_rw [hterm]
        rw [← Finset.sum_div Finset.univ (fun i ↦ |p i| ^ s') (N ^ s'), hNpow,
          div_self (Real.rpow_pos_of_pos hnorm_pos s').ne', Real.one_rpow]
      have hq_inner : ⟪p, q⟫ = N := by
        rw [PiLp.inner_apply]
        have hterm : ∀ i : Fin d, RCLike.re ⟪p i, q i⟫ = |p i| ^ s' / N ^ (s' - 1) := fun i ↦ by
          rw [hq_apply i]; simp only [RCLike.re_to_real,
            real_inner_eq_re_inner]; rw [real_inner_comm]
          have hp_sgn : p i * (if 0 ≤ p i then (1 : ℝ) else -1) = |p i| := by
            split_ifs with hpi
            · rw [mul_one, abs_of_nonneg hpi]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hpi)]
          change p i * ((if 0 ≤ p i then (1 : ℝ) else -1) * (|p i| / N) ^ (s' - 1)) = _
          calc p i * ((if 0 ≤ p i then (1 : ℝ) else -1) * (|p i| / N) ^ (s' - 1))
              = (p i * (if 0 ≤ p i then 1 else -1)) * (|p i| / N) ^ (s' - 1) := by ring
            _ = |p i| * (|p i| ^ (s' - 1) / N ^ (s' - 1)) := by
                rw [hp_sgn, Real.div_rpow (abs_nonneg _) hnorm_pos.le]
            _ = (|p i| ^ (1 : ℝ) * |p i| ^ (s' - 1)) / N ^ (s' - 1) := by rw [Real.rpow_one]; ring
            _ = |p i| ^ s' / N ^ (s' - 1) := by
                by_cases hpi0 : |p i| = 0
                · simp [hpi0, hs'_pos.ne']
                · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hpi0)),
                    add_sub_cancel]
        refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
        rw [← Finset.sum_div Finset.univ (fun i ↦ |p i| ^ s') (N ^ (s' - 1)), hNpow,
          ← Real.rpow_sub hnorm_pos, sub_sub_cancel, Real.rpow_one]
      change N ≤ _
      rw [← hq_inner]
      exact le_csSup (bddAbove_inner_convexBody (minkowskiBall (d := d) s hs.le) p)
        ⟨q, (mem_minkowskiBall_iff hs.le q).mpr hq_norm.le, rfl⟩

/-- Explicit counterexample to Remark 2.4(1)'s printed Minkowski Hamiltonian `|p|^2 / ‖p‖_s` for
`s ≠ 2`: in `ℝ^2` with `s = 3` (`s' = 3/2`) and `p = (1, 2)`,
`‖p‖^2 / lpNorm 3 p ≠ supportHamiltonian (fun _ ↦ minkowskiBall 3 _) 0 p`. -/
theorem minkowski_printed_hamiltonian_counterexample :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    ‖p‖ ^ 2 / lpNorm 3 p ≠
      supportHamiltonian (fun _ ↦ minkowskiBall 3 (by norm_num)) 0 p := by
  intro p
  have hconj : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) := ⟨by norm_num, by norm_num, by norm_num⟩
  rw [supportHamiltonian_minkowski_sharp (by norm_num) hconj]
  intro heq
  have hp_sq : ‖p‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]; norm_num
  have hlp3 : lpNorm 3 p = (9 : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [lpNorm]; rw [Fin.sum_univ_two]; simp [p]; norm_num
  have hlp32 : lpNorm (3 / 2 : ℝ) p = (1 + 2 * Real.sqrt 2) ^ (2 / 3 : ℝ) := by
    dsimp only [lpNorm]; rw [Fin.sum_univ_two]
    have hp0 : p 0 = 1 := rfl
    have hp1 : p 1 = 2 := rfl
    have h2 : |(2 : ℝ)| ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [abs_of_pos two_pos, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hp0, hp1, abs_one, Real.one_rpow, h2, one_div_div]
  rw [hp_sq, hlp3, hlp32] at heq
  have hcube := congrArg (fun x : ℝ ↦ x ^ 3) heq
  rw [div_pow, ← Real.rpow_natCast ((9 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1 + 2 * Real.sqrt 2) ^ (2 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by positivity)] at hcube
  norm_num at hcube
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hrat : Real.sqrt 2 = 11 / 9 := by linarith
  have hsq_eq : Real.sqrt 2 ^ 2 = (11 / 9 : ℝ) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) hrat
  rw [hsq2] at hsq_eq
  norm_num at hsq_eq

/-- Pointwise maximum Hamiltonian `H(x, p) = max_{n} H_n(x, p)` (Remark 2.4). -/
def pointwiseMaxHamiltonian {N : ℕ} [NeZero N]
    (H : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun n ↦ H n x p)

/-- `pointwiseMaxHamiltonian` preserves nonnegativity, positive homogeneity, convexity, and
Lipschitz continuity in `x` (Remark 2.4). -/
theorem pointwiseMaxHamiltonian_properties {N : ℕ} [NeZero N]
    (H : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ)
    (hnn : ∀ n x p, 0 ≤ H n x p)
    (hhom : ∀ n x p {r : ℝ}, 0 ≤ r → H n x (r • p) = r * H n x p)
    (hconv : ∀ n x, ConvexOn ℝ Set.univ (H n x))
    (hlip : ∀ n x y p, |H n x p - H n y p| ≤ L * dist x y * ‖p‖) :
    (∀ x p, 0 ≤ pointwiseMaxHamiltonian H x p) ∧
    (∀ x p {r : ℝ}, 0 ≤ r →
      pointwiseMaxHamiltonian H x (r • p) = r * pointwiseMaxHamiltonian H x p) ∧
    (∀ x, ConvexOn ℝ Set.univ (pointwiseMaxHamiltonian H x)) ∧
    (∀ x y p, |pointwiseMaxHamiltonian H x p - pointwiseMaxHamiltonian H y p| ≤
      L * dist x y * ‖p‖) := by
  refine ⟨fun x p ↦ (hnn (0 : Fin N) x p).trans
      (Finset.le_sup' (fun n : Fin N ↦ H n x p) (Finset.mem_univ (0 : Fin N))),
    fun x p {r} hr ↦ le_antisymm ?_ ?_, fun x ↦ ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩,
    fun x y p ↦ ?_⟩
  · refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
    rw [hhom n x p hr]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun m : Fin N ↦ H m x p) (Finset.mem_univ n)) hr
  · obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n ↦ H n x p)
    change r * Finset.univ.sup' Finset.univ_nonempty (fun n ↦ H n x p) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ H n x (r • p))
    rw [hn₀, ← hhom n₀ x p hr]
    exact Finset.le_sup' (fun n ↦ H n x (r • p)) (Finset.mem_univ n₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
    calc H n x (a • p₁ + b • p₂)
        ≤ a * H n x p₁ + b * H n x p₂ := (hconv n x).2 trivial trivial ha hb hab
      _ ≤ a * pointwiseMaxHamiltonian H x p₁ + b * pointwiseMaxHamiltonian H x p₂ :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun m : Fin N ↦ H m x p₁) (Finset.mem_univ n)) ha)
            (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun m : Fin N ↦ H m x p₂) (Finset.mem_univ n)) hb)
  · suffices h : ∀ u w, pointwiseMaxHamiltonian H u p - pointwiseMaxHamiltonian H w p ≤
        L * dist u w * ‖p‖ by
      rw [abs_sub_le_iff]; exact ⟨h x y, by rw [dist_comm]; exact h y x⟩
    intro u w
    obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n ↦ H n u p)
    have hw : H n₀ w p ≤ pointwiseMaxHamiltonian H w p :=
      Finset.le_sup' (fun n ↦ H n w p) (Finset.mem_univ n₀)
    have hu : pointwiseMaxHamiltonian H u p = H n₀ u p := hn₀
    have hdiff := (abs_le.mp (hlip n₀ u w p)).2
    linarith

private lemma norm_image_sub_le_of_finset_breaks {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {S : Finset ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ ‖f' t‖ ≤ B) :
    ‖f b - f a‖ ≤ B * (b - a) := by
  classical
  suffices h : ∀ (n : ℕ) (a b : ℝ), a ≤ b → (S.filter fun t ↦ t ∈ Set.Ioo a b).card = n →
      ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ ‖f' t‖ ≤ B) →
      ‖f b - f a‖ ≤ B * (b - a) from h _ a b hab rfl hcont hderiv
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hab hcard hcont hderiv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · by_cases hn0 : n = 0
      · subst hn0
        have hno : ∀ t ∈ Set.Ioo a b, t ∉ (S : Set ℝ) := fun t ht htS ↦
          Finset.notMem_empty t ((Finset.card_eq_zero.mp hcard) ▸ Finset.mem_filter.mpr ⟨htS, ht⟩)
        refine le_of_tendsto_of_tendsto
          (((continuousOn_const.sub hcont).norm a (Set.left_mem_Icc.mpr hab)).mono_left
            ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hlt)).trans
              (nhdsWithin_mono a Set.Ioo_subset_Icc_self)))
          (((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
        refine le_of_tendsto_of_tendsto
          (((hcont.sub continuousOn_const).norm b (Set.right_mem_Icc.mpr hab)).mono_left
            ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hlt)).trans
              (nhdsWithin_mono b Set.Ioo_subset_Icc_self)))
          (((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
        calc ‖f y - f x‖ ≤ B * ‖y - x‖ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun t ht ↦ (hderiv t ⟨ht, hno t ht⟩).1.hasDerivWithinAt)
              (fun t ht ↦ (hderiv t ⟨ht, hno t ht⟩).2)
              (convex_Ioo a b) hx ⟨hx.1.trans hy.1, hy.2⟩
          _ = B * (y - x) := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy.1)]
      · obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hn0)
        rw [Finset.mem_filter] at hs₀
        have hc₁ : (S.filter fun t ↦ t ∈ Set.Ioo a s₀).card < n := hcard ▸
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht ↦ by
            simp only [Finset.mem_filter, Set.mem_Ioo] at ht ⊢
            exact ⟨ht.1, ht.2.1, ht.2.2.trans hs₀.2.2⟩).mpr ⟨s₀, Finset.mem_filter.mpr hs₀,
              by simp⟩)
        have hc₂ : (S.filter fun t ↦ t ∈ Set.Ioo s₀ b).card < n := hcard ▸
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht ↦ by
            simp only [Finset.mem_filter, Set.mem_Ioo] at ht ⊢
            exact ⟨ht.1, hs₀.2.1.trans ht.2.1, ht.2.2⟩).mpr ⟨s₀, Finset.mem_filter.mpr hs₀,
              by simp⟩)
        have hleft := ih _ hc₁ a s₀ hs₀.2.1.le rfl
          (hcont.mono (Set.Icc_subset_Icc_right hs₀.2.2.le))
          (fun t ht ↦ hderiv t ⟨⟨ht.1.1, ht.1.2.trans hs₀.2.2⟩, ht.2⟩)
        have hright := ih _ hc₂ s₀ b hs₀.2.2.le rfl
          (hcont.mono (Set.Icc_subset_Icc_left hs₀.2.1.le))
          (fun t ht ↦ hderiv t ⟨⟨hs₀.2.1.trans ht.1.1, ht.1.2⟩, ht.2⟩)
        exact (congrArg norm
          (by abel : f b - f a = (f b - f s₀) + (f s₀ - f a))).trans_le
          ((norm_add_le _ _).trans ((add_le_add hright hleft).trans_eq (by ring)))

private lemma abs_apply_le_one_of_norm_le_one
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ ≤ 1) (i : Fin d) : |q i| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp <|
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      ((EuclideanSpace.real_norm_sq_eq q).symm.trans_le (by nlinarith [norm_nonneg q]))

private lemma geodesicDist_piLpBall (p : ENNReal) [Fact (1 ≤ p)]
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ K ↔
      ‖(WithLp.linearEquiv p ℝ (Fin d → ℝ)).symm z.ofLp‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆ (K : Set _))
    (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist (fun _ ↦ K) x y =
      ‖(WithLp.linearEquiv p ℝ (Fin d → ℝ)).symm (x - y).ofLp‖ := by
  let e := (WithLp.linearEquiv p ℝ (Fin d → ℝ)).symm
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := (hK 0).mpr (by simp)
  have hrev : ‖e (y - x).ofLp‖ = ‖e (x - y).ofLp‖ := by
    rw [show (y - x).ofLp = -(x - y).ofLp from (neg_sub x.ofLp y.ofLp).symm, map_neg, norm_neg]
  refine le_antisymm ?_ ?_
  · rw [← hrev]
    by_cases hT0 : ‖e (y - x).ofLp‖ = 0
    · rw [hT0, sub_eq_zero.mp ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
        (e.injective (norm_eq_zero.mp hT0))), geodesicDist_self h0]
    · let T : ℝ := ‖e (y - x).ofLp‖
      let v : EuclideanSpace ℝ (Fin d) := T⁻¹ • (y - x)
      let X : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
      have hv_mem : v ∈ K := (hK v).mpr <| by
        change ‖e (T⁻¹ • (y - x).ofLp)‖ ≤ 1
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hT0]
      have hlip : LipschitzWith ⟨‖v‖, norm_nonneg v⟩ X :=
        LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          dsimp only [X]
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
            ← Real.dist_eq, mul_comm]
          exact le_rfl
      refine geodesicDist_le_of_isControlTraj ⟨norm_nonneg _, by simp [X],
        by dsimp only [X, v]; rw [smul_smul, mul_inv_cancel₀ hT0, one_smul, add_sub_cancel],
        hlip.continuous.continuousOn, ∅, fun _ ↦ v, fun t _ ↦ ⟨?_, hv_mem⟩,
        ⟨⟨‖v‖, norm_nonneg v⟩, hlip.lipschitzOnWith⟩⟩
      simpa only [X, id, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  · let φ : EuclideanSpace ℝ (Fin d) →L[ℝ] PiLp p (fun _ : Fin d ↦ ℝ) :=
      ⟨e.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap,
        LinearMap.continuous_of_finiteDimensional _⟩
    obtain ⟨T₀, X₀, _, hX₀⟩ := exists_isControlTraj_line hδ (fun _ ↦ hball) x y
    rw [← hrev, geodesicDist_def]
    refine le_csInf ⟨T₀, X₀, hX₀⟩ fun T ⟨X, hT, hX0, hXT, hcont, _, v, hv, _⟩ ↦ ?_
    simpa [φ, e, hXT, hX0] using norm_image_sub_le_of_finset_breaks
      (f := fun t ↦ φ (X t)) (f' := fun t ↦ φ (v t)) hT (φ.continuous.comp_continuousOn hcont)
      (fun t ht ↦ ⟨φ.hasFDerivAt.comp_hasDerivAt t (hv t ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩).1,
        (hK (v t)).mp (hv t ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩).2⟩)

/-- Admissibility of the constant Minkowski `L^s` unit ball control field for `1 ≤ s`
(Remark 2.4(1)). -/
theorem isAdmissible_minkowskiBall {s : ℝ} (hs : 1 ≤ s) {L : ℝ} (hL : 0 < L) :
    IsAdmissibleControlField (fun _ : EuclideanSpace ℝ (Fin d) ↦ minkowskiBall s hs) L
      (if d = 0 then 1 else min 1 ((d : ℝ) ^ (1 / 2 - 1 / s))) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hδ : 0 < if d = 0 then (1 : ℝ) else min 1 ((d : ℝ) ^ (1 / 2 - 1 / s)) := by
    split_ifs with hd
    · exact zero_lt_one
    · exact lt_min zero_lt_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) _)
  refine ⟨hL, hδ, fun _ ↦ ?_,
    fun _ _ ↦ by rw [dist_self]; exact mul_nonneg hL.le dist_nonneg, fun _ q hq ↦ ?_⟩
  · rw [← SetLike.mem_coe, mem_minkowskiBall_iff, lpNorm_zero hs_pos]; exact zero_le_one
  · rw [Metric.mem_closedBall, dist_zero_right] at hq
    dsimp only; rw [mem_minkowskiBall_iff]
    by_cases hd : d = 0
    · subst hd; simp [lpNorm, one_div, inv_ne_zero hs_pos.ne']
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd] at hq
      have hsum_le : ∑ i : Fin d, |q i| ^ s ≤ 1 := by
        rcases le_total s 2 with hs2 | hs2
        · have hrpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
            (f := fun i : Fin d ↦ |q i| ^ s) ((one_le_div hs_pos).mpr hs2)
            (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          simp only [Finset.card_univ, Fintype.card_fin] at hrpow
          have hsum_eq : ∑ i : Fin d, (|q i| ^ s) ^ (2 / s) = ‖q‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs_pos.ne', Real.rpow_two,
                sq_abs]
          have hrhs_eq : (d : ℝ) ^ (2 / s - 1) * ((d : ℝ) ^ (1 / 2 - 1 / s)) ^ 2 = 1 := by
            rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 - 1 / s)) 2,
              ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos,
              show (2 / s - 1) + (1 / 2 - 1 / s) * ((2 : ℕ) : ℝ) = 0 by push_cast; ring,
              Real.rpow_zero]
          have hpow_le : (∑ i : Fin d, |q i| ^ s) ^ (2 / s) ≤ 1 := by
            rw [hsum_eq] at hrpow
            exact hrpow.trans ((mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg q) (hq.trans (min_le_right _ _)) 2)
              (by positivity)).trans_eq hrhs_eq)
          by_contra hgt; push Not at hgt
          linarith [Real.one_lt_rpow hgt (by positivity : 0 < 2 / s)]
        · have hq_le : ‖q‖ ≤ 1 := hq.trans (min_le_left _ _)
          calc ∑ i : Fin d, |q i| ^ s
              ≤ ∑ i : Fin d, |q i| ^ (2 : ℝ) := Finset.sum_le_sum fun i _ ↦
                  Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
                    (abs_apply_le_one_of_norm_le_one hq_le i) (by positivity) hs2
            _ = ‖q‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp
            _ ≤ 1 := by nlinarith [norm_nonneg q]
      exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum_le (by positivity)

/-- Geodesic distance induced by the Minkowski `L^s` unit ball (`1 ≤ s`) equals `lpNorm s (x - y)`
(Remark 2.4(1)). -/
theorem geodesicDist_minkowski {s : ℝ} (hs : 1 ≤ s) (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist (fun _ ↦ minkowskiBall s hs) x y = lpNorm s (x - y) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.linearEquiv (ENNReal.ofReal s) ℝ (Fin d → ℝ)).symm z.ofLp‖ = lpNorm s z :=
    fun z ↦ (lpNorm_eq_piLp_norm hs z).symm
  have hadm := isAdmissible_minkowskiBall (d := d) hs zero_lt_one
  rw [geodesicDist_piLpBall (ENNReal.ofReal s)
    (fun z ↦ (mem_minkowskiBall_iff hs z).trans (by rw [hnorm z])) hadm.2.1 (hadm.2.2.2.2 0) x y,
    hnorm]

/-- Chebyshev `L^∞` unit ball `{q : EuclideanSpace ℝ (Fin d) | ∀ i, |q i| ≤ 1}` packaged as a
`ConvexBody` (Remark 2.4(1), `s = ∞` in Figure `Minkowski.eps`). -/
def chebyshevBall : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {q | ∀ i, |q i| ≤ 1}
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      (isBounded_iff_forall_norm_le.mpr
        ⟨Real.sqrt d, fun q (hq : ∀ i, |q i| ≤ 1) ↦ norm_le_sqrt_dim_of_forall_abs_le_one hq⟩)
    rw [show {q : EuclideanSpace ℝ (Fin d) | ∀ i, |q i| ≤ 1} =
      ⋂ i : Fin d, {q | |q i| ≤ 1} by ext q; simp]
    exact isClosed_iInter fun i ↦ isClosed_le
      ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).abs continuous_const
  convex' := fun q₁ (hq₁ : ∀ i, |q₁ i| ≤ 1) q₂ (hq₂ : ∀ i, |q₂ i| ≤ 1) a b ha hb hab i ↦ by
    calc |(a • q₁ + b • q₂) i|
        = |a * q₁ i + b * q₂ i| := by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      _ ≤ |a * q₁ i| + |b * q₂ i| := abs_add_le _ _
      _ = a * |q₁ i| + b * |q₂ i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hq₁ i) ha) (mul_le_mul_of_nonneg_left (hq₂ i) hb)
      _ = 1 := by linarith
  nonempty' := ⟨0, fun i ↦ by simp⟩

@[simp]
lemma mem_chebyshevBall_iff (q : EuclideanSpace ℝ (Fin d)) :
    q ∈ chebyshevBall (d := d) ↔ ∀ i, |q i| ≤ 1 :=
  Iff.rfl

/-- Support Hamiltonian of the Chebyshev `L^∞` unit ball is the `L^1` norm `∑ i, |p i|`
(Remark 2.4(1)). -/
theorem supportHamiltonian_chebyshev (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (fun _ ↦ chebyshevBall) x p = ∑ i : Fin d, |p i| := by
  rw [supportHamiltonian_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((chebyshevBall (d := d)).nonempty.image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, mem_chebyshevBall_iff] at hq
    dsimp only; rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change q i * p i ≤ |p i|
    exact (le_abs_self _).trans
      ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_right (hq i) (abs_nonneg _)).trans_eq
        (one_mul _)))
  · let q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if 0 ≤ p i then (1 : ℝ) else -1
    have hq_inner : ⟪p, q⟫ = ∑ i : Fin d, |p i| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change q i * p i = |p i|
      dsimp only [q]; split_ifs with hpi
      · rw [one_mul, abs_of_nonneg hpi]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpi)]
    exact hq_inner ▸ le_csSup (bddAbove_inner_convexBody (chebyshevBall (d := d)) p)
      ⟨q, fun i ↦ by dsimp only [q]; split_ifs <;> norm_num, rfl⟩

/-- Geodesic distance induced by the Chebyshev `L^∞` unit ball is `⨆ i, |x i - y i|`
(Remark 2.4(1)). -/
theorem geodesicDist_chebyshev (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist (fun _ ↦ chebyshevBall) x y = ⨆ i : Fin d, |x i - y i| := by
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.linearEquiv ⊤ ℝ (Fin d → ℝ)).symm z.ofLp‖ = ⨆ i : Fin d, |z i| := fun z ↦ by
    rw [PiLp.norm_eq_ciSup]; simp
  have hK : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ (chebyshevBall (d := d)) ↔
      ‖(WithLp.linearEquiv ⊤ ℝ (Fin d → ℝ)).symm z.ofLp‖ ≤ 1 := fun z ↦ by
    rw [mem_chebyshevBall_iff, hnorm]
    by_cases hd : d = 0
    · subst hd; simp
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      exact ⟨fun h ↦ ciSup_le h, fun h i ↦ (le_ciSup (Finite.bddAbove_range _) i).trans h⟩
  have hball :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ (chebyshevBall (d := d) : Set _) :=
    fun q hq i ↦ abs_apply_le_one_of_norm_le_one (mem_closedBall_zero_iff.mp hq) i
  rw [geodesicDist_piLpBall ⊤ hK zero_lt_one hball x y, hnorm]
  rfl

/-- Support Hamiltonian of the Minkowski `L^1` unit ball is `⨆ i, |p i|` (Remark 2.4(1)). -/
theorem supportHamiltonian_minkowski_one (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (fun _ ↦ minkowskiBall 1 le_rfl) x p = ⨆ i : Fin d, |p i| := by
  rw [supportHamiltonian_def]
  have hsup_nn : 0 ≤ ⨆ i : Fin d, |p i| := by
    by_cases hd : d = 0
    · subst hd; simp
    · exact (abs_nonneg _).trans
        (le_ciSup (Finite.bddAbove_range (fun i : Fin d ↦ |p i|))
          (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d))
  refine le_antisymm ?_ ?_
  · refine csSup_le (((minkowskiBall (d := d) 1 le_rfl).nonempty).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_minkowskiBall_iff] at hq
    have hq1 : ∑ i : Fin d, |q i| ≤ 1 := by simpa [lpNorm] using hq
    dsimp only; rw [PiLp.inner_apply]
    calc ∑ i : Fin d, ⟪p i, q i⟫
        ≤ ∑ i : Fin d, |p i| * |q i| := Finset.sum_le_sum fun i _ ↦ by
            change q i * p i ≤ |p i| * |q i|
            rw [mul_comm (q i) (p i)]
            exact (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i : Fin d, (⨆ j : Fin d, |p j|) * |q i| := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (le_ciSup (Finite.bddAbove_range (fun j : Fin d ↦ |p j|)) i) (abs_nonneg _)
      _ = (⨆ j : Fin d, |p j|) * ∑ i : Fin d, |q i| := (Finset.mul_sum _ _ _).symm
      _ ≤ (⨆ j : Fin d, |p j|) * 1 := mul_le_mul_of_nonneg_left hq1 hsup_nn
      _ = ⨆ j : Fin d, |p j| := mul_one _
  · by_cases hd : d = 0
    · subst hd; simp only [Real.iSup_of_isEmpty]
      exact le_csSup (bddAbove_inner_convexBody (minkowskiBall 1 le_rfl) p)
        ⟨0, (mem_minkowskiBall_iff le_rfl 0).mpr (by simp [lpNorm]), by simp⟩
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |p i|)
        Finset.univ_nonempty
      have hsup_eq : (⨆ i : Fin d, |p i|) = |p i₀| :=
        le_antisymm (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i))
          (le_ciSup (Finite.bddAbove_range (fun i : Fin d ↦ |p i|)) i₀)
      let q : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i ↦ if i = i₀ then (if 0 ≤ p i₀ then (1 : ℝ) else -1) else 0
      have hq_mem : q ∈ (minkowskiBall (d := d) 1 le_rfl : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [mem_minkowskiBall_iff]; unfold lpNorm
        rw [show ∑ i : Fin d, |q i| ^ (1 : ℝ) = 1 by
          simp only [Real.rpow_one, q]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
          simp only [↓reduceIte]; split_ifs <;> norm_num, Real.one_rpow]
      have hq_inner : ⟪p, q⟫ = |p i₀| := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [q, hi]) (by simp)]
        change q i₀ * p i₀ = |p i₀|
        simp only [q, ↓reduceIte]; split_ifs with hpi
        · rw [one_mul, abs_of_nonneg hpi]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpi)]
      rw [hsup_eq, ← hq_inner]
      exact le_csSup (bddAbove_inner_convexBody (minkowskiBall 1 le_rfl) p) ⟨q, hq_mem, rfl⟩

/-- The `L^{1/2}` unit ball in `ℝ^2` is not convex (Figure `Minkowski.eps`, `s = 0.5`). -/
theorem not_convex_lpUnitBall_half :
    ¬ Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | lpNorm (1 / 2) q ≤ 1} := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hmid := hconv (by change lpNorm (1 / 2) e₀ ≤ 1; simp [lpNorm, Fin.sum_univ_two, e₀])
    (by change lpNorm (1 / 2) e₁ ≤ 1; simp [lpNorm, Fin.sum_univ_two, e₁])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  change lpNorm (1 / 2) ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) ≤ 1 at hmid
  have hval : lpNorm (1 / 2) ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) = 2 := by
    unfold lpNorm; rw [Fin.sum_univ_two]
    rw [show ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) 0 = 1 / 2 by simp [e₀, e₁],
      show ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) 1 = 1 / 2 by simp [e₀, e₁],
      abs_of_pos (by norm_num), one_div_div, ← two_mul,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

/-- Convex-hull union control field `C(x) = conv(⋃ n, C_n(x))` realizing the pointwise maximum
Hamiltonian `H(x, p) = max_n H_n(x, p)` (Remark 2.4). -/
def convexHullUnionControlField {N : ℕ} [NeZero N]
    (C : Fin N → EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {q | ∃ (w : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ n, 0 ≤ w n) ∧ (∑ n, w n = 1) ∧ (∀ n, v n ∈ C n x) ∧ q = ∑ n, w n • v n}
  isCompact' := by
    let Δ : Set (Fin N → ℝ) := {w | (∀ n, 0 ≤ w n) ∧ ∑ n, w n = 1}
    have hsum_w : ∀ F : Finset (Fin N), Continuous (fun w : Fin N → ℝ ↦ ∑ n ∈ F, w n) :=
      fun F ↦ by
        induction F using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert a F ha ih => simp only [Finset.sum_insert ha]; exact (continuous_apply a).add ih
    have hΔ_comp : IsCompact Δ := by
      refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
        fun w hw n _ ↦ ⟨hw.1 n, hw.2 ▸ Finset.single_le_sum (fun m _ ↦ hw.1 m) (Finset.mem_univ n)⟩
      rw [show Δ = (⋂ n : Fin N, {w : Fin N → ℝ | 0 ≤ w n}) ∩ {w | ∑ n, w n = 1} by ext w; simp [Δ]]
      exact (isClosed_iInter fun n ↦ isClosed_le continuous_const (continuous_apply n)).inter
        (isClosed_eq (hsum_w Finset.univ) continuous_const)
    let φ : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ ∑ n : Fin N, p.1 n • p.2 n
    have hφ_cont : Continuous φ := by
      have hsum : ∀ F : Finset (Fin N),
          Continuous (fun p : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
            ∑ n ∈ F, p.1 n • p.2 n) := fun F ↦ by
        induction F using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert a F ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((continuous_apply a).comp continuous_fst).smul
            ((continuous_apply a).comp continuous_snd)).add ih
      exact hsum Finset.univ
    have himg : φ '' (Δ ×ˢ Set.univ.pi fun n : Fin N ↦ (C n x : Set (EuclideanSpace ℝ (Fin d)))) =
        {q | ∃ (w : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
          (∀ n, 0 ≤ w n) ∧ (∑ n, w n = 1) ∧ (∀ n, v n ∈ C n x) ∧ q = ∑ n, w n • v n} := by
      ext q
      simp only [Set.mem_image, Set.mem_prod, Set.mem_univ_pi, SetLike.mem_coe, Prod.exists,
        Set.mem_ofPred_eq, Δ, φ]
      tauto
    exact himg ▸ (hΔ_comp.prod (isCompact_univ_pi fun n ↦ (C n x).isCompact)).image hφ_cont
  convex' := by
    rintro _ ⟨w₁, v₁, hw₁_nn, hw₁_sum, hv₁, rfl⟩ _ ⟨w₂, v₂, hw₂_nn, hw₂_sum, hv₂, rfl⟩
      a b ha hb hab
    classical
    let w : Fin N → ℝ := fun n ↦ a * w₁ n + b * w₂ n
    let v : Fin N → EuclideanSpace ℝ (Fin d) := fun n ↦
      if h : w n = 0 then v₁ n else ((a * w₁ n) / w n) • v₁ n + ((b * w₂ n) / w n) • v₂ n
    refine ⟨w, v, fun n ↦ add_nonneg (mul_nonneg ha (hw₁_nn n)) (mul_nonneg hb (hw₂_nn n)),
      by simp [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, hab], fun n ↦ ?_, ?_⟩
    · dsimp only [v]; split_ifs with hwn
      · exact hv₁ n
      · exact (C n x).convex (hv₁ n) (hv₂ n)
          (div_nonneg (mul_nonneg ha (hw₁_nn n)) (add_nonneg (mul_nonneg ha (hw₁_nn n))
            (mul_nonneg hb (hw₂_nn n))))
          (div_nonneg (mul_nonneg hb (hw₂_nn n)) (add_nonneg (mul_nonneg ha (hw₁_nn n))
            (mul_nonneg hb (hw₂_nn n))))
          (by rw [← add_div]; exact div_self hwn)
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [v]; split_ifs with hwn
      · have h1 : a * w₁ n = 0 := by linarith [mul_nonneg ha (hw₁_nn n), mul_nonneg hb (hw₂_nn n)]
        have h2 : b * w₂ n = 0 := by linarith [mul_nonneg ha (hw₁_nn n), mul_nonneg hb (hw₂_nn n)]
        simp_rw [smul_smul, hwn, h1, h2, zero_smul, add_zero]
      · simp_rw [smul_add, smul_smul]; rw [mul_div_cancel₀ _ hwn, mul_div_cancel₀ _ hwn]
  nonempty' := by
    classical
    exact ⟨_, fun n ↦ if n = 0 then 1 else 0, fun n ↦ (C n x).nonempty.some,
      fun n ↦ by dsimp only; split_ifs <;> norm_num, by simp,
      fun n ↦ (C n x).nonempty.some_mem, rfl⟩

@[simp]
lemma mem_convexHullUnionControlField_iff {N : ℕ} [NeZero N]
    (C : Fin N → EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x q : EuclideanSpace ℝ (Fin d)) :
    q ∈ convexHullUnionControlField C x ↔
      ∃ (w : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
        (∀ n, 0 ≤ w n) ∧ (∑ n, w n = 1) ∧ (∀ n, v n ∈ C n x) ∧ q = ∑ n, w n • v n :=
  Iff.rfl

private lemma mem_convexHullUnionControlField_of_mem {N : ℕ} [NeZero N]
    {C : Fin N → EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x q : EuclideanSpace ℝ (Fin d)} (n₀ : Fin N) (hq : q ∈ C n₀ x) :
    q ∈ (convexHullUnionControlField C x : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  refine ⟨fun n ↦ if n = n₀ then 1 else 0, fun n ↦ if n = n₀ then q else (C n x).nonempty.some,
    fun n ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun n ↦ ?_, ?_⟩
  · dsimp only; split_ifs with h
    · exact h ▸ hq
    · exact (C n x).nonempty.some_mem
  · rw [Finset.sum_eq_single n₀ (fun n _ hn ↦ by simp [hn]) (by simp)]; simp

/-- Support Hamiltonian of `convexHullUnionControlField C` equals
`pointwiseMaxHamiltonian (fun n ↦ supportHamiltonian (C n))` (Remark 2.4). -/
theorem supportHamiltonian_convexHullUnion {N : ℕ} [NeZero N]
    (C : Fin N → EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian (convexHullUnionControlField C) x p =
      pointwiseMaxHamiltonian (fun n ↦ supportHamiltonian (C n)) x p := by
  refine le_antisymm ?_ ?_
  · rw [supportHamiltonian_def]
    refine csSup_le (((convexHullUnionControlField C x).nonempty).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, mem_convexHullUnionControlField_iff] at hq
    obtain ⟨w, v, hw_nn, hw_sum, hv_mem, rfl⟩ := hq
    calc ⟪p, ∑ n, w n • v n⟫
        = ∑ n, w n * ⟪p, v n⟫ := by simp only [inner_sum, real_inner_smul_right]
      _ ≤ ∑ n, w n * supportHamiltonian (C n) x p :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (le_csSup (bddAbove_inner_convexBody (C n x) p) ⟨v n, hv_mem n, rfl⟩) (hw_nn n)
      _ ≤ ∑ n, w n * pointwiseMaxHamiltonian (fun m ↦ supportHamiltonian (C m)) x p :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun m : Fin N ↦ supportHamiltonian (C m) x p)
              (Finset.mem_univ n)) (hw_nn n)
      _ = pointwiseMaxHamiltonian (fun m ↦ supportHamiltonian (C m)) x p := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun n₀ _ ↦
      csSup_le_csSup (bddAbove_inner_convexBody (convexHullUnionControlField C x) p)
        ((C n₀ x).nonempty.image _)
        (Set.image_mono fun _ hq ↦ mem_convexHullUnionControlField_of_mem n₀ hq)

/-- Admissibility of `convexHullUnionControlField C` whenever every `C n` is `(L, δ)`-admissible
(Remark 2.4). -/
theorem isAdmissible_convexHullUnionControlField {N : ℕ} [NeZero N]
    {C : Fin N → EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : ∀ n, IsAdmissibleControlField (C n) L δ) :
    IsAdmissibleControlField (convexHullUnionControlField C) L δ := by
  have hL : 0 < L := (hC 0).1
  have hδ : 0 < δ := (hC 0).2.1
  refine ⟨hL, hδ, fun x ↦ mem_convexHullUnionControlField_of_mem 0 ((hC 0).2.2.1 x),
    hausdorffDist_le_of_symm hL.le (fun u y q hq ↦ ?_),
    fun x q hq ↦ mem_convexHullUnionControlField_of_mem 0 ((hC 0).2.2.2.2 x hq)⟩
  rw [SetLike.mem_coe, mem_convexHullUnionControlField_iff] at hq
  obtain ⟨w, v, hw_nn, hw_sum, hv_mem, rfl⟩ := hq
  have hex : ∀ n : Fin N, ∃ v' ∈ C n y, dist (v n) v' ≤ L * dist u y := fun n ↦ by
    obtain ⟨v', hv', hdist⟩ := (C n y).isCompact.exists_infDist_eq_dist (C n y).nonempty (v n)
    have hle := Metric.infDist_le_hausdorffDist_of_mem (hv_mem n)
      ((C n u).hausdorffEDist_ne_top (L := C n y))
    rw [hdist, ConvexBody.hausdorffDist_coe] at hle
    exact ⟨v', hv', hle.trans ((hC n).2.2.2.1 u y)⟩
  choose v' hv'_mem hv'_dist using hex
  refine ⟨∑ n, w n • v' n, ⟨w, v', hw_nn, hw_sum, hv'_mem, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ n : Fin N, (w n • v n - w n • v' n)‖
      ≤ ∑ n : Fin N, ‖w n • v n - w n • v' n‖ := norm_sum_le _ _
    _ = ∑ n : Fin N, w n * dist (v n) (v' n) := Finset.sum_congr rfl fun n _ ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_nn n), ← dist_eq_norm]
    _ ≤ ∑ n : Fin N, w n * (L * dist u y) := Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (hv'_dist n) (hw_nn n)
    _ = L * dist u y := by rw [← Finset.sum_mul, hw_sum, one_mul]

end MinkowskiAndMax

end Papers.arxiv_2106_10663
