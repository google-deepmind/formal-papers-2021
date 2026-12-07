module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import Papers.arxiv_2105_05373.IndependenceModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multidimensional Constraint Tangent Space, Projection Formula, and Mutual Independence

This module formalizes Appendix A.3 (lines 1397–1411 of `main.tex`), characterizing the tangent
space $T(P)$, orthogonal projection $\Pi_T$, and canonical gradient under a $d$-dimensional
constraint $\Phi(P) = 0$ on a model ${\cal M}_1$, together with the Section 2.3 mutual-independence
separation:

- The constrained tangent subspace
  `constrainedTangentSpace T₁ D := T₁ ⊓ (Submodule.span ℝ (Set.range D))ᗮ`,
  representing $\{S \in T_1(P) : S \perp D^*_\Phi(P)_j\ \forall j\}$.
- Proof that every score $S$ of a DQM path lying in ${\cal M} = \{Q \in {\cal M}_1 : \Phi(Q) = 0\}$
  through $P$ is orthogonal to every component of $D^*_\Phi(P)$, so
  `semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P ≤ constrainedTangentSpace T₁ D`.
- Exact tangent-space equality `T(P) = {S ∈ T₁(P) : S ⊥ D^*_\Phi(P)}` and unconditional
  canonical-gradient projection formulas for **general regular nonlinear** multivariate constraints:
  - `semiparametricTangentSpace_constrained_eq_of_submodel` (general model ${\cal M}_1$ with
    regular $(1+d)$-parameter local submodels via the Implicit Function Theorem);
  - `semiparametricTangentSpace_constrained_probMeasureModel_eq` and
    `canonicalGradient_constrained_probMeasureModel_eq` (nonparametric ${\cal M}_1$ via smooth
    multi-parameter bounded rational tilting `tiltedMeasure` on arbitrary $\mathcal{X}$);
  - `hasStrictFDerivAt_tiltedMeasure_integral` (strict differentiability of expectations along
    `tiltedMeasure`, used in `LinearConstraintTangent.lean` for general smooth nonlinear
    expectation constraints and finite-space constraints including $\Phi_{III}$).
- The explicit Gram-matrix projection formula onto `Submodule.span ℝ (Set.range D)` whenever
  the covariance matrix $\Sigma = E_P[D^*_\Phi(P) D^*_\Phi(P)^\top] = \mathrm{l2CovMatrix}\,P\,D$
  is positive definite (Appendix A.3 line 1410).
- Proof that `starProjection` onto `constrainedTangentSpace T₁ D` equals
  `T₁.starProjection S - spanProjection P D (T₁.starProjection S)` (repairing the omitted
  subscript `1` on $\Pi_{T_1}$ in Appendix A.3 line 1407) and the resulting canonical-gradient
  projection theorem `canonicalGradient_constrained_eq`.
- Specialization to the mutual-independence model ${\cal M}^F_{III}$ (Section 2.3 lines 263–270)
  where all $K$ binary capture indicators are mutually independent, together with Bernstein's
  $K = 3$ XOR counterexample showing pairwise independence does not imply mutual independence.

## Main declarations

- `Papers.arxiv_2105_05373.constrainedTangentSpace`: the subspace
  $\{S \in T_1 : \forall j, \langle S, D_j \rangle = 0\}$ in `Lp ℝ 2 P`.
- `Papers.arxiv_2105_05373.semiparametricTangentSpace_constrained_le`: every DQM score of the
  constrained model $\{Q \in {\cal M}_1 : \Phi(Q) = 0\}$ lies in
  `constrainedTangentSpace (semiparametricTangentSpace M₁ P) D`.
- `Papers.arxiv_2105_05373.semiparametricTangentSpace_constrained_eq_of_submodel`,
  `Papers.arxiv_2105_05373.semiparametricTangentSpace_constrained_probMeasureModel_eq`,
  `Papers.arxiv_2105_05373.canonicalGradient_constrained_probMeasureModel_eq`:
  exact tangent-space equality and canonical gradient formula for general regular nonlinear
  multivariate constraints.
- `Papers.arxiv_2105_05373.spanProjection`,
  `Papers.arxiv_2105_05373.spanProjection_eq_starProjection`,
  `Papers.arxiv_2105_05373.starProjection_constrainedTangentSpace`,
  `Papers.arxiv_2105_05373.spanProjection_starProjection_constrained_eq_zero`,
  `Papers.arxiv_2105_05373.canonicalGradient_constrained_eq`:
  Gram-inverse projection, repaired Appendix A.3 $\Pi_T(S) = \Pi_{T_1}(S) - \Pi_D(\Pi_{T_1}(S))$,
  and canonical gradient projection formula.
- `Papers.arxiv_2105_05373.IsMutualIndepDist`,
  `Papers.arxiv_2105_05373.fullTarget_of_isMutualIndepDist`,
  `Papers.arxiv_2105_05373.exists_pairwiseIndep_not_mutualIndep_three`:
  the mutually independent $K$-sample Bernoulli model ${\cal M}^F_{III}$ and Bernstein's $K = 3$
  separation counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.3 (lines 263–270): `IsMutualIndepDist`, `fullTarget_of_isMutualIndepDist`,
  `exists_pairwiseIndep_not_mutualIndep_three`.
- Section 2.5 (lines 385–388) and Appendix A.3 (lines 1397–1411, Lemma 3):
  `constrainedTangentSpace`, `semiparametricTangentSpace_constrained_le`,
  `semiparametricTangentSpace_constrained_eq_of_submodel`,
  `semiparametricTangentSpace_constrained_probMeasureModel_eq`,
  `spanProjection`, `spanProjection_eq_starProjection`,
  `starProjection_constrainedTangentSpace`, `canonicalGradient_constrained_eq`.

## Formalization Notes

1. In Appendix A.3 (line 1407), the projection formula prints
   $\Pi_T(S) = \Pi_T(S) - \Pi_{D^*_\Phi}(\Pi_T(S))$, dropping the subscript `1` on both
   right-hand occurrences of $\Pi_{T_1}$. Since $T \perp D^*_\Phi$,
   $\Pi_{D^*_\Phi}(\Pi_T(S)) = 0$ identically; the true orthogonal projection onto
   $T = T_1 \cap (\mathrm{span}\,D^*_\Phi)^\perp$ is
   $\Pi_T(S) = \Pi_{T_1}(S) - \Pi_{D^*_\Phi}(\Pi_{T_1}(S))$
   (`starProjection_constrainedTangentSpace`,
   `spanProjection_starProjection_constrained_eq_zero`).
2. Appendix A.3 Lemma 3 states exact tangent-space equality
   $T(P) = \{S \in T_1(P) : S \perp D^*_\Phi(P)\}$ under pathwise differentiability of $\Phi$
   alone. Beyond pathwise differentiability, exact equality requires a non-degeneracy/regularity
   condition—specifically invertible covariance $E_P[D^*_\Phi(P) D^*_\Phi(P)^\top]$ (already
   used in line 1410) together with local $C^1$/strict-differentiability along multi-parameter
   submodels (`semiparametricTangentSpace_constrained_eq_of_submodel`,
   `semiparametricTangentSpace_constrained_probMeasureModel_eq`). When $D^*_\Phi(P) = 0$ at a
   singular constraint point (e.g. $\Phi(Q) = (\int f\,\mathrm{d}Q)^2$), $T(P)$ can be strictly
   smaller than $\{S \in T_1(P) : S \perp D^*_\Phi(P)\}$
   (`exists_singular_constraint_strict_tangent_gap` in `LinearConstraintTangent.lean`).
3. In Section 2.3 (lines 265–269), the paper writes that mutual independence of
   $(B^*(1), \dots, B^*(K))$ can be defined by the $K(K-1)/2$ pairwise independence constraints
   $\Phi_{III}(P^*) = 0$. For $K \ge 3$, pairwise independence is strictly weaker than mutual
   independence (`exists_pairwiseIndep_not_mutualIndep_three`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators InnerProductSpace Topology
open Filter Finset MeasureTheory

section ConstrainedTangentBasic

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*}

/-- The constrained tangent subspace $T = \{S \in T_1 : S \perp D_j\ \forall j \in \iota\}$
of a closed subspace $T_1 \subseteq L^2(P)$ cut out by orthogonality to a family
$D : \iota \to L^2(P)$ (Appendix A.3 line 1404). -/
@[expose] noncomputable def constrainedTangentSpace {P : Measure 𝒳}
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) (D : ι → Lp ℝ 2 P) : Submodule ℝ (Lp ℝ 2 P) :=
  T₁ ⊓ (Submodule.span ℝ (Set.range D))ᗮ

/-- Definitional unfolding of `constrainedTangentSpace`. -/
lemma constrainedTangentSpace_def {P : Measure 𝒳}
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) (D : ι → Lp ℝ 2 P) :
    constrainedTangentSpace T₁ D = T₁ ⊓ (Submodule.span ℝ (Set.range D))ᗮ := by rfl

/-- Membership characterization for `constrainedTangentSpace`: $S \in T$ iff $S \in T_1$ and
$\langle S, D_j \rangle = 0$ for every $j \in \iota$. -/
@[simp, grind =]
theorem mem_constrainedTangentSpace_iff {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} {D : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} :
    S ∈ constrainedTangentSpace T₁ D ↔ S ∈ T₁ ∧ ∀ j : ι, ⟪S, D j⟫_ℝ = 0 := by
  rw [constrainedTangentSpace_def, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨hT₁, horth⟩
    exact ⟨hT₁, fun j ↦ by rw [real_inner_comm]; exact horth (D j) (Submodule.subset_span ⟨j, rfl⟩)⟩
  · rintro ⟨hT₁, horth⟩
    refine ⟨hT₁, fun u hu ↦ ?_⟩
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, S⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩
      rw [real_inner_comm]
      exact horth j
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]

/-- If $T_1$ is closed in $L^2(P)$, then `constrainedTangentSpace T₁ D` is closed in $L^2(P)$. -/
theorem isClosed_constrainedTangentSpace {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} (hT₁ : IsClosed (T₁ : Set (Lp ℝ 2 P))) (D : ι → Lp ℝ 2 P) :
    IsClosed (constrainedTangentSpace T₁ D : Set (Lp ℝ 2 P)) :=
  hT₁.inter (Submodule.isClosed_orthogonal _)

/-- Completeness of `constrainedTangentSpace T₁ D` when $T_1$ is complete. -/
instance instCompleteSpaceConstrainedTangentSpace {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} [CompleteSpace T₁] (D : ι → Lp ℝ 2 P) :
    CompleteSpace (constrainedTangentSpace T₁ D) :=
  (isClosed_constrainedTangentSpace (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
    D).completeSpace_coe

/-- Orthogonal projection instance on `constrainedTangentSpace T₁ D` when $T_1$ is complete. -/
instance instHasOrthogonalProjectionConstrainedTangentSpace {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} [CompleteSpace T₁] (D : ι → Lp ℝ 2 P) :
    (constrainedTangentSpace T₁ D).HasOrthogonalProjection :=
  inferInstance

/-- Scoped orthogonal projection instance for the finite-dimensional span of a finite family in
$L^2(P)$. -/
scoped instance instHasOrthogonalProjectionSpanRange {P : Measure 𝒳} [Finite ι]
    (D : ι → Lp ℝ 2 P) :
    (Submodule.span ℝ (Set.range D)).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range D)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range D)
  infer_instance

end ConstrainedTangentBasic

section ConstrainedTangentInclusion

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- **Tangent-space inclusion for constrained semiparametric models** (Appendix A.3):
if $\Phi : \mathrm{Measure}\,\mathcal{X} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is
pathwise differentiable at $P \in {\cal M}_1$ relative to ${\cal M}_1$ with canonical gradient
$D : \iota \to L^2(P)$ and $\Phi(P) = 0$, then the semiparametric tangent space of the constrained
submodel ${\cal M} = \{Q \in {\cal M}_1 : \Phi(Q) = 0\}$ at $P$ is contained in
`constrainedTangentSpace (semiparametricTangentSpace M₁ P) D`. -/
theorem semiparametricTangentSpace_constrained_le
    {M₁ : Set (Measure 𝒳)} {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {D : ι → Lp ℝ 2 P}
    (hP : Φ P = 0) (hD : IsCanonicalGradientAt M₁ Φ P D) :
    semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P ≤
      constrainedTangentSpace (semiparametricTangentSpace M₁ P) D := by
  have hclosed :
      IsClosed (constrainedTangentSpace (semiparametricTangentSpace M₁ P) D : Set (Lp ℝ 2 P)) :=
    isClosed_constrainedTangentSpace (isClosed_semiparametricTangentSpace M₁ P) D
  rw [semiparametricTangentSpace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
  rintro g hg
  obtain ⟨P_path, hmem, hdqm⟩ := mem_tangentSet_iff.mp hg
  have hM₁_path : HasModelDQMScoreAt M₁ P_path P g :=
    ⟨hmem.mono fun _ h ↦ h.1, hdqm⟩
  have hgT₁ : g ∈ semiparametricTangentSpace M₁ P :=
    mem_semiparametricTangentSpace_of_mem_tangentSet hM₁_path.mem_tangentSet
  rw [SetLike.mem_coe, mem_constrainedTangentSpace_iff]
  refine ⟨hgT₁, fun j ↦ ?_⟩
  have hderiv := hD.isGradientAt.2 P_path g hM₁_path
  have hzero_tendsto :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (P_path t) - Φ P)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    simp [ht.2, hP]
  have hlim_eq :
      gradientOperator P (semiparametricTangentSpace M₁ P) D ⟨g, hgT₁⟩ = 0 :=
    tendsto_nhds_unique hderiv hzero_tendsto
  have hj := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hlim_eq
  rw [gradientOperator_apply_apply, PiLp.zero_apply, real_inner_comm] at hj
  exact hj

end ConstrainedTangentInclusion

section ConstrainedTangentProjection

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The explicit Gram-matrix orthogonal projection formula onto $\mathrm{span}(D)$
(Appendix A.3 line 1410):
$\Pi_D(S) = E(S D^\top) E(D D^\top)^{-1} D =
\sum_{i, j} \langle S, D_j \rangle (E[D D^\top]^{-1})_{j, i} D_i$. -/
noncomputable def spanProjection (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) (S : Lp ℝ 2 P) : Lp ℝ 2 P :=
  ∑ i : ι, (∑ j : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i) • D i

/-- Definitional unfolding of `spanProjection`. -/
lemma spanProjection_def (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) (S : Lp ℝ 2 P) :
    spanProjection P D S =
      ∑ i : ι, (∑ j : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i) • D i := by rfl

/-- `spanProjection P D S` always lies in `Submodule.span ℝ (Set.range D)`. -/
theorem spanProjection_mem_span (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) (S : Lp ℝ 2 P) :
    spanProjection P D S ∈ Submodule.span ℝ (Set.range D) := by
  rw [spanProjection_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Gram-inverse orthogonal projection theorem** (Appendix A.3 line 1410):
when the covariance matrix $E_P[D D^\top] = \mathrm{l2CovMatrix}\,P\,D$ is positive definite
(equivalently $D_1, \dots, D_d$ are linearly independent in $L^2(P)$), `spanProjection P D S`
coincides with the Hilbert orthogonal projection
`(Submodule.span ℝ (Set.range D)).starProjection S`. -/
theorem spanProjection_eq_starProjection (P : Measure 𝒳) {D : ι → Lp ℝ 2 P}
    (hpos : (l2CovMatrix P D).PosDef) (S : Lp ℝ 2 P) :
    spanProjection P D S = (Submodule.span ℝ (Set.range D)).starProjection S := by
  have hinv_mul : (l2CovMatrix P D)⁻¹ * l2CovMatrix P D = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  have hmem := spanProjection_mem_span P D S
  have horth : S - spanProjection P D S ∈ (Submodule.span ℝ (Set.range D))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, S - spanProjection P D S⟫_ℝ = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      rw [real_inner_comm, inner_sub_left, spanProjection_def, sum_inner]
      have hcalc :
          ∑ i : ι, ⟪(∑ j : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i) • D i, D k⟫_ℝ =
            ⟪S, D k⟫_ℝ := by
        simp_rw [inner_smul_left, RCLike.conj_to_real, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ j : ι,
            ∑ i : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i * ⟪D i, D k⟫_ℝ =
              ⟪S, D j⟫_ℝ * ((l2CovMatrix P D)⁻¹ * l2CovMatrix P D) j k := fun j ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [l2CovMatrix_apply]
          ring
        simp_rw [hinner, hinv_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        simp
      rw [hcalc, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_orthogonal' hmem horth
    (add_sub_cancel (spanProjection P D S) S).symm).symm

/-- **Projection onto a constrained tangent space** (Appendix A.3 line 1407, repaired):
if $T_1 \subseteq L^2(P)$ is a complete subspace containing every component $D_j$ and
`l2CovMatrix P D` is positive definite, then the orthogonal projection onto
$T = \{S \in T_1 : S \perp D\}$ is given by
$\Pi_T(S) = \Pi_{T_1}(S) - \Pi_D(\Pi_{T_1}(S))$. -/
theorem starProjection_constrainedTangentSpace (P : Measure 𝒳)
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) [CompleteSpace T₁] {D : ι → Lp ℝ 2 P}
    (hD_mem : ∀ j : ι, D j ∈ T₁) (hpos : (l2CovMatrix P D).PosDef) (S : Lp ℝ 2 P) :
    (constrainedTangentSpace T₁ D).starProjection S =
      T₁.starProjection S - spanProjection P D (T₁.starProjection S) := by
  let S₁ : Lp ℝ 2 P := T₁.starProjection S
  let v : Lp ℝ 2 P := S₁ - spanProjection P D S₁
  have hspan_le : Submodule.span ℝ (Set.range D) ≤ T₁ :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hD_mem j)
  have hproj_eq : spanProjection P D S₁ = (Submodule.span ℝ (Set.range D)).starProjection S₁ :=
    spanProjection_eq_starProjection P hpos S₁
  have hv_mem : v ∈ constrainedTangentSpace T₁ D := by
    rw [constrainedTangentSpace_def, Submodule.mem_inf]
    refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem T₁ S)
      (hspan_le (spanProjection_mem_span P D S₁)), ?_⟩
    change S₁ - spanProjection P D S₁ ∈ (Submodule.span ℝ (Set.range D))ᗮ
    rw [hproj_eq]
    exact Submodule.sub_starProjection_mem_orthogonal S₁
  have hrem_orth : S - v ∈ (constrainedTangentSpace T₁ D)ᗮ := by
    have hsplit : S - v = (S - S₁) + spanProjection P D S₁ := by
      simp only [v]; abel
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.orthogonal_le inf_le_left (Submodule.sub_starProjection_mem_orthogonal S)
    · exact Submodule.orthogonal_le inf_le_right
        (Submodule.le_orthogonal_orthogonal _ (spanProjection_mem_span P D S₁))
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv_mem hrem_orth
    (add_sub_cancel v S).symm

/-- For every $S \in L^2(P)$, projecting onto $T$ and then applying `spanProjection P D` yields
zero identically (since $T \perp D$); hence the typographical formula
$\Pi_T(S) = \Pi_T(S) - \Pi_D(\Pi_T(S))$ in Appendix A.3 line 1407 reduces to the tautology
$\Pi_T(S) = \Pi_T(S) - 0$, whereas the true formula uses $\Pi_{T_1}$ on the right-hand side. -/
theorem spanProjection_starProjection_constrained_eq_zero (P : Measure 𝒳)
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) [CompleteSpace T₁] {D : ι → Lp ℝ 2 P} (S : Lp ℝ 2 P) :
    spanProjection P D ((constrainedTangentSpace T₁ D).starProjection S) = 0 := by
  have hmem := Submodule.starProjection_apply_mem (constrainedTangentSpace T₁ D) S
  have horth := (mem_constrainedTangentSpace_iff.mp hmem).2
  rw [spanProjection_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero : ∑ j : ι, ⟪(constrainedTangentSpace T₁ D).starProjection S, D j⟫_ℝ *
      (l2CovMatrix P D)⁻¹ j i = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [horth j, zero_mul]
  rw [hzero, zero_smul]

/-- **Constrained canonical gradient projection formula** (Appendix A.3): when the constrained
model ${\cal M} = \{Q \in {\cal M}_1 : \Phi(Q) = 0\}$ attains the full constrained tangent space
`constrainedTangentSpace (semiparametricTangentSpace M₁ P) DΦ` with positive-definite covariance
`l2CovMatrix P DΦ`, the canonical gradient of any ${\cal M}_1$-pathwise-differentiable functional
$\psi$ at $P$ relative to ${\cal M}$ equals
$D^*_{\mathcal{M}_1, i} - \Pi_{D_\Phi}(D^*_{\mathcal{M}_1, i})$. -/
theorem canonicalGradient_constrained_eq
    {M₁ : Set (Measure 𝒳)} {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {DΦ : ι → Lp ℝ 2 P}
    (hDΦ : IsCanonicalGradientAt M₁ Φ P DΦ)
    (hpos : (l2CovMatrix P DΦ).PosDef)
    (htan : semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace M₁ P) DΦ)
    {ι' : Type*} [Fintype ι'] {ψ : Measure 𝒳 → EuclideanSpace ℝ ι'}
    (hψ : IsPathwiseDifferentiableAt M₁ ψ P) (i : ι') :
    canonicalGradient {Q ∈ M₁ | Φ Q = 0} ψ P i =
      canonicalGradient M₁ ψ P i - spanProjection P DΦ (canonicalGradient M₁ ψ P i) := by
  rw [hψ.canonicalGradient_mono_apply (M₁ := {Q ∈ M₁ | Φ Q = 0}) (fun _ h ↦ h.1) i]
  have hproj_congr :
      (semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P).starProjection
          (canonicalGradient M₁ ψ P i) =
        (constrainedTangentSpace (semiparametricTangentSpace M₁ P) DΦ).starProjection
          (canonicalGradient M₁ ψ P i) := by
    refine (Submodule.eq_starProjection_of_mem_orthogonal' ?_ ?_ (add_sub_cancel _ _).symm).symm
    · rw [← htan]; exact Submodule.starProjection_apply_mem _ _
    · rw [← htan]; exact Submodule.sub_starProjection_mem_orthogonal _
  rw [hproj_congr,
    starProjection_constrainedTangentSpace P (semiparametricTangentSpace M₁ P) hDΦ.1 hpos]
  have hmem : canonicalGradient M₁ ψ P i ∈ semiparametricTangentSpace M₁ P :=
    hψ.isCanonicalGradientAt_canonicalGradient.1 i
  rw [Submodule.starProjection_eq_self_iff.mpr hmem]

end ConstrainedTangentProjection

section ConstrainedTangentEquality

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*}

private lemma continuous_finset_sum_local {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_local {α β : Type*} {l : Filter α}
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι)
    (f : ι → α → β) (b : ι → β) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_local {E : Type*} [NormedAddCommGroup E]
    {μ : Measure 𝒳} (s : Finset ι) (f : ι → 𝒳 → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure 𝒳} (s : Finset ι) (f : ι → 𝒳 → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_local s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_local {μ : Measure 𝒳} (s : Finset ι)
    (f : ι → 𝒳 → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section CovMatrixFintype

variable [Fintype ι]

/-- Continuous linear endomorphism of `EuclideanSpace ℝ ι` induced by the $L^2(P)$ covariance
matrix `l2CovMatrix P D`: `(covMatrixCLM P D v).ofLp j = ∑ k, l2CovMatrix P D j k * v.ofLp k`. -/
noncomputable def covMatrixCLM (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι where
  toFun v := (EuclideanSpace.equiv ι ℝ).symm fun j ↦ ∑ k : ι, l2CovMatrix P D j k * v.ofLp k
  map_add' u v := by
    ext j
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext j
    simp [Finset.mul_sum, mul_left_comm]
  cont := by
    refine ((EuclideanSpace.equiv ι ℝ).symm.continuous).comp ?_
    refine continuous_pi fun j ↦ continuous_finset_sum_local Finset.univ _ fun k _ ↦ ?_
    exact continuous_const.mul ((EuclideanSpace.proj k).continuous)

@[simp]
theorem covMatrixCLM_apply (P : Measure 𝒳) (D : ι → Lp ℝ 2 P)
    (v : EuclideanSpace ℝ ι) (j : ι) :
    (covMatrixCLM P D v).ofLp j = ∑ k : ι, l2CovMatrix P D j k * v.ofLp k := by rfl

private lemma covMatrixCLM_injective (P : Measure 𝒳) {D : ι → Lp ℝ 2 P}
    (hpos : (l2CovMatrix P D).PosDef) : Function.Injective (covMatrixCLM P D) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hmul : (l2CovMatrix P D).mulVec v.ofLp = 0 := by
    ext j
    have hj := congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp j) hv
    simpa [covMatrixCLM_apply, Matrix.mulVec, dotProduct] using hj
  have hv0 : v.ofLp = 0 := by
    by_contra hne
    have hq := hpos.dotProduct_mulVec_pos hne
    rw [hmul, dotProduct_zero] at hq
    exact lt_irrefl 0 hq
  ext j
  exact congrFun hv0 j

private lemma covMatrixCLM_surjective (P : Measure 𝒳) {D : ι → Lp ℝ 2 P}
    (hpos : (l2CovMatrix P D).PosDef) : Function.Surjective (covMatrixCLM P D) :=
  LinearMap.injective_iff_surjective.mp (covMatrixCLM_injective P hpos)

/-- **General exact tangent-space equality for regular constrained models** (Appendix A.3):
suppose $\Phi : \mathrm{Measure}\,\mathcal{X} \to \mathbb{R}^d$ vanishes at $P$, has canonical
gradient $D$ relative to ${\cal M}_1$ with positive-definite covariance matrix
`l2CovMatrix P D`, and every $g \in T_1(P) \cap (\mathrm{span}\,D)^\perp$ embeds into a local
$(1+d)$-parameter submodel $(t, \theta) \mapsto Q(t, \theta) \in {\cal M}_1$ along which
$\Phi \circ Q$ is strictly differentiable at $(0, 0)$ with derivative
`(dt, dθ) ↦ covMatrixCLM P D dθ` and any $o(t)$ perturbation $\theta(t)$ yields a DQM path with
score $g$. Then
`semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P = constrainedTangentSpace T₁ D`. -/
theorem semiparametricTangentSpace_constrained_eq_of_submodel
    {M₁ : Set (Measure 𝒳)} {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {D : ι → Lp ℝ 2 P}
    (hP : Φ P = 0)
    (hD : IsCanonicalGradientAt M₁ Φ P D)
    (hpos : (l2CovMatrix P D).PosDef)
    (hsub : ∀ g ∈ constrainedTangentSpace (semiparametricTangentSpace M₁ P) D,
      ∃ Q : ℝ → EuclideanSpace ℝ ι → Measure 𝒳,
        (∀ᶠ p : ℝ × EuclideanSpace ℝ ι in 𝓝 (0, 0), Q p.1 p.2 ∈ M₁) ∧
        Q 0 0 = P ∧
        HasStrictFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ Φ (Q p.1 p.2))
          ((covMatrixCLM P D).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι)))
          (0, 0) ∧
        (∀ θ : ℝ → EuclideanSpace ℝ ι, θ 0 = 0 → HasDerivAt θ 0 0 →
          HasDQMScoreAt (fun t ↦ Q t (θ t)) P g)) :
    semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace M₁ P) D := by
  refine le_antisymm (semiparametricTangentSpace_constrained_le hP hD) ?_
  intro g hg
  obtain ⟨Q, hQ_mem, hQ0, hΦ_deriv, hQ_dqm⟩ := hsub g hg
  let leftD : ℝ × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (covMatrixCLM P D).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι))
  let rightD : ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ ι)
  have hrangeL : LinearMap.range (leftD : ℝ × EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact (covMatrixCLM_surjective P hpos).comp Prod.snd_surjective
  have hrangeR : LinearMap.range (rightD : ℝ × EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact Prod.fst_surjective
  have hisCompl : IsCompl
      (LinearMap.ker (leftD : ℝ × EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
      (LinearMap.ker (rightD : ℝ × EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro p hpL hpR
      rw [LinearMap.mem_ker] at hpL hpR
      have hp1 : p.1 = 0 := hpR
      have hp2 : p.2 = 0 := covMatrixCLM_injective P hpos (by simpa [leftD] using hpL)
      exact Prod.ext hp1 hp2
    · rw [codisjoint_iff_le_sup, top_le_iff, Submodule.eq_top_iff']
      intro p
      rw [Submodule.mem_sup]
      exact ⟨(p.1, 0), by simp [LinearMap.mem_ker, leftD],
        (0, p.2), by simp [LinearMap.mem_ker, rightD], by ext <;> simp⟩
  let φ : ImplicitFunctionData ℝ (ℝ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) ℝ :=
    { leftFun := fun p ↦ Φ (Q p.1 p.2)
      leftDeriv := leftD
      rightFun := Prod.fst
      rightDeriv := rightD
      pt := (0, 0)
      hasStrictFDerivAt_leftFun := hΦ_deriv
      hasStrictFDerivAt_rightFun :=
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ ι)).hasStrictFDerivAt
      range_leftDeriv := hrangeL
      range_rightDeriv := hrangeR
      isCompl_ker := hisCompl }
  have hpt_left : φ.leftFun φ.pt = 0 := by
    change Φ (Q 0 0) = 0
    rw [hQ0, hP]
  have hpt_right : φ.rightFun φ.pt = 0 := rfl
  let γ : ℝ → ℝ × EuclideanSpace ℝ ι := fun t ↦ φ.implicitFunction 0 t
  let θ : ℝ → EuclideanSpace ℝ ι := fun t ↦ (γ t).2
  have hγ0 : γ 0 = (0, 0) := by
    change φ.implicitFunction 0 0 = (0, 0)
    conv_lhs =>
      rw [← hpt_left, ← hpt_right, ImplicitFunctionData.implicitFunction_apply,
        ← φ.toOpenPartialHomeomorph_apply]
    exact φ.toOpenPartialHomeomorph.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
  have hθ0 : θ 0 = 0 := congrArg Prod.snd hγ0
  have hγ_cont : ContinuousAt γ 0 := by
    have hdiff := φ.differentiableAt_implicitFunction
    rw [hpt_left, hpt_right] at hdiff
    exact hdiff.continuousAt
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by
    simpa [hγ0] using hγ_cont.tendsto
  have hpair_tend : Tendsto (fun t : ℝ ↦ ((0 : EuclideanSpace ℝ ι), t))
      (𝓝 (0 : ℝ)) (𝓝 (φ.prodFun φ.pt)) := by
    have h0 : φ.prodFun φ.pt = ((0 : EuclideanSpace ℝ ι), (0 : ℝ)) := by
      rw [ImplicitFunctionData.prodFun_apply, hpt_left, hpt_right]
    rw [h0]
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  have hγ_left : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (Q (γ t).1 (γ t).2) = 0 :=
    hpair_tend.eventually φ.leftFun_implicitFunction
  have hγ_right : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = t :=
    hpair_tend.eventually φ.rightFun_implicitFunction
  have hγ_M₁ : ∀ᶠ t in 𝓝 (0 : ℝ), Q (γ t).1 (γ t).2 ∈ M₁ :=
    hγ_tend.eventually hQ_mem
  have hpath_mem : ∀ᶠ t in 𝓝 (0 : ℝ), Q t (θ t) ∈ {Q ∈ M₁ | Φ Q = 0} := by
    filter_upwards [hγ_M₁, hγ_left, hγ_right] with t htM htL htR
    dsimp [θ]
    rw [htR] at htM htL
    exact ⟨htM, htL⟩
  have hγ_fderiv : HasFDerivAt γ (fderiv ℝ γ 0) 0 := by
    have hst := φ.hasStrictFDerivAt_implicitFunction_fderiv
    rw [hpt_left, hpt_right] at hst
    exact hst.hasFDerivAt
  have hv_snd : (fderiv ℝ γ 0 1).2 = 0 := by
    have hL0 := φ.leftDeriv_fderiv_implicitFunction 1
    rw [hpt_left, hpt_right] at hL0
    exact covMatrixCLM_injective P hpos (by simpa [φ, leftD] using hL0)
  have hθ_deriv : HasDerivAt θ 0 0 := by
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι)).hasFDerivAt.comp 0 hγ_fderiv
    have hd : HasDerivAt (fun t ↦ (γ t).2) (fderiv ℝ γ 0 1).2 0 := hcomp.hasDerivAt
    rwa [hv_snd] at hd
  have hdqm : HasDQMScoreAt (fun t ↦ Q t (θ t)) P g := hQ_dqm θ hθ0 hθ_deriv
  exact mem_semiparametricTangentSpace_of_mem_tangentSet ⟨fun t ↦ Q t (θ t), hpath_mem, hdqm⟩

end CovMatrixFintype

section TiltedSubmodel

variable [Finite ι]

private noncomputable def tiltFn (u : ℝ) : ℝ := 1 + u / (1 + u ^ 2)

private noncomputable def tiltDeriv (u : ℝ) : ℝ := (1 - u ^ 2) / (1 + u ^ 2) ^ 2

private lemma tiltFn_zero : tiltFn 0 = 1 := by simp [tiltFn]

private lemma continuous_tiltFn : Continuous tiltFn := by
  change Continuous fun u : ℝ ↦ 1 + u / (1 + u ^ 2)
  fun_prop (disch := intro u; positivity)

private lemma continuous_tiltDeriv : Continuous tiltDeriv := by
  change Continuous fun u : ℝ ↦ (1 - u ^ 2) / (1 + u ^ 2) ^ 2
  fun_prop (disch := intro u; positivity)

private lemma hasDerivAt_tiltFn (u : ℝ) : HasDerivAt tiltFn (tiltDeriv u) u := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * u + u * 1) u :=
      (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    simpa only [sq, one_mul, mul_one, two_mul] using hmul
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    simpa only [zero_add] using (hasDerivAt_const u (1 : ℝ)).fun_add hsq
  have hq : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2))
      ((1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2) u :=
    (hasDerivAt_id' u).fun_div hden_deriv hden
  have hsum := (hasDerivAt_const u (1 : ℝ)).fun_add hq
  have hval : 0 + (1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2 = tiltDeriv u := by
    rw [tiltDeriv]; field_simp; ring
  rwa [hval] at hsum

private lemma abs_tiltDeriv_le_one (u : ℝ) : |tiltDeriv u| ≤ 1 := by
  have hden : 0 < (1 + u ^ 2) ^ 2 := by positivity
  rw [tiltDeriv, abs_div, abs_of_pos hden, div_le_one hden]
  have h1 : |1 - u ^ 2| ≤ 1 + u ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith⟩
  exact h1.trans (by nlinarith [sq_nonneg u])

private lemma tiltFn_bounds (u : ℝ) : 1 / 2 ≤ tiltFn u ∧ tiltFn u ≤ 3 / 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [tiltFn]
  constructor
  · rw [← sub_nonneg, show 1 + u / (1 + u ^ 2) - 1 / 2 = (1 + u) ^ 2 / (2 * (1 + u ^ 2)) from
      by field_simp; ring]
    positivity
  · rw [← sub_nonneg, show 3 / 2 - (1 + u / (1 + u ^ 2)) = (1 - u) ^ 2 / (2 * (1 + u ^ 2)) from
      by field_simp; ring]
    positivity

private lemma tiltFn_nonneg (u : ℝ) : 0 ≤ tiltFn u := by linarith [(tiltFn_bounds u).1]

private lemma tiltFn_le_two (u : ℝ) : tiltFn u ≤ 2 := by linarith [(tiltFn_bounds u).2]

private lemma abs_tiltFn_sub_one_sub_le (u : ℝ) : |tiltFn u - 1 - u| ≤ u ^ 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [show tiltFn u - 1 - u = -(u ^ 2 * u) / (1 + u ^ 2) from by rw [tiltFn]; field_simp; ring,
    abs_div, abs_neg, abs_mul, abs_sq, abs_of_pos hden, div_le_iff₀ hden]
  have hu_le : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (1 - |u|), sq_abs u]
  nlinarith [sq_nonneg u]

private lemma sqrt_tiltFn_sub_one_eq (u : ℝ) :
    √(tiltFn u) - 1 = u / ((1 + u ^ 2) * (√(tiltFn u) + 1)) := by
  have hpos : 0 ≤ tiltFn u := by linarith [(tiltFn_bounds u).1]
  have hden1 : 0 < 1 + u ^ 2 := by positivity
  have hden2 : 0 < √(tiltFn u) + 1 := by positivity
  have hprod : (√(tiltFn u) - 1) * (√(tiltFn u) + 1) = u / (1 + u ^ 2) := by
    calc (√(tiltFn u) - 1) * (√(tiltFn u) + 1) = √(tiltFn u) ^ 2 - 1 := by ring
      _ = tiltFn u - 1 := by rw [Real.sq_sqrt hpos]
      _ = u / (1 + u ^ 2) := by rw [tiltFn]; ring
  rw [eq_div_iff (mul_pos hden1 hden2).ne']
  calc (√(tiltFn u) - 1) * ((1 + u ^ 2) * (√(tiltFn u) + 1))
      = (1 + u ^ 2) * ((√(tiltFn u) - 1) * (√(tiltFn u) + 1)) := by ring
    _ = u := by rw [hprod]; field_simp

private lemma abs_sqrt_tiltFn_sub_one_le (u : ℝ) : |√(tiltFn u) - 1| ≤ |u| := by
  rw [sqrt_tiltFn_sub_one_eq, abs_div]
  have hden : 1 ≤ (1 + u ^ 2) * (√(tiltFn u) + 1) := by
    have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have h2 : 1 ≤ √(tiltFn u) + 1 := by linarith [Real.sqrt_nonneg (tiltFn u)]
    nlinarith
  have hden_pos : 0 < (1 + u ^ 2) * (√(tiltFn u) + 1) := by linarith
  rw [abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg u) hden

private lemma sqrt_inv_normConst_sub_one_le {c K : ℝ} (hc_pos : 1 / 2 ≤ c)
    (hc_sub : |c - 1| ≤ K) : |√(c⁻¹) - 1| ≤ 2 * K := by
  have hden_pos : 1 / 2 ≤ c * (√(c⁻¹) + 1) := by nlinarith [Real.sqrt_nonneg (c⁻¹)]
  have hden_gt : 0 < c * (√(c⁻¹) + 1) := by linarith
  have h_id : (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1)) = 1 - c := by
    have hc_ne : c ≠ 0 := by linarith
    calc (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1)) = c * (√(c⁻¹) ^ 2 - 1) := by ring
      _ = c * (c⁻¹ - 1) := by rw [Real.sq_sqrt (by positivity)]
      _ = 1 - c := by field_simp
  have habs := congrArg abs h_id
  rw [abs_mul, abs_of_pos hden_gt, abs_sub_comm 1 c] at habs
  nlinarith [abs_nonneg (√(c⁻¹) - 1)]

/-- Bounded rational tilting density for a $(1+d)$-parameter perturbation around $P$ along
score $g$ and constraint gradient $D$. -/
noncomputable def tiltedDensity {P : Measure 𝒳} (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P)
    (t : ℝ) (θ : EuclideanSpace ℝ ι) (x : 𝒳) : ℝ :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let u := t * g x + ∑ j : ι, θ.ofLp j * D j x
  1 + u / (1 + u ^ 2)

/-- Normalized probability measure obtained from `tiltedDensity`. -/
noncomputable def tiltedMeasure (P : Measure 𝒳) (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P)
    (t : ℝ) (θ : EuclideanSpace ℝ ι) : Measure 𝒳 :=
  let c := ∫ x, tiltedDensity g D t θ x ∂P
  P.withDensity fun x ↦ ENNReal.ofReal (c⁻¹ * tiltedDensity g D t θ x)

private lemma tiltedDensity_eq_tiltFn {P : Measure 𝒳} (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P)
    (t : ℝ) (θ : EuclideanSpace ℝ ι) (x : 𝒳) :
    tiltedDensity g D t θ x =
      tiltFn (t * g x + @Finset.sum ι ℝ _ (@Finset.univ ι (Fintype.ofFinite ι))
        (fun j ↦ θ.ofLp j * D j x)) := by rfl

private lemma tiltedDensity_zero_single [DecidableEq ι] {P : Measure 𝒳} (g : Lp ℝ 2 P)
    (D : ι → Lp ℝ 2 P) (k : ι) (s : ℝ) (x : 𝒳) :
    tiltedDensity g D 0 (s • EuclideanSpace.single k (1 : ℝ)) x = tiltedDensity (D k) D s 0 x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simp only [tiltedDensity_eq_tiltFn, zero_mul, zero_add, WithLp.ofLp_zero, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  congr 1
  have he : ∀ j : ι, (s • EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then s else 0 :=
    fun j ↦ by simp [EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  simp_rw [he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma measurable_tiltedDensity {P : Measure 𝒳} (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P)
    (t : ℝ) (θ : EuclideanSpace ℝ ι) : Measurable (tiltedDensity g D t θ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : tiltedDensity g D t θ =
      fun x ↦ tiltFn (t * g x + ∑ j : ι, θ.ofLp j * D j x) := by rfl
  rw [heq]
  exact continuous_tiltFn.measurable.comp ((measurable_const.mul g.1.measurable).add
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (D j).1.measurable))

private lemma integrable_tiltedDensity {P : Measure 𝒳} [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P) (t : ℝ) (θ : EuclideanSpace ℝ ι) :
    Integrable (tiltedDensity g D t θ) P ∧
      1 / 2 ≤ ∫ x, tiltedDensity g D t θ x ∂P ∧ ∫ x, tiltedDensity g D t θ x ∂P ≤ 3 / 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hint : Integrable (tiltedDensity g D t θ) P :=
    (integrable_const (3 / 2 : ℝ)).mono' (measurable_tiltedDensity g D t θ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, tiltedDensity_eq_tiltFn, abs_of_nonneg (tiltFn_nonneg _)]
        exact (tiltFn_bounds _).2)
  refine ⟨hint, ?_, ?_⟩
  · calc (1 / 2 : ℝ) = ∫ _ : 𝒳, (1 / 2 : ℝ) ∂P := by simp [probReal_univ]
      _ ≤ ∫ x, tiltedDensity g D t θ x ∂P :=
          integral_mono (integrable_const _) hint fun x ↦ by
            rw [tiltedDensity_eq_tiltFn]; exact (tiltFn_bounds _).1
  · calc ∫ x, tiltedDensity g D t θ x ∂P ≤ ∫ _ : 𝒳, (3 / 2 : ℝ) ∂P :=
          integral_mono hint (integrable_const _) fun x ↦ by
            rw [tiltedDensity_eq_tiltFn]; exact (tiltFn_bounds _).2
      _ = 3 / 2 := by simp [probReal_univ]

/-- For every $(t, \theta)$, `tiltedMeasure P g D t θ` is a probability measure. -/
theorem isProbabilityMeasure_tiltedMeasure (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P) (t : ℝ) (θ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (tiltedMeasure P g D t θ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_⟩
  obtain ⟨hint, hlo, _⟩ := integrable_tiltedDensity g D t θ
  set c := ∫ x, tiltedDensity g D t θ x ∂P
  have hc_ne : c ≠ 0 := by linarith
  have hnn : ∀ x, 0 ≤ c⁻¹ * tiltedDensity g D t θ x := fun x ↦
    mul_nonneg (inv_nonneg.mpr (by linarith))
      (by rw [tiltedDensity_eq_tiltFn]; exact tiltFn_nonneg _)
  dsimp only [tiltedMeasure]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul c⁻¹) (ae_of_all _ hnn),
    integral_const_mul, inv_mul_cancel₀ hc_ne, ENNReal.ofReal_one]

/-- At $(0, 0)$, `tiltedMeasure P g D 0 0` equals $P$. -/
@[simp]
theorem tiltedMeasure_zero_zero (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P) : tiltedMeasure P g D 0 0 = P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hd : ∀ x, tiltedDensity g D 0 0 x = 1 := fun x ↦ by
    simp [tiltedDensity_eq_tiltFn, tiltFn_zero]
  have hc : (∫ x, tiltedDensity g D 0 0 x ∂P) = 1 := by simp [hd, probReal_univ]
  have h1 : (fun x ↦ ENNReal.ofReal ((∫ y, tiltedDensity g D 0 0 y ∂P)⁻¹ *
      tiltedDensity g D 0 0 x)) = 1 := by
    ext x
    change ENNReal.ofReal ((∫ y, tiltedDensity g D 0 0 y ∂P)⁻¹ * tiltedDensity g D 0 0 x) = 1
    rw [hc, hd x]; simp
  dsimp only [tiltedMeasure]; rw [h1, withDensity_one]

/-- Any $o(t)$ perturbation $t \mapsto \theta(t)$ along `tiltedMeasure P g D t (θ t)` yields a
DQM path at $P$ with score $g$, provided $g$ and every $D_j$ belong to `zeroMeanL2 P`. -/
theorem hasDQMScoreAt_tiltedMeasure {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} (hg : g ∈ zeroMeanL2 P) {D : ι → Lp ℝ 2 P} (hD : ∀ j, D j ∈ zeroMeanL2 P)
    {θ : ℝ → EuclideanSpace ℝ ι} (hθ0 : θ 0 = 0)
    (hθ_coord : ∀ j : ι, Tendsto (fun t : ℝ ↦ t⁻¹ * (θ t).ofLp j) (𝓝[≠] 0) (𝓝 0)) :
    HasDQMScoreAt (fun t ↦ tiltedMeasure P g D t (θ t)) P g := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hprob : ∀ t, IsProbabilityMeasure (tiltedMeasure P g D t (θ t)) :=
    fun t ↦ isProbabilityMeasure_tiltedMeasure P g D t (θ t)
  refine ⟨by change tiltedMeasure P g D 0 (θ 0) = P; rw [hθ0, tiltedMeasure_zero_zero],
    Eventually.of_forall hprob, ?_⟩
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.1.measurable
  have hD_meas : ∀ j, Measurable (D j : 𝒳 → ℝ) := fun j ↦ (D j).1.measurable
  have hθ_zero : ∀ j : ι, Tendsto (fun t : ℝ ↦ (θ t).ofLp j) (𝓝[≠] 0) (𝓝 0) := fun j ↦ by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hmul : Tendsto (fun t : ℝ ↦ t * (t⁻¹ * (θ t).ofLp j)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [mul_zero] using ht.mul (hθ_coord j)
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht0 : t ≠ 0 := ht_ne
    field_simp [ht0]
  have hθ_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j : ι, |t⁻¹ * (θ t).ofLp j| ≤ 1 :=
    eventually_all.mpr fun j ↦
      ((hθ_coord j).eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).mono fun t ht ↦ by
        rw [Real.dist_eq, sub_zero] at ht; exact ht.le
  let M : 𝒳 → ℝ := fun x ↦ |g x| + ∑ j : ι, |D j x|
  have hM_memLp : MemLp M 2 P :=
    (Lp.memLp g).norm.add (memLp_finset_sum_local Finset.univ _ fun j _ ↦ (Lp.memLp (D j)).norm)
  have hM2_int : Integrable (fun x ↦ M x ^ 2) P := hM_memLp.integrable_sq
  let K : ℝ := ∫ x, M x ^ 2 ∂P
  let c : ℝ → ℝ := fun t ↦ ∫ x, tiltedDensity g D t (θ t) x ∂P
  have hc_bounds : ∀ t : ℝ, 1 / 2 ≤ c t ∧ c t ≤ 3 / 2 := fun t ↦
    ⟨(integrable_tiltedDensity g D t (θ t)).2.1, (integrable_tiltedDensity g D t (θ t)).2.2⟩
  let u : ℝ → 𝒳 → ℝ := fun t x ↦ t * g x + ∑ j : ι, (θ t).ofLp j * D j x
  have hu_int : ∀ t, Integrable (u t) P := fun t ↦
    ((Lp.memLp g).integrable one_le_two).const_mul t |>.add
      (integrable_finset_sum_local Finset.univ _ fun j _ ↦
        ((Lp.memLp (D j)).integrable one_le_two).const_mul _)
  have hu_mean : ∀ t, ∫ x, u t x ∂P = 0 := fun t ↦ by
    have hs : ∫ x, (∑ j : ι, (θ t).ofLp j * D j x) ∂P = 0 := by
      rw [integral_finset_sum_local Finset.univ _ fun j _ ↦
        ((Lp.memLp (D j)).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, mem_zeroMeanL2_iff.mp (hD j), mul_zero]
    dsimp [u]
    rw [integral_add (((Lp.memLp g).integrable one_le_two).const_mul t)
      (integrable_finset_sum_local Finset.univ _ fun j _ ↦
        ((Lp.memLp (D j)).integrable one_le_two).const_mul _),
      integral_const_mul, mem_zeroMeanL2_iff.mp hg, mul_zero, zero_add, hs]
  have hu_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x : 𝒳, |u t x| ≤ |t| * M x := by
    filter_upwards [hθ_ev, self_mem_nhdsWithin] with t ht ht_ne x
    have ht0 : t ≠ 0 := ht_ne
    have hsum : |∑ j : ι, (θ t).ofLp j * D j x| ≤ |t| * ∑ j : ι, |D j x| := by
      calc |∑ j : ι, (θ t).ofLp j * D j x|
          ≤ ∑ j : ι, |(θ t).ofLp j * D j x| := abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, |t| * (|t⁻¹ * (θ t).ofLp j| * |D j x|) := Finset.sum_congr rfl fun j _ ↦ by
            rw [← abs_mul, ← abs_mul]; congr 1; field_simp [ht0]
        _ ≤ ∑ j : ι, |t| * (1 * |D j x|) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht j) (abs_nonneg _))
              (abs_nonneg t)
        _ = |t| * ∑ j : ι, |D j x| := by simp [Finset.mul_sum]
    calc |u t x| ≤ |t * g x| + |∑ j : ι, (θ t).ofLp j * D j x| := abs_add_le _ _
      _ ≤ |t| * |g x| + |t| * ∑ j : ι, |D j x| := by rw [abs_mul]; exact add_le_add le_rfl hsum
      _ = |t| * M x := by dsimp [M]; ring
  have hc_sub : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |c t - 1| ≤ t ^ 2 * K := by
    filter_upwards [hu_bound] with t ht
    have hψ_int : Integrable (tiltedDensity g D t (θ t)) P :=
      (integrable_tiltedDensity g D t (θ t)).1
    have hsub1 : Integrable (fun x ↦ tiltedDensity g D t (θ t) x - 1) P :=
      hψ_int.sub (integrable_const 1)
    have hc_sub1 : ∫ x, (tiltedDensity g D t (θ t) x - 1) ∂P = c t - 1 := by
      rw [integral_sub hψ_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    have h_eq : c t - 1 = ∫ x, (tiltedDensity g D t (θ t) x - 1 - u t x) ∂P := by
      rw [integral_sub hsub1 (hu_int t), hc_sub1, hu_mean t, sub_zero]
    rw [h_eq, ← Real.norm_eq_abs]
    calc ‖∫ x, (tiltedDensity g D t (θ t) x - 1 - u t x) ∂P‖
        ≤ ∫ x, ‖tiltedDensity g D t (θ t) x - 1 - u t x‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ x, t ^ 2 * M x ^ 2 ∂P := by
          refine integral_mono (hsub1.sub (hu_int t)).norm (hM2_int.const_mul (t ^ 2)) fun x ↦ ?_
          rw [Real.norm_eq_abs, tiltedDensity_eq_tiltFn]
          have h1 : |tiltFn (u t x) - 1 - u t x| ≤ u t x ^ 2 := abs_tiltFn_sub_one_sub_le (u t x)
          have h2 : u t x ^ 2 ≤ (|t| * M x) ^ 2 := by
            rw [← sq_abs (u t x)]; exact pow_le_pow_left₀ (abs_nonneg _) (ht x) 2
          change |tiltFn (u t x) - 1 - u t x| ≤ _
          linarith [h1, h2, show (|t| * M x) ^ 2 = t ^ 2 * M x ^ 2 from by rw [mul_pow, sq_abs]]
      _ = t ^ 2 * K := integral_const_mul _ _
  have hlim_a : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * |t| * K) ?_ ?_
    · filter_upwards [hc_sub, self_mem_nhdsWithin] with t ht ht_ne
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have h1 := mul_le_mul_of_nonneg_left (sqrt_inv_normConst_sub_one_le (hc_bounds t).1 ht)
        (inv_nonneg.mpr (abs_nonneg t))
      have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
      have h2 : |t|⁻¹ * (2 * (t ^ 2 * K)) = 2 * |t| * K := by rw [← sq_abs t]; field_simp [ht_abs]
      linarith
    · have h_abs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero, zero_mul] using (h_abs.const_mul 2).mul_const K
  let ρ : ℝ → 𝒳 → ℝ := fun t x ↦ (c t)⁻¹ * tiltedDensity g D t (θ t) x
  have hρ_nonneg : ∀ t x, 0 ≤ ρ t x := fun t x ↦
    mul_nonneg (inv_nonneg.mpr (by linarith [(hc_bounds t).1]))
      (by rw [tiltedDensity_eq_tiltFn]; exact tiltFn_nonneg _)
  have hρ_meas : ∀ t, Measurable (ρ t) := fun t ↦
    measurable_const.mul (measurable_tiltedDensity g D t (θ t))
  let Φrem : ℝ → 𝒳 → ℝ := fun t x ↦ t⁻¹ * (√(ρ t x) - 1 - (t / 2) * g x)
  have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ ^ 2 * dqmRemainderSq P (tiltedMeasure P g D t (θ t)) t g = ∫ x, Φrem t x ^ 2 ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have : IsProbabilityMeasure (P.withDensity fun x ↦ ENNReal.ofReal (ρ t x)) := hprob t
    dsimp only [tiltedMeasure]
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self P,
      Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal] with x hxP hxQ
    change P.rnDeriv P x = 1 at hxP
    rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one, ENNReal.toReal_ofReal (hρ_nonneg t x)]
    dsimp [Φrem]; ring
  refine (tendsto_congr' h_rem_eq).mpr ?_
  let bound : 𝒳 → ℝ := fun x ↦ 2 * (4 * K) ^ 2 + 8 * M x ^ 2
  have hbound_int : Integrable bound P :=
    (integrable_const (2 * (4 * K) ^ 2)).add (hM2_int.const_mul 8)
  have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun x ↦ Φrem t x ^ 2) P :=
    Eventually.of_forall fun t ↦
      ((measurable_const.mul (((Real.continuous_sqrt.measurable.comp (hρ_meas t)).sub
        measurable_const).sub (measurable_const.mul hg_meas))).pow_const 2).aestronglyMeasurable
  have h_dom : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, ‖Φrem t x ^ 2‖ ≤ bound x := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      hc_sub, hu_bound, hθ_ev, self_mem_nhdsWithin] with t ht_ball hct hut hθt ht_ne
    have ht_le1 : |t| ≤ 1 := by
      have hd : dist t 0 < 1 := Metric.mem_ball.mp ht_ball
      rw [Real.dist_eq, sub_zero] at hd; exact hd.le
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
    set p₁ := t⁻¹ * (√((c t)⁻¹) - 1) * √(tiltedDensity g D t (θ t) x)
    set p₂ := t⁻¹ * (√(tiltedDensity g D t (θ t) x) - 1 - (1 / 2) * u t x)
    set p₃ := (1 / 2 : ℝ) * ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x
    have hΦ_split : Φrem t x = p₁ + (p₂ + p₃) := by
      have ht0 : t ≠ 0 := ht_ne
      dsimp [Φrem, ρ, p₁, p₂, p₃]
      rw [Real.sqrt_mul hinv_pos, show ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x =
        t⁻¹ * ∑ j : ι, (θ t).ofLp j * D j x from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      dsimp [u]; field_simp [ht0]; ring
    have hψ_le2 : √(tiltedDensity g D t (θ t) x) ≤ 2 := by
      calc √(tiltedDensity g D t (θ t) x) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt
            (by rw [tiltedDensity_eq_tiltFn]; exact (tiltFn_le_two _).trans (by norm_num))
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hp₁_abs : |p₁| ≤ 4 * K := by
      have ha_t : |t⁻¹ * (√((c t)⁻¹) - 1)| ≤ 2 * K := by
        rw [abs_mul, abs_inv]
        have h1 := mul_le_mul_of_nonneg_left (sqrt_inv_normConst_sub_one_le (hc_bounds t).1 hct)
          (inv_nonneg.mpr (abs_nonneg t))
        have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        have h2 : |t|⁻¹ * (2 * (t ^ 2 * K)) = 2 * |t| * K := by rw [← sq_abs t]; field_simp [ht_abs]
        have h3 : |t| * K ≤ 1 * K := mul_le_mul_of_nonneg_right ht_le1
          (integral_nonneg fun _ ↦ sq_nonneg _)
        linarith
      rw [show p₁ = (t⁻¹ * (√((c t)⁻¹) - 1)) * √(tiltedDensity g D t (θ t) x) from rfl,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg (t⁻¹ * (√((c t)⁻¹) - 1))]
    have hu_div : |t|⁻¹ * |u t x| ≤ M x := by
      calc |t|⁻¹ * |u t x| ≤ |t|⁻¹ * (|t| * M x) :=
            mul_le_mul_of_nonneg_left (hut x) (inv_nonneg.mpr (abs_nonneg t))
        _ = M x := inv_mul_cancel_left₀ (abs_ne_zero.mpr ht_ne) _
    have hp₂_abs : |p₂| ≤ (3 / 2) * M x := by
      have hterm1 : |t⁻¹ * (√(tiltFn (u t x)) - 1)| ≤ M x := by
        rw [abs_mul, abs_inv]
        exact (mul_le_mul_of_nonneg_left (abs_sqrt_tiltFn_sub_one_le (u t x))
          (inv_nonneg.mpr (abs_nonneg t))).trans hu_div
      have hterm2 : |t⁻¹ * ((1 / 2) * u t x)| ≤ (1 / 2) * M x := by
        rw [show t⁻¹ * ((1 / 2) * u t x) = (1 / 2) * (t⁻¹ * u t x) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_inv]
        linarith
      have hsub : p₂ = t⁻¹ * (√(tiltFn (u t x)) - 1) - t⁻¹ * ((1 / 2) * u t x) := by
        dsimp [p₂]; rw [tiltedDensity_eq_tiltFn]; ring
      rw [hsub]; linarith [abs_sub (t⁻¹ * (√(tiltFn (u t x)) - 1)) (t⁻¹ * ((1 / 2) * u t x))]
    have hp₃_abs : |p₃| ≤ (1 / 2) * M x := by
      dsimp [p₃]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x| ≤ M x := by
        calc |∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x|
            ≤ ∑ j : ι, |(t⁻¹ * (θ t).ofLp j) * D j x| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : ι, |D j x| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hθt j)
          _ ≤ M x := by dsimp [M]; linarith [abs_nonneg (g x)]
      linarith
    have hp₁_sq : p₁ ^ 2 ≤ (4 * K) ^ 2 := by
      rw [← sq_abs p₁]; exact pow_le_pow_left₀ (abs_nonneg _) hp₁_abs 2
    have hp23_sq : (p₂ + p₃) ^ 2 ≤ (2 * M x) ^ 2 := by
      rw [← sq_abs (p₂ + p₃)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_add_le p₂ p₃, hp₂_abs, hp₃_abs]) 2
    rw [hΦ_split]; dsimp [bound]; nlinarith [sq_nonneg (p₁ - (p₂ + p₃)), hp₁_sq, hp23_sq]
  have h_pt_lim : ∀ᵐ x ∂P, Tendsto (fun t ↦ Φrem t x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    let v : ℝ → ℝ := fun t ↦ g x + ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x
    have hv_lim : Tendsto v (𝓝[≠] 0) (𝓝 (g x)) := by
      have hs : Tendsto (fun t : ℝ ↦ ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x) (𝓝[≠] 0) (𝓝 0) := by
        simpa using tendsto_finset_sum_local Finset.univ
          (fun j t ↦ (t⁻¹ * (θ t).ofLp j) * D j x) (fun _ ↦ (0 : ℝ)) fun j _ ↦ by
          simpa using (hθ_coord j).mul_const (D j x)
      simpa [v] using tendsto_const_nhds.add hs
    have hu_lim : Tendsto (fun t : ℝ ↦ u t x) (𝓝[≠] 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hs : Tendsto (fun t : ℝ ↦ ∑ j : ι, (θ t).ofLp j * D j x) (𝓝[≠] 0) (𝓝 0) := by
        simpa using tendsto_finset_sum_local Finset.univ
          (fun j t ↦ (θ t).ofLp j * D j x) (fun _ ↦ (0 : ℝ)) fun j _ ↦ by
          simpa using (hθ_zero j).mul_const (D j x)
      simpa [u] using (ht.mul_const (g x)).add hs
    have hsqrt_u : Tendsto (fun t : ℝ ↦ √(tiltFn (u t x))) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ tiltFn (u t x)) (𝓝[≠] 0) (𝓝 1) := by
        rw [← tiltFn_zero]; exact (continuous_tiltFn.tendsto 0).comp hu_lim
      rw [← Real.sqrt_one]; exact (Real.continuous_sqrt.tendsto 1).comp h1
    have hden_lim :
        Tendsto (fun t : ℝ ↦ (1 + u t x ^ 2) * (√(tiltFn (u t x)) + 1)) (𝓝[≠] 0) (𝓝 2) := by
      have hd1 : Tendsto (fun t : ℝ ↦ 1 + u t x ^ 2) (𝓝[≠] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hu_lim.pow 2)
      have hd2 : Tendsto (fun t : ℝ ↦ √(tiltFn (u t x)) + 1) (𝓝[≠] 0) (𝓝 2) := by
        simpa [one_add_one_eq_two] using hsqrt_u.add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [one_mul] using hd1.mul hd2
    have hp1_lim :
        Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1) * √(tiltFn (u t x))) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_mul] using hlim_a.mul hsqrt_u
    have hp2_lim :
        Tendsto (fun t : ℝ ↦ t⁻¹ * (√(tiltFn (u t x)) - 1 - (1 / 2) * u t x)) (𝓝[≠] 0) (𝓝 0) := by
      have hfrac : Tendsto (fun t : ℝ ↦
          1 / ((1 + u t x ^ 2) * (√(tiltFn (u t x)) + 1)) - 1 / 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div hden_lim two_ne_zero).sub
          (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      have hlim_alt : Tendsto (fun t : ℝ ↦
          v t * (1 / ((1 + u t x ^ 2) * (√(tiltFn (u t x)) + 1)) - 1 / 2)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [mul_zero] using hv_lim.mul hfrac
      refine hlim_alt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht_ne
      have ht0 : t ≠ 0 := ht_ne
      rw [sqrt_tiltFn_sub_one_eq (u t x)]
      have huv : u t x = t * v t := by
        dsimp [u, v]; rw [mul_add, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by field_simp [ht0]
      change v t * (1 / ((1 + u t x ^ 2) * (√(tiltFn (u t x)) + 1)) - 1 / 2) =
        t⁻¹ * (u t x / ((1 + u t x ^ 2) * (√(tiltFn (u t x)) + 1)) - 1 / 2 * u t x)
      rw [huv]; field_simp [ht0]
    have hp3_lim :
        Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x)
          (𝓝[≠] 0) (𝓝 0) := by
      have hs : Tendsto (fun t : ℝ ↦ ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x) (𝓝[≠] 0) (𝓝 0) := by
        simpa using tendsto_finset_sum_local Finset.univ
          (fun j t ↦ (t⁻¹ * (θ t).ofLp j) * D j x) (fun _ ↦ (0 : ℝ)) fun j _ ↦ by
          simpa using (hθ_coord j).mul_const (D j x)
      simpa [mul_zero] using hs.const_mul (1 / 2 : ℝ)
    have hΦ_lim : Tendsto (fun t : ℝ ↦ Φrem t x) (𝓝[≠] 0) (𝓝 0) := by
      have hsum : Tendsto (fun t : ℝ ↦
          t⁻¹ * (√((c t)⁻¹) - 1) * √(tiltFn (u t x)) +
            (t⁻¹ * (√(tiltFn (u t x)) - 1 - (1 / 2) * u t x) +
              (1 / 2 : ℝ) * ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hp1_lim.add (hp2_lim.add hp3_lim)
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht_ne
      have ht0 : t ≠ 0 := ht_ne
      dsimp [Φrem, ρ]
      rw [tiltedDensity_eq_tiltFn, Real.sqrt_mul (inv_nonneg.mpr (by linarith [(hc_bounds t).1])),
        show ∑ j : ι, (t⁻¹ * (θ t).ofLp j) * D j x = t⁻¹ * ∑ j : ι, (θ t).ofLp j * D j x from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      change t⁻¹ * (√(c t)⁻¹ - 1) * √(tiltFn (u t x)) +
          (t⁻¹ * (√(tiltFn (u t x)) - 1 - 1 / 2 * u t x) +
            1 / 2 * (t⁻¹ * ∑ j : ι, (θ t).ofLp j * D j x)) =
        t⁻¹ * (√(c t)⁻¹ * √(tiltFn (u t x)) - 1 - t / 2 * g x)
      dsimp [u]; field_simp [ht0]; ring
    simpa using hΦ_lim.pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas h_dom hbound_int
    h_pt_lim

end TiltedSubmodel

/-- **Exact tangent-space equality on `probMeasureModel 𝒳` for regular nonlinear constraints**
(Appendix A.3): on any measurable space $\mathcal{X}$, if $\Phi(P) = 0$, $\Phi$ has canonical
gradient $D$ on `probMeasureModel 𝒳` with positive-definite covariance `l2CovMatrix P D`, and
$(t, \theta) \mapsto \Phi(\mathrm{tiltedMeasure}\,P\,g\,D\,t\,\theta)$ is strictly differentiable
at $(0, 0)$ for every $g \in T_1(P) \cap (\mathrm{span}\,D)^\perp$, then
`semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | Φ Q = 0} P = constrainedTangentSpace T₁ D`.
-/
theorem semiparametricTangentSpace_constrained_probMeasureModel_eq [Fintype ι]
    {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {D : ι → Lp ℝ 2 P}
    (hP : Φ P = 0)
    (hD : IsCanonicalGradientAt (probMeasureModel 𝒳) Φ P D)
    (hpos : (l2CovMatrix P D).PosDef)
    (hreg : ∀ g ∈ constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) D,
      ∃ L : ℝ × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
        HasStrictFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦
          Φ (tiltedMeasure P g D p.1 p.2)) L (0, 0)) :
    semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | Φ Q = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) D := by
  classical
  refine semiparametricTangentSpace_constrained_eq_of_submodel hP hD hpos ?_
  intro g hg
  obtain ⟨L, hL⟩ := hreg g hg
  have hD_zm : ∀ j, D j ∈ zeroMeanL2 P := fun j ↦ by
    have := hD.1 j; rwa [semiparametricTangentSpace_probMeasureModel] at this
  have hg_mem := mem_constrainedTangentSpace_iff.mp hg
  have hg_zm : g ∈ zeroMeanL2 P := by
    have := hg_mem.1; rwa [semiparametricTangentSpace_probMeasureModel] at this
  have hL_eq :
      L = (covMatrixCLM P D).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι)) := by
    have hL10 : L (1, 0) = 0 := by
      have hlin : HasFDerivAt (fun t : ℝ ↦ (t, (0 : EuclideanSpace ℝ ι)))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
        (hasFDerivAt_id 0).prodMk (hasFDerivAt_const _ _)
      have hcomp := HasFDerivAt.comp (f := fun t : ℝ ↦ (t, (0 : EuclideanSpace ℝ ι)))
        (0 : ℝ) hL.hasFDerivAt hlin
      have hline : HasDerivAt (fun t : ℝ ↦ Φ (tiltedMeasure P g D t 0)) (L (1, 0)) 0 := by
        simpa [Function.comp_def] using hcomp.hasDerivAt
      have htend1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (tiltedMeasure P g D t 0) - Φ P))
          (𝓝[≠] 0) (𝓝 (L (1, 0))) := (hasDerivAt_iff_tendsto_slope.mp hline).congr fun t ↦ by
        simp [slope_def_module, tiltedMeasure_zero_zero]
      have hdqm : HasModelDQMScoreAt (probMeasureModel 𝒳)
          (fun t ↦ tiltedMeasure P g D t 0) P g :=
        ⟨Eventually.of_forall fun t ↦ isProbabilityMeasure_tiltedMeasure P g D t 0,
          hasDQMScoreAt_tiltedMeasure (θ := fun _ ↦ 0) hg_zm hD_zm rfl
            (fun _ ↦ by
              simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero]; exact tendsto_const_nhds)⟩
      have heq := tendsto_nhds_unique htend1 (hD.isGradientAt.2 _ g hdqm)
      ext j; rw [heq, gradientOperator_apply_apply, PiLp.zero_apply, real_inner_comm]
      exact hg_mem.2 j
    have hL0e : ∀ k : ι,
        L (0, EuclideanSpace.single k (1 : ℝ)) =
          covMatrixCLM P D (EuclideanSpace.single k (1 : ℝ)) := by
      intro k
      let e : EuclideanSpace ℝ ι := EuclideanSpace.single k (1 : ℝ)
      have htilted_eq : ∀ s : ℝ,
          tiltedMeasure P g D 0 (s • e) = tiltedMeasure P (D k) D s 0 := fun s ↦ by
        simp only [tiltedMeasure, e, tiltedDensity_zero_single]
      have hlin : HasFDerivAt (fun s : ℝ ↦ ((0 : ℝ), s • e))
          ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight e)) 0 :=
        (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id 0).smul_const e)
      have hL' : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ Φ (tiltedMeasure P g D p.1 p.2))
          L ((0 : ℝ), (0 : ℝ) • e) := by simpa using hL.hasFDerivAt
      have hcomp := HasFDerivAt.comp (f := fun s : ℝ ↦ ((0 : ℝ), s • e)) (0 : ℝ) hL' hlin
      have hline : HasDerivAt (fun s : ℝ ↦ Φ (tiltedMeasure P g D 0 (s • e))) (L (0, e)) 0 := by
        simpa [Function.comp_def] using hcomp.hasDerivAt
      have htend1 : Tendsto (fun s : ℝ ↦ s⁻¹ • (Φ (tiltedMeasure P g D 0 (s • e)) - Φ P))
          (𝓝[≠] 0) (𝓝 (L (0, e))) := (hasDerivAt_iff_tendsto_slope.mp hline).congr fun s ↦ by
        simp [slope_def_module, tiltedMeasure_zero_zero]
      have hdqm : HasModelDQMScoreAt (probMeasureModel 𝒳)
          (fun s ↦ tiltedMeasure P g D 0 (s • e)) P (D k) := by
        simp_rw [htilted_eq]
        exact ⟨Eventually.of_forall fun s ↦ isProbabilityMeasure_tiltedMeasure P (D k) D s 0,
          hasDQMScoreAt_tiltedMeasure (θ := fun _ ↦ 0) (hD_zm k) hD_zm rfl
            (fun _ ↦ by
              simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero]; exact tendsto_const_nhds)⟩
      have heq := tendsto_nhds_unique htend1 (hD.isGradientAt.2 _ (D k) hdqm)
      ext j; rw [heq, gradientOperator_apply_apply, covMatrixCLM_apply]
      have hsum : ∑ r : ι, l2CovMatrix P D j r * e.ofLp r = l2CovMatrix P D j k := by
        have he : ∀ r : ι, e.ofLp r = if r = k then 1 else 0 := fun r ↦ by
          simp [e, EuclideanSpace.single, PiLp.single_apply]
        simp_rw [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, l2CovMatrix_apply]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have he : p.2 = ∑ k : ι, p.2.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
    have hp_decomp : p = p.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ ι)) +
        ∑ k : ι, p.2.ofLp k • ((0 : ℝ), EuclideanSpace.single k (1 : ℝ)) := by
      ext
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
        exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp _) he
    conv_lhs => rw [hp_decomp]
    simp only [map_add, map_smul, map_sum, hL10, hL0e, smul_zero, zero_add]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    conv_rhs => rw [he, map_sum]
    simp [map_smul]
  refine ⟨tiltedMeasure P g D,
    Eventually.of_forall fun p ↦ isProbabilityMeasure_tiltedMeasure P g D p.1 p.2,
    tiltedMeasure_zero_zero P g D, hL_eq ▸ hL, fun θ hθ0 hθ_deriv ↦
    hasDQMScoreAt_tiltedMeasure hg_zm hD_zm hθ0 (fun j ↦ ?_)⟩
  have hθ_ratio : Tendsto (fun t : ℝ ↦ t⁻¹ • θ t) (𝓝[≠] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hθ_deriv).congr fun t ↦ by
      simp [slope_def_module, hθ0]
  simpa [Function.comp_def, map_smul, smul_eq_mul] using
    ((EuclideanSpace.proj j).continuous.tendsto 0).comp hθ_ratio

/-- **Unconditional constrained canonical gradient formula on `probMeasureModel 𝒳`** (Appendix
A.3): under the regularity assumptions of
`semiparametricTangentSpace_constrained_probMeasureModel_eq`, the canonical gradient of any
`probMeasureModel 𝒳`-pathwise-differentiable functional $\psi$ relative to
$\{Q \in \mathrm{probMeasureModel}\,\mathcal{X} \mid \Phi(Q) = 0\}$ is
$D^*_{\mathcal{M}_1, i} - \Pi_{D_\Phi}(D^*_{\mathcal{M}_1, i})$. -/
theorem canonicalGradient_constrained_probMeasureModel_eq [Fintype ι] [DecidableEq ι]
    {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {DΦ : ι → Lp ℝ 2 P}
    (hP : Φ P = 0)
    (hDΦ : IsCanonicalGradientAt (probMeasureModel 𝒳) Φ P DΦ)
    (hpos : (l2CovMatrix P DΦ).PosDef)
    (hreg : ∀ g ∈ constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) DΦ,
      ∃ L : ℝ × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
        HasStrictFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦
          Φ (tiltedMeasure P g DΦ p.1 p.2)) L (0, 0))
    {ι' : Type*} [Fintype ι'] {ψ : Measure 𝒳 → EuclideanSpace ℝ ι'}
    (hψ : IsPathwiseDifferentiableAt (probMeasureModel 𝒳) ψ P) (i : ι') :
    canonicalGradient {Q ∈ probMeasureModel 𝒳 | Φ Q = 0} ψ P i =
      canonicalGradient (probMeasureModel 𝒳) ψ P i -
        spanProjection P DΦ (canonicalGradient (probMeasureModel 𝒳) ψ P i) :=
  canonicalGradient_constrained_eq hDΦ hpos
    (semiparametricTangentSpace_constrained_probMeasureModel_eq hP hDΦ hpos hreg) hψ i

private lemma hasStrictFDerivAt_tiltedIntegral [Finite ι] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P) {η : 𝒳 → ℝ}
    (hη_meas : Measurable η) (hη_bdd : ∃ C : ℝ, ∀ x, |η x| ≤ C) :
    ∃ L : ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ,
      HasStrictFDerivAt
        (fun p : ℝ × EuclideanSpace ℝ ι ↦ ∫ x, tiltedDensity g D p.1 p.2 x * η x ∂P)
        L (0, 0) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C₀, hC₀⟩ := hη_bdd
  let C : ℝ := max C₀ 0
  have hC : ∀ x, |η x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.1.measurable
  have hD_meas : ∀ j, Measurable (D j : 𝒳 → ℝ) := fun j ↦ (D j).1.measurable
  let fstCLM : ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ ι)
  let sndProj : ι → ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ := fun j ↦
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι))
  let Lx : 𝒳 → (ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun x ↦
    (g x) • fstCLM + ∑ j : ι, (D j x) • sndProj j
  have hLx_apply : ∀ x p, Lx x p = p.1 * g x + ∑ j : ι, p.2.ofLp j * D j x := fun x p ↦ by
    simp [Lx, fstCLM, sndProj, smul_eq_mul, mul_comm]
  let F : (ℝ × EuclideanSpace ℝ ι) → 𝒳 → ℝ := fun p x ↦ tiltedDensity g D p.1 p.2 x * η x
  let F' : (ℝ × EuclideanSpace ℝ ι) → 𝒳 → (ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun p x ↦
    (tiltDeriv (Lx x p) * η x) • Lx x
  let G : (ℝ × EuclideanSpace ℝ ι) → (ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun p ↦
    (∫ x, tiltDeriv (Lx x p) * η x * g x ∂P) • fstCLM +
      ∑ j : ι, (∫ x, tiltDeriv (Lx x p) * η x * D j x ∂P) • sndProj j
  have h_norm_fst : ‖fstCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa [fstCLM] using norm_fst_le p
  have h_norm_snd : ∀ j : ι, ‖sndProj j‖ ≤ 1 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      simpa [sndProj, Real.norm_eq_abs, one_mul] using
        (PiLp.norm_apply_le p.2 j).trans (norm_snd_le p)
  let bound : 𝒳 → ℝ := fun x ↦ C * (|g x| + ∑ j : ι, |D j x|)
  have hbound_int : Integrable bound P :=
    (((Lp.memLp g).integrable one_le_two).norm.add
      (integrable_finset_sum_local Finset.univ _ fun j _ ↦
        ((Lp.memLp (D j)).integrable one_le_two).norm)).const_mul C
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) P := fun p ↦
    ((measurable_tiltedDensity g D p.1 p.2).mul hη_meas).aestronglyMeasurable
  have hF_int : ∀ p, Integrable (F p) P := fun p ↦
    (integrable_const ((3 / 2 : ℝ) * C)).mono' (hF_meas p) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have ht : |tiltedDensity g D p.1 p.2 x| ≤ 3 / 2 := by
        rw [tiltedDensity_eq_tiltFn, abs_of_nonneg (tiltFn_nonneg _)]
        exact (tiltFn_bounds _).2
      exact mul_le_mul ht (hC x) (abs_nonneg _) (by positivity))
  have hLx_bound : ∀ x, ‖Lx x‖ ≤ |g x| + ∑ j : ι, |D j x| := fun x ↦
    (norm_add_le _ _).trans <| add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) h_norm_fst)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (h_norm_snd j)))
  have hF'_bound : ∀ p x, ‖F' p x‖ ≤ bound x := fun p x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |tiltDeriv (Lx x p)| * |η x| * ‖Lx x‖
        ≤ (1 * C) * (|g x| + ∑ j : ι, |D j x|) :=
          mul_le_mul (mul_le_mul (abs_tiltDeriv_le_one _) (hC x) (abs_nonneg _) zero_le_one)
            (hLx_bound x) (norm_nonneg _) (by positivity)
      _ = bound x := by ring
  have hF'_decomp : ∀ p x, F' p x = (tiltDeriv (Lx x p) * η x * g x) • fstCLM +
      ∑ j : ι, (tiltDeriv (Lx x p) * η x * D j x) • sndProj j := fun p x ↦ by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp only [F', Lx, FunLike.coe_smul, add_apply, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoeff_meas : ∀ p, Measurable fun x ↦ tiltDeriv (Lx x p) * η x := fun p ↦ by
    have hLx_m : Measurable fun x ↦ Lx x p := by
      simp_rw [hLx_apply]
      exact (measurable_const.mul hg_meas).add
        (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hD_meas j))
    exact (continuous_tiltDeriv.measurable.comp hLx_m).mul hη_meas
  have hF'_meas : ∀ p, AEStronglyMeasurable (F' p) P := fun p ↦ by
    have h1 : AEStronglyMeasurable (fun x ↦ (tiltDeriv (Lx x p) * η x * g x) • fstCLM) P :=
      ((hcoeff_meas p).mul hg_meas).aestronglyMeasurable.smul aestronglyMeasurable_const
    have h2 : AEStronglyMeasurable
        (fun x ↦ ∑ j : ι, (tiltDeriv (Lx x p) * η x * D j x) • sndProj j) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((hcoeff_meas p).mul (hD_meas j)).aestronglyMeasurable.smul aestronglyMeasurable_const
    rw [show F' p = fun x ↦ (tiltDeriv (Lx x p) * η x * g x) • fstCLM +
        ∑ j : ι, (tiltDeriv (Lx x p) * η x * D j x) • sndProj j from funext (hF'_decomp p)]
    exact h1.add h2
  have h_deriv_pt : ∀ x p, HasFDerivAt (F · x) (F' p x) p := fun x p ↦ by
    have ht_fd := (hasDerivAt_tiltFn (Lx x p)).comp_hasFDerivAt p (Lx x).hasFDerivAt
    have hη_fd : HasFDerivAt (fun q ↦ tiltFn (Lx x q) * η x)
        ((tiltDeriv (Lx x p) * η x) • Lx x) p := by
      simpa [smul_smul, mul_comm] using ht_fd.mul_const (η x)
    have hFeq : (fun q ↦ F q x) = fun q ↦ tiltFn (Lx x q) * η x := funext fun q ↦ by
      rw [show F q x = tiltedDensity g D q.1 q.2 x * η x from rfl,
        tiltedDensity_eq_tiltFn, hLx_apply]
    rw [hFeq]; exact hη_fd
  have h_int_eq : ∀ p, ∫ x, F' p x ∂P = G p := fun p ↦ by
    have hcoeff_int : ∀ (u : 𝒳 → ℝ), MemLp u 2 P →
        Integrable (fun x ↦ tiltDeriv (Lx x p) * η x * u x) P := fun u hu ↦
      ((hu.integrable one_le_two).norm.const_mul C).mono'
        ((hcoeff_meas p).aestronglyMeasurable.mul hu.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |tiltDeriv (Lx x p)| * |η x| * |u x|
              ≤ 1 * C * ‖u x‖ := mul_le_mul
                (mul_le_mul (abs_tiltDeriv_le_one _) (hC x) (abs_nonneg _) zero_le_one)
                (by rw [Real.norm_eq_abs]) (abs_nonneg _) (by positivity)
            _ = C * ‖u x‖ := by ring)
    rw [show F' p = fun x ↦ (tiltDeriv (Lx x p) * η x * g x) • fstCLM +
        ∑ j : ι, (tiltDeriv (Lx x p) * η x * D j x) • sndProj j from funext (hF'_decomp p),
      integral_add ((hcoeff_int g (Lp.memLp g)).smul_const fstCLM)
        (integrable_finset_sum_local Finset.univ
          (fun j x ↦ (tiltDeriv (Lx x p) * η x * D j x) • sndProj j)
          fun j _ ↦ (hcoeff_int (D j) (Lp.memLp (D j))).smul_const (sndProj j)),
      integral_smul_const,
      integral_finset_sum_local Finset.univ
        (fun j x ↦ (tiltDeriv (Lx x p) * η x * D j x) • sndProj j)
        fun j _ ↦ (hcoeff_int (D j) (Lp.memLp (D j))).smul_const (sndProj j)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _
  have hG_deriv : ∀ p, HasFDerivAt (fun q ↦ ∫ x, F q x ∂P) (G p) p := fun p ↦ by
    rw [← h_int_eq p]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Eventually.of_forall hF_meas) (hF_int p) (hF'_meas p)
      (ae_of_all _ fun x q _ ↦ hF'_bound q x) hbound_int (ae_of_all _ fun x q _ ↦ h_deriv_pt x q)
  have hG_cont : ContinuousAt G (0, 0) := by
    have hcoeff_cont : ∀ (u : 𝒳 → ℝ), MemLp u 2 P →
        ContinuousAt (fun p ↦ ∫ x, tiltDeriv (Lx x p) * η x * u x ∂P) (0, 0) := fun u hu ↦ by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * |u x|)
        (Eventually.of_forall fun p ↦
          (hcoeff_meas p).aestronglyMeasurable.mul hu.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |tiltDeriv (Lx x p)| * |η x| * |u x|
              ≤ 1 * C * |u x| := mul_le_mul
                (mul_le_mul (abs_tiltDeriv_le_one _) (hC x) (abs_nonneg _) zero_le_one)
                le_rfl (abs_nonneg _) (by positivity)
            _ = C * |u x| := by ring)
        ((hu.integrable one_le_two).norm.const_mul C)
        (ae_of_all _ fun x ↦ (((continuous_tiltDeriv.continuousAt.comp
          (Lx x).continuous.continuousAt).mul continuousAt_const).mul continuousAt_const).tendsto)
    refine ((hcoeff_cont g (Lp.memLp g)).smul continuousAt_const).add ?_
    exact tendsto_finset_sum_local Finset.univ
      (fun j p ↦ (∫ x, tiltDeriv (Lx x p) * η x * D j x ∂P) • sndProj j) _ fun j _ ↦
        (hcoeff_cont (D j) (Lp.memLp (D j))).smul continuousAt_const
  exact ⟨G (0, 0), hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall hG_deriv) hG_cont⟩

/-- Strict differentiability at $(0, 0)$ of the expectation map
`(t, θ) ↦ ∫ η d(tiltedMeasure P g D t θ)` for any bounded measurable observable `η`. -/
theorem hasStrictFDerivAt_tiltedMeasure_integral [Finite ι] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (g : Lp ℝ 2 P) (D : ι → Lp ℝ 2 P) {η : 𝒳 → ℝ}
    (hη_meas : Measurable η) (hη_bdd : ∃ C : ℝ, ∀ x, |η x| ≤ C) :
    ∃ L : ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦
        ∫ x, η x ∂(tiltedMeasure P g D p.1 p.2)) L (0, 0) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Lnum, hLnum⟩ := hasStrictFDerivAt_tiltedIntegral g D hη_meas hη_bdd
  obtain ⟨Lden, hLden⟩ :=
    hasStrictFDerivAt_tiltedIntegral g D (η := fun _ : 𝒳 ↦ (1 : ℝ)) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩
  have hden0 : (∫ x, tiltedDensity g D 0 0 x * (1 : ℝ) ∂P) = 1 := by
    simp [tiltedDensity_eq_tiltFn, tiltFn_zero, probReal_univ]
  have hinv := (hasStrictFDerivAt_inv (by linarith [hden0])).comp (0, 0) hLden
  refine ⟨_, (hLnum.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)⟩
  obtain ⟨hint, hlo, _⟩ := integrable_tiltedDensity g D p.1 p.2
  set c := ∫ x, tiltedDensity g D p.1 p.2 x ∂P
  have hnn : ∀ x, 0 ≤ c⁻¹ * tiltedDensity g D p.1 p.2 x := fun x ↦
    mul_nonneg (inv_nonneg.mpr (by linarith))
      (by rw [tiltedDensity_eq_tiltFn]; exact tiltFn_nonneg _)
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (c⁻¹ * tiltedDensity g D p.1 p.2 x) :=
    (measurable_const.mul (measurable_tiltedDensity g D p.1 p.2)).ennreal_ofReal
  dsimp only [tiltedMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x ↦ (ENNReal.ofReal (c⁻¹ * tiltedDensity g D p.1 p.2 x)).toReal • η x) =
      fun x ↦ c⁻¹ * (tiltedDensity g D p.1 p.2 x * η x) from funext fun x ↦ by
        rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul]; ring,
    integral_const_mul, mul_comm]
  simp [c]

end ConstrainedTangentEquality

section MutualIndependenceModel

/-- A full-data distribution $P^*$ on `CaptureHistory K` satisfies the mutual-independence model
${\cal M}^F_{III}$ (Section 2.3 lines 264–270) if it is a valid full-data distribution factoring
as the product of its $K$ Bernoulli coordinate marginals:
$P^*(b) = \prod_{k=1}^K P^*(B^*(k) = b(k))$. -/
def IsMutualIndepDist {K : ℕ} (Pstar : CaptureHistory K → ℝ) : Prop :=
  IsFullDist Pstar ∧
    ∀ b : CaptureHistory K,
      Pstar b = ∏ k : Fin K,
        if b k = false then fullZeroProb k Pstar else 1 - fullZeroProb k Pstar

/-- Definitional unfolding of `IsMutualIndepDist`. -/
lemma isMutualIndepDist_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    IsMutualIndepDist Pstar =
      (IsFullDist Pstar ∧
        ∀ b : CaptureHistory K,
          Pstar b = ∏ k : Fin K,
            if b k = false then fullZeroProb k Pstar else 1 - fullZeroProb k Pstar) := by rfl

/-- Under the mutual-independence model ${\cal M}^F_{III}$, the capture probability equals
$\Psi^F(P^*) = 1 - \prod_{k=1}^K P^*(B^*(k) = 0)$. -/
theorem fullTarget_of_isMutualIndepDist {K : ℕ} {Pstar : CaptureHistory K → ℝ}
    (hM : IsMutualIndepDist Pstar) :
    fullTarget Pstar = 1 - ∏ k : Fin K, fullZeroProb k Pstar := by
  rw [fullTarget_def, hM.2 (zeroHistory K)]
  simp only [zeroHistory_apply, ite_true]

/-- Bernstein's XOR distribution on $K = 3$ samples ($1/4$ mass on each of the four even-parity
histories `(0,0,0), (0,1,1), (1,0,1), (1,1,0)`): every pair of samples is independent
($\Phi_{II, j_1, j_2}(P^*) = 0$ for all $j_1 \neq j_2$), yet $(B^*(1), B^*(2), B^*(3))$ are NOT
mutually independent ($P^*(0,0,0) = 1/4 \neq 1/8 = \prod_k P^*(B^*(k)=0)$). This witnesses the
strict gap in Section 2.3 lines 265–269 between pairwise independence $\Phi_{III}(P^*) = 0$ and
full mutual independence for $K \ge 3$. -/
noncomputable def bernsteinXorDist : CaptureHistory 3 → ℝ := fun b ↦
  if captureCount b = 0 ∨ captureCount b = 2 then 1 / 4 else 0

/-- Bernstein's XOR distribution is a valid full-data distribution satisfying all three pairwise
independence constraints (`indepConstraint j₁ j₂ = 0` for all $j_1 \neq j_2$) while failing
`IsMutualIndepDist`. -/
theorem exists_pairwiseIndep_not_mutualIndep_three :
    IsFullDist bernsteinXorDist ∧
    (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      fullZeroPairProb j₁ j₂ bernsteinXorDist =
        fullZeroProb j₁ bernsteinXorDist * fullZeroProb j₂ bernsteinXorDist) ∧
    ¬ IsMutualIndepDist bernsteinXorDist := by
  have heval : ∀ b0 b1 b2 : Bool,
      bernsteinXorDist ![b0, b1, b2] =
        if (b0 = false ∧ b1 = false ∧ b2 = false) ∨
           (b0 = false ∧ b1 = true ∧ b2 = true) ∨
           (b0 = true ∧ b1 = false ∧ b2 = true) ∨
           (b0 = true ∧ b1 = true ∧ b2 = false) then (1 / 4 : ℝ) else 0 := by
    intro b0 b1 b2
    simp only [bernsteinXorDist]
    refine if_congr ?_ rfl rfl
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hprob : ProbabilityTheory.IsProbDist bernsteinXorDist := by
    refine ⟨fun b ↦ ?_, ?_⟩
    · simp only [bernsteinXorDist]; split_ifs <;> norm_num
    · rw [sum_captureHistory_three]
      simp only [heval]
      norm_num
  have h0_val : bernsteinXorDist (zeroHistory 3) = 1 / 4 := by
    have hz : zeroHistory 3 = ![false, false, false] := by ext i; fin_cases i <;> rfl
    rw [hz, heval]
    norm_num
  have hfull : IsFullDist bernsteinXorDist :=
    ⟨hprob, by rw [h0_val]; norm_num, by rw [h0_val]; norm_num⟩
  have hmarg : ∀ j : Fin 3, fullZeroProb j bernsteinXorDist = 1 / 2 := by
    intro j
    rw [fullZeroProb_def, sum_captureHistory_three]
    fin_cases j <;> simp only [heval] <;> norm_num
  have hpair : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      fullZeroPairProb j₁ j₂ bernsteinXorDist =
        fullZeroProb j₁ bernsteinXorDist * fullZeroProb j₂ bernsteinXorDist := by
    intro j₁ j₂ hne
    rw [hmarg j₁, hmarg j₂, fullZeroPairProb_def, sum_captureHistory_three]
    fin_cases j₁ <;> fin_cases j₂
    all_goals first
      | exact absurd rfl hne
      | (simp only [heval]; norm_num)
  refine ⟨hfull, hpair, ?_⟩
  intro hmut
  have htarget := fullTarget_of_isMutualIndepDist hmut
  rw [fullTarget_def, h0_val] at htarget
  simp_rw [hmarg, Fin.prod_univ_three] at htarget
  norm_num at htarget

end MutualIndependenceModel

end Papers.arxiv_2105_05373
