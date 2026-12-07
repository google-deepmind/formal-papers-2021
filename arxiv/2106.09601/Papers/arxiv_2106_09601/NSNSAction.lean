module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09601.FluxActions
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Global NS-NS Gravitational Action Identity (§5.1, Eq. 5.1)

This module proves the pointwise curvature-divergence identity and global Riemannian integral
identity for the closed-string NS-NS action `S_{NS}[g, B] = ∫ (R(g) - 1/12 H²) vol_g`
(Eq. (5.1)) of `arXiv:2106.09601v1` (E. Boffo and P. Schupp) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2106_09601.nsRicciContraction_add_divergence_eq`: pointwise identity
  `nsRicciContraction B x + div(nsFluxVectorField B)(x) = R(g)(x) - 1/2 ‖dB_x‖²`.
- `Papers.arxiv_2106_09601.nsRicciContraction_sub_scalarCurvature_eq_neg_divergence`,
  `Papers.arxiv_2106_09601.integral_nsRicciContraction_sub_eq_zero`: Stokes/divergence
  identity on boundaryless Riemannian manifolds for compactly supported smooth 2-forms `B`.
- `Papers.arxiv_2106_09601.integral_nsRicciContraction_eq`: global NS-NS gravitational action
  identity `∫ nsRicciContraction B dV = ∫ (R(g) - 1/2 ‖dB‖²) dV` on compact boundaryless
  Riemannian manifolds.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 5.1 (Eq. (5.1), lines 660–666).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle CovariantDerivative FiberBundle Matrix Riemannian.Tensor TauCeti TauCeti.Manifold
  VectorField
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

section PointwiseAndIntegral

variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Hm] {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def onbGamma {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (a c r : ι) : ℝ :=
  inner ℝ ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).leviCivitaConnection
    (E_sec c) x (b a)) (b r)

private lemma onb_leviCivita_expand {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (a c : ι) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).leviCivitaConnection
        (E_sec c) x (b a) = ∑ r : ι, onbGamma x b E_sec a c r • b r := by
  conv_lhs =>
    rw [← b.sum_repr' ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).leviCivitaConnection
      (E_sec c) x (b a))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [real_inner_comm]
  rfl

private def onbCovB {ι : Type*} [Fintype ι] (B : SmoothForm I M ℝ 2) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (k i j : ι) : ℝ :=
  let γ := onbGamma x b E_sec
  mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) -
    ∑ r : ι, γ k i r * B.1 x ![b r, b j] -
    ∑ r : ι, γ k j r * B.1 x ![b i, b r]

private def onbCovH {ι : Type*} [Fintype ι] (H : SmoothForm I M ℝ 3) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (k a i j : ι) : ℝ :=
  let γ := onbGamma x b E_sec
  mvfderiv I (fun y ↦ H.1 y ![E_sec a y, E_sec i y, E_sec j y]) x (b k) -
    ∑ r : ι, γ k a r * H.1 x ![b r, b i, b j] -
    ∑ r : ι, γ k i r * H.1 x ![b a, b r, b j] -
    ∑ r : ι, γ k j r * H.1 x ![b a, b i, b r]

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
private lemma onbH_swap01 {x : M} (H : SmoothForm I M ℝ 3) (u v w : TangentSpace I x) :
    H.1 x ![v, u, w] = -H.1 x ![u, v, w] := by
  have h := (H.1 x).map_swap ![u, v, w] (i := 0) (j := 1) (by decide)
  rwa [show ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v, u, w] by
    ext p; fin_cases p <;> rfl] at h

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
private lemma onbH_swap02 {x : M} (H : SmoothForm I M ℝ 3) (u v w : TangentSpace I x) :
    H.1 x ![w, v, u] = -H.1 x ![u, v, w] := by
  have h := (H.1 x).map_swap ![u, v, w] (i := 0) (j := 2) (by decide)
  rwa [show ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 2 = ![w, v, u] by
    ext p; fin_cases p <;> rfl] at h

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
private lemma onbH_swap12 {x : M} (H : SmoothForm I M ℝ 3) (u v w : TangentSpace I x) :
    H.1 x ![u, w, v] = -H.1 x ![u, v, w] := by
  have h := (H.1 x).map_swap ![u, v, w] (i := 1) (j := 2) (by decide)
  rwa [show ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 = ![u, w, v] by
    ext p; fin_cases p <;> rfl] at h

private lemma ricci_hTwistedConnection_onb [T2Space M] {ι : Type*} [Fintype ι]
    (B : SmoothForm I M ℝ 2) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (hE_at : ∀ i, E_sec i x = b i)
    (hE_cd : ∀ i, ContMDiff I I.tangent ∞ (T% (E_sec i))) (i j : ι) :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
    let H := mextDerivₗ I 2 B
    let cov := CovariantDerivative.leviCivitaConnection I M
    let covH := hTwistedConnection g H
    covH.ricciTensor x (b i) (b j) =
      cov.ricciTensor x (b i) (b j) -
        (4⁻¹ : ℝ) * ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r] -
        (2⁻¹ : ℝ) * ∑ k : ι, onbCovH H x b E_sec k k i j := by
  intro g H cov covH
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hE_md (a : ι) (y : M) : MDiffAt (T% (E_sec a)) y := (hE_cd a y).mdifferentiableAt (by simp)
  let cov' := g.leviCivitaConnection
  let A := hContorsionOneForm g H
  have hLC_eq : ∀ (Y : Π y : M, TangentSpace I y) (y : M) (v : TangentSpace I y),
      MDiffAt (T% Y) y → cov' Y y v = cov Y y v := fun Y y v hY ↦
    g.isLeviCivitaConnection_leviCivitaConnection.uniqueness
      (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
        I M) hY v
  have hcov'_tors : cov'.torsion = 0 := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hmetric_inner : ∀ {Y Z : Π y : M, TangentSpace I y},
      MDiffAt (T% Y) x → MDiffAt (T% Z) x → ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x v =
        inner ℝ (cov' Y x v) (Z x) + inner ℝ (Y x) (cov' Z x v) := fun hY hZ v ↦ by
    have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ v
    simpa only [g, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using hmc
  have hA_inner (y : M) (u v w : TangentSpace I y) :
      inner ℝ (A y u v) w = -(2⁻¹ : ℝ) * H.1 y ![v, u, w] := by
    rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I) (M := M) y]
    exact apply_hContorsionOneForm g H y u v w
  have hA_cd (p q : ι) :
      ContMDiff I I.tangent ∞ (T% (fun y ↦ A y (E_sec p y) (E_sec q y))) :=
    contMDiff_hContorsionOneForm_apply g H (hE_cd p) (hE_cd q)
  have hA_expand (u v : TangentSpace I x) :
      A x u v = ∑ r : ι, (-(2⁻¹ : ℝ) * H.1 x ![v, u, b r]) • b r := by
    conv_lhs => rw [← b.sum_repr' (A x u v)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_comm, hA_inner]
  let γ := onbGamma x b E_sec
  have hcov'_expand (a c : ι) : cov' (E_sec c) x (b a) = ∑ r : ι, γ a c r • b r :=
    onb_leviCivita_expand x b E_sec a c
  rw [covH.ricciTensor_eq_sum_inner x b (b i) (b j)]
  have hterm (k : ι) :
      inner ℝ (b k) (covH.curvatureTensor x (b k) (b i) (b j)) =
        inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j)) -
          (4⁻¹ : ℝ) * ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r] -
          (2⁻¹ : ℝ) * onbCovH H x b E_sec k k i j := by
    have : ContMDiffCovariantDerivative cov' ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    have hcurv_eq :
        covH.curvatureTensor x (b k) (b i) (b j) =
          covH.curvatureOperator (E_sec k) (E_sec i) (E_sec j) x := by
      rw [← hE_at k, ← hE_at i, ← hE_at j]
      exact covH.curvatureTensor_apply x (hE_cd k) (hE_cd i) (hE_cd j)
    have hXZ : MDiffAt (T% (fun y ↦ cov' (E_sec j) y (E_sec k y))) x :=
      ((cov'.contMDiff_apply (n := ∞) (hE_cd k) (hE_cd j)) x).mdifferentiableAt (by simp)
    have hYZ : MDiffAt (T% (fun y ↦ cov' (E_sec j) y (E_sec i y))) x :=
      ((cov'.contMDiff_apply (n := ∞) (hE_cd i) (hE_cd j)) x).mdifferentiableAt (by simp)
    have hadd :=
      CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero cov' hcov'_tors
        A (hE_md k x) (hE_md i x) hXZ hYZ ((hA_cd j k x).mdifferentiableAt (by simp))
        ((hA_cd j i x).mdifferentiableAt (by simp))
    have hcov_eq :
        cov'.curvatureOperator (E_sec k) (E_sec i) (E_sec j) x =
          cov.curvatureTensor x (b k) (b i) (b j) := by
      have hcongr :
          cov'.curvatureOperator (E_sec k) (E_sec i) (E_sec j) x =
            cov.curvatureOperator (E_sec k) (E_sec i) (E_sec j) x :=
        cov'.curvatureOperator_congr_covariantDerivative
          (cov' := cov)
          (fun σ y hσ ↦ ContinuousLinearMap.ext fun v ↦ hLC_eq σ y v hσ)
          (fun y ↦ hE_md j y)
          ((cov.contMDiff_apply (n := ∞) (hE_cd k) (hE_cd j) x).mdifferentiableAt (by simp))
          ((cov.contMDiff_apply (n := ∞) (hE_cd i) (hE_cd j) x).mdifferentiableAt (by simp))
      rw [hcongr, ← hE_at k, ← hE_at i, ← hE_at j]
      exact (cov.curvatureTensor_apply x (hE_cd k) (hE_cd i) (hE_cd j)).symm
    have hcovH_eq : covH = cov'.addOneForm A := hTwistedConnection_def g H
    rw [hcurv_eq, hcovH_eq, hadd, hcov_eq]
    simp only [inner_add_right, inner_sub_right]
    rw [hE_at k, hE_at i, hE_at j]
    have hd1 :
        inner ℝ (b k) (cov' (fun y ↦ A y (E_sec j y) (E_sec i y)) x (b k)) =
          -(2⁻¹ : ℝ) * mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) +
            (2⁻¹ : ℝ) * ∑ r : ι, γ k k r * H.1 x ![b r, b i, b j] := by
      have hm := hmetric_inner (hE_md k x) ((hA_cd j i x).mdifferentiableAt (by simp)) (b k)
      have hfn : (fun y ↦ inner ℝ (E_sec k y) (A y (E_sec j y) (E_sec i y))) =
          fun y ↦ -(2⁻¹ : ℝ) * H.1 y ![E_sec k y, E_sec i y, E_sec j y] := funext fun y ↦ by
        rw [real_inner_comm, hA_inner]
        have hc1 : H.1 y ![E_sec i y, E_sec j y, E_sec k y] =
            -H.1 y ![E_sec k y, E_sec j y, E_sec i y] := onbH_swap02 H _ _ _
        have hc2 : H.1 y ![E_sec k y, E_sec j y, E_sec i y] =
            -H.1 y ![E_sec k y, E_sec i y, E_sec j y] := onbH_swap12 H _ _ _
        rw [hc1, hc2]; ring
      have hd_lhs :
          mvfderiv I (fun y ↦ inner ℝ (E_sec k y) (A y (E_sec j y) (E_sec i y))) x (b k) =
            -(2⁻¹ : ℝ) *
              mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) := by
        rw [hfn]
        have hsmul := congrArg (· (b k)) (mvfderiv_const_smul_field
          (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (-(2⁻¹ : ℝ)))
        rw [show (fun y ↦ -(2⁻¹ : ℝ) * H.1 y ![E_sec k y, E_sec i y, E_sec j y]) =
            (-(2⁻¹ : ℝ)) • (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) from rfl, hsmul]
        simp only [smul_apply, smul_eq_mul, neg_mul]
      rw [hd_lhs, hE_at k, hE_at j, hE_at i, hcov'_expand k k, sum_inner] at hm
      have hsum : (∑ r : ι, inner ℝ (γ k k r • b r) (A x (b j) (b i))) =
          -(2⁻¹ : ℝ) * ∑ r : ι, γ k k r * H.1 x ![b r, b i, b j] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [real_inner_smul_left, real_inner_comm, hA_inner x (b j) (b i) (b r),
          onbH_swap02 H (b r) (b j) (b i), onbH_swap12 H (b r) (b i) (b j)]
        ring
      rw [hsum] at hm
      linarith
    have hd2 :
        inner ℝ (b k) (cov' (fun y ↦ A y (E_sec j y) (E_sec k y)) x (b i)) -
          inner ℝ (b k) (A x (cov' (E_sec j) x (b i)) (b k)) -
          inner ℝ (b k) (A x (b j) (cov' (E_sec k) x (b i))) = 0 := by
      have hm := hmetric_inner (hE_md k x) ((hA_cd j k x).mdifferentiableAt (by simp)) (b i)
      have hfn0 : (fun y ↦ inner ℝ (E_sec k y) (A y (E_sec j y) (E_sec k y))) = 0 :=
        funext fun y ↦ by
          rw [real_inner_comm, hA_inner y (E_sec j y) (E_sec k y) (E_sec k y),
            (H.1 y).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide), mul_zero]
          rfl
      have hderiv0 :
          mvfderiv I (fun y ↦ inner ℝ (E_sec k y) (A y (E_sec j y) (E_sec k y))) x (b i) = 0 := by
        rw [hfn0]; simp
      rw [hderiv0, hE_at k, hE_at j, hcov'_expand i k, sum_inner] at hm
      have h1 : inner ℝ (b k) (cov' (fun y ↦ A y (E_sec j y) (E_sec k y)) x (b i)) =
          (2⁻¹ : ℝ) * ∑ r : ι, γ i k r * H.1 x ![b k, b j, b r] := by
        have hsum : (∑ r : ι, inner ℝ (γ i k r • b r) (A x (b j) (b k))) =
            -(2⁻¹ : ℝ) * ∑ r : ι, γ i k r * H.1 x ![b k, b j, b r] := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [real_inner_smul_left, real_inner_comm, hA_inner x (b j) (b k) (b r)]; ring
        rw [hsum] at hm; linarith
      have h2 : inner ℝ (b k) (A x (cov' (E_sec j) x (b i)) (b k)) = 0 := by
        rw [real_inner_comm, hA_inner x (cov' (E_sec j) x (b i)) (b k) (b k),
          (H.1 x).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide), mul_zero]
      have h3 : inner ℝ (b k) (A x (b j) (cov' (E_sec k) x (b i))) =
          (2⁻¹ : ℝ) * ∑ r : ι, γ i k r * H.1 x ![b k, b j, b r] := by
        rw [real_inner_comm, hA_inner x (b j) (cov' (E_sec k) x (b i)) (b k), hcov'_expand i k]
        have hup : ![∑ r : ι, γ i k r • b r, b j, b k] =
            Function.update ![0, b j, b k] 0 (∑ r : ι, γ i k r • b r) := by
          ext p; fin_cases p <;> rfl
        rw [hup]
        change -(2⁻¹ : ℝ) *
            (H.1 x).toAlternatingMap
              (Function.update ![0, b j, b k] 0 (∑ r : ι, γ i k r • b r)) = _
        rw [AlternatingMap.map_update_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [AlternatingMap.map_update_smul, smul_eq_mul]
        have hv : Function.update ![0, b j, b k] 0 (b r) = ![b r, b j, b k] := by
          ext p; fin_cases p <;> rfl
        change -(2⁻¹ : ℝ) * (γ i k r * H.1 x (Function.update ![0, b j, b k] 0 (b r))) = _
        rw [hv, onbH_swap02 H (b k) (b j) (b r)]; ring
      rw [h1, h2, h3]; ring
    have hd1b :
        inner ℝ (b k) (A x (cov' (E_sec j) x (b k)) (b i)) =
          (2⁻¹ : ℝ) * ∑ r : ι, γ k j r * H.1 x ![b k, b r, b i] := by
      rw [real_inner_comm, hA_inner x (cov' (E_sec j) x (b k)) (b i) (b k), hcov'_expand k j]
      have hup : ![b i, ∑ r : ι, γ k j r • b r, b k] =
          Function.update ![b i, 0, b k] 1 (∑ r : ι, γ k j r • b r) := by
        ext p; fin_cases p <;> rfl
      rw [hup]
      change -(2⁻¹ : ℝ) *
          (H.1 x).toAlternatingMap
            (Function.update ![b i, 0, b k] 1 (∑ r : ι, γ k j r • b r)) = _
      rw [AlternatingMap.map_update_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
      have hv : Function.update ![b i, 0, b k] 1 (b r) = ![b i, b r, b k] := by
        ext p; fin_cases p <;> rfl
      change -(2⁻¹ : ℝ) * (γ k j r * H.1 x (Function.update ![b i, 0, b k] 1 (b r))) = _
      rw [hv, onbH_swap02 H (b k) (b r) (b i)]; ring
    have hd1c :
        inner ℝ (b k) (A x (b j) (cov' (E_sec i) x (b k))) =
          -(2⁻¹ : ℝ) * ∑ r : ι, γ k i r * H.1 x ![b k, b r, b j] := by
      rw [real_inner_comm, hA_inner x (b j) (cov' (E_sec i) x (b k)) (b k), hcov'_expand k i]
      have hup : ![∑ r : ι, γ k i r • b r, b j, b k] =
          Function.update ![0, b j, b k] 0 (∑ r : ι, γ k i r • b r) := by
        ext p; fin_cases p <;> rfl
      rw [hup]
      change -(2⁻¹ : ℝ) *
          (H.1 x).toAlternatingMap
            (Function.update ![0, b j, b k] 0 (∑ r : ι, γ k i r • b r)) = _
      rw [AlternatingMap.map_update_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
      have hv : Function.update ![0, b j, b k] 0 (b r) = ![b r, b j, b k] := by
        ext p; fin_cases p <;> rfl
      change -(2⁻¹ : ℝ) * (γ k i r * H.1 x (Function.update ![0, b j, b k] 0 (b r))) = _
      rw [hv, onbH_swap02 H (b k) (b j) (b r), onbH_swap12 H (b k) (b r) (b j)]; ring
    have hAA1 : inner ℝ (b k) (A x (A x (b j) (b i)) (b k)) = 0 := by
      rw [real_inner_comm, hA_inner x _ (b k) (b k),
        (H.1 x).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide), mul_zero]
    have hAA2 : inner ℝ (b k) (A x (A x (b j) (b k)) (b i)) =
        (4⁻¹ : ℝ) * ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r] := by
      rw [real_inner_comm, hA_inner x (A x (b j) (b k)) (b i) (b k), hA_expand (b j) (b k)]
      have hup : ![b i, ∑ r : ι, (-(2⁻¹ : ℝ) * H.1 x ![b k, b j, b r]) • b r, b k] =
          Function.update ![b i, 0, b k] 1
            (∑ r : ι, (-(2⁻¹ : ℝ) * H.1 x ![b k, b j, b r]) • b r) := by
        ext p; fin_cases p <;> rfl
      rw [hup]
      change -(2⁻¹ : ℝ) * (H.1 x).toAlternatingMap
          (Function.update ![b i, 0, b k] 1
            (∑ r : ι, (-(2⁻¹ : ℝ) * H.1 x ![b k, b j, b r]) • b r)) = _
      rw [AlternatingMap.map_update_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
      have hv : Function.update ![b i, 0, b k] 1 (b r) = ![b i, b r, b k] := by
        ext p; fin_cases p <;> rfl
      change -(2⁻¹ : ℝ) * ((-(2⁻¹ : ℝ) * H.1 x ![b k, b j, b r]) *
          H.1 x (Function.update ![b i, 0, b k] 1 (b r))) = _
      rw [hv, onbH_swap01 H (b j) (b k) (b r), onbH_swap12 H (b i) (b k) (b r)]; ring
    have hc1 : onbCovH H x b E_sec k k i j =
        mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) -
          ∑ r : ι, γ k k r * H.1 x ![b r, b i, b j] -
          ∑ r : ι, γ k i r * H.1 x ![b k, b r, b j] -
          ∑ r : ι, γ k j r * H.1 x ![b k, b i, b r] := rfl
    have hswap_j : ∑ r : ι, γ k j r * H.1 x ![b k, b r, b i] =
        -∑ r : ι, γ k j r * H.1 x ![b k, b i, b r] := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [onbH_swap12 H (b k) (b i) (b r)]; ring
    rw [hd1, hd1b, hd1c, hAA1, hAA2, hswap_j, hc1]
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← cov.ricciTensor_eq_sum_inner x b (b i) (b j)]

private lemma nsRicciContraction_eq_onb [T2Space M] {ι : Type*} [Fintype ι]
    (B : SmoothForm I M ℝ 2) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (hE_at : ∀ i, E_sec i x = b i)
    (hE_cd : ∀ i, ContMDiff I I.tangent ∞ (T% (E_sec i))) :
    let H := mextDerivₗ I 2 B
    nsRicciContraction B x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        (4⁻¹ : ℝ) * ∑ i : ι, ∑ k : ι, ∑ r : ι,
          H.1 x ![b i, b k, b r] * H.1 x ![b i, b k, b r] -
        (2⁻¹ : ℝ) * ∑ k : ι, ∑ i : ι, ∑ j : ι,
          B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j := by
  intro H
  classical
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let cov := CovariantDerivative.leviCivitaConnection I M
  let covH := hTwistedConnection g H
  rw [nsRicciContraction_def]
  dsimp only
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm_tr (i : ι) :
      inner ℝ (b i)
        (((g x).toBilinForm.metricOp (g.nondegenerate x)
            ((g x).toBilinForm - B.bilinFormAt x))
          (((g x).toBilinForm.metricOp (g.nondegenerate x) (covH.ricciTensor x)) (b i))) =
        covH.ricciTensor x (b i) (b i) +
          ∑ j : ι, B.1 x ![b i, b j] * covH.ricciTensor x (b i) (b j) := by
    let L1 :=
      (g x).toBilinForm.metricOp (g.nondegenerate x) ((g x).toBilinForm - B.bilinFormAt x)
    let L2 := (g x).toBilinForm.metricOp (g.nondegenerate x) (covH.ricciTensor x)
    have hL2 : L2 (b i) = ∑ j : ι, covH.ricciTensor x (b i) (b j) • b j := by
      conv_lhs => rw [← b.sum_repr' (L2 (b i))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hg_op : inner ℝ (L2 (b i)) (b j) = covH.ricciTensor x (b i) (b j) := by
        rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I) (M := M) x]
        exact (g x).toBilinForm.apply_metricOp_apply (g.nondegenerate x) (covH.ricciTensor x)
          (b i) (b j)
      rw [real_inner_comm, hg_op]
    have hL1 (j : ι) :
        inner ℝ (b i) (L1 (b j)) = (if j = i then (1 : ℝ) else 0) + B.1 x ![b i, b j] := by
      have hg_op : inner ℝ (L1 (b j)) (b i) =
          ((g x).toBilinForm - B.bilinFormAt x) (b j) (b i) := by
        rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I) (M := M) x]
        exact (g x).toBilinForm.apply_metricOp_apply (g.nondegenerate x)
          ((g x).toBilinForm - B.bilinFormAt x) (b j) (b i)
      rw [real_inner_comm, hg_op, LinearMap.BilinForm.sub_apply]
      have hgb : (g x).toBilinForm (b j) (b i) = inner ℝ (b j) (b i) :=
        ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I) (M := M) x (b j) (b i)
      have hBval : B.bilinFormAt x (b j) (b i) = B.1 x ![b j, b i] := by
        rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
      rw [hgb, hBval]
      have hb_inner : inner ℝ (b j) (b i) = if j = i then (1 : ℝ) else 0 := by
        by_cases hji : j = i
        · subst hji; simp [b.orthonormal.1]
        · simp [hji, b.orthonormal.2 hji]
      have hBswap : B.1 x ![b j, b i] = -B.1 x ![b i, b j] := by
        have h := (B.1 x).map_swap ![b i, b j] Fin.zero_ne_one
        rwa [show ![b i, b j] ∘ Equiv.swap (0 : Fin 2) 1 = ![b j, b i] by
          ext p; fin_cases p <;> rfl] at h
      rw [hb_inner, hBswap]; ring
    rw [show (((g x).toBilinForm.metricOp (g.nondegenerate x)
        ((g x).toBilinForm - B.bilinFormAt x)) (L2 (b i))) = L1 (L2 (b i)) from rfl]
    rw [hL2, map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right, hL1, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have htr :
      (∑ i : ι, inner ℝ (b i)
        (((g x).toBilinForm.metricOp (g.nondegenerate x)
            ((g x).toBilinForm - B.bilinFormAt x)).comp
          ((g x).toBilinForm.metricOp (g.nondegenerate x) (covH.ricciTensor x)) (b i))) =
        ∑ i : ι, (covH.ricciTensor x (b i) (b i) +
          ∑ j : ι, B.1 x ![b i, b j] * covH.ricciTensor x (b i) (b j)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm_tr i
  have hric (i j : ι) := ricci_hTwistedConnection_onb B x b E_sec hE_at hE_cd i j
  dsimp only at hric
  rw [htr]
  dsimp only [g, covH, H]
  simp_rw [hric, Finset.sum_add_distrib]
  have hdiag0 (k i : ι) : onbCovH H x b E_sec k k i i = 0 := by
    have hfn0 : (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec i y]) = 0 := funext fun y ↦
      (H.1 y).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    have hd0 :
        mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec i y]) x (b k) = 0 := by
      rw [hfn0]; simp
    have h10 (r : ι) : H.1 x ![b r, b i, b i] = 0 :=
      (H.1 x).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    have h21 (r : ι) : H.1 x ![b k, b r, b i] = -H.1 x ![b k, b i, b r] :=
      onbH_swap12 H (b k) (b i) (b r)
    simp only [onbCovH, hd0, h10, mul_zero, Finset.sum_const_zero, sub_zero, h21, mul_neg,
      Finset.sum_neg_distrib]
    ring
  have hB_skew (i j : ι) : B.1 x ![b j, b i] = -B.1 x ![b i, b j] := by
    have h := (B.1 x).map_swap ![b i, b j] Fin.zero_ne_one
    rwa [show ![b i, b j] ∘ Equiv.swap (0 : Fin 2) 1 = ![b j, b i] by
      ext p; fin_cases p <;> rfl] at h
  have hB_symm_kill (S : ι → ι → ℝ) (hS : ∀ i j, S j i = S i j) :
      (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] * S i j) = 0 := by
    have hneg : (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] * S i j) =
        -∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] * S i j := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hB_skew i j, hS i j]; ring
    linarith
  have hric_symm : ∀ i j : ι, cov.ricciTensor x (b j) (b i) = cov.ricciTensor x (b i) (b j) :=
    fun i j ↦
      (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
        I M).ricciTensor_comm x (b j) (b i)
  have hH2_symm (i j : ι) :
      (∑ k : ι, ∑ r : ι, H.1 x ![b j, b k, b r] * H.1 x ![b i, b k, b r]) =
        ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r] :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hscal : (∑ i : ι, cov.ricciTensor x (b i) (b i)) = cov.scalarCurvature x :=
    (cov.scalarCurvature_eq_sum x b).symm
  have hdiag_part :
      (∑ i : ι, (cov.ricciTensor x (b i) (b i) -
          (4⁻¹ : ℝ) * ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b i, b k, b r] -
          (2⁻¹ : ℝ) * ∑ k : ι, onbCovH H x b E_sec k k i i)) =
        cov.scalarCurvature x -
          (4⁻¹ : ℝ) * ∑ i : ι, ∑ k : ι, ∑ r : ι,
            H.1 x ![b i, b k, b r] * H.1 x ![b i, b k, b r] := by
    simp_rw [hdiag0, Finset.sum_const_zero, mul_zero, sub_zero, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hscal]
  have hskew_part :
      (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] *
          (cov.ricciTensor x (b i) (b j) -
            (4⁻¹ : ℝ) * ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r] -
            (2⁻¹ : ℝ) * ∑ k : ι, onbCovH H x b E_sec k k i j)) =
        -(2⁻¹ : ℝ) * ∑ k : ι, ∑ i : ι, ∑ j : ι,
          B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j := by
    have hexp (i j : ι) :
        B.1 x ![b i, b j] *
          (cov.ricciTensor x (b i) (b j) -
            (4⁻¹ : ℝ) * ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r] -
            (2⁻¹ : ℝ) * ∑ k : ι, onbCovH H x b E_sec k k i j) =
          B.1 x ![b i, b j] * cov.ricciTensor x (b i) (b j) -
          (4⁻¹ : ℝ) * (B.1 x ![b i, b j] *
            ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r]) -
          (2⁻¹ : ℝ) * (B.1 x ![b i, b j] * ∑ k : ι, onbCovH H x b E_sec k k i j) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hB_symm_kill (fun i j ↦ cov.ricciTensor x (b i) (b j)) hric_symm,
      hB_symm_kill (fun i j ↦ ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b j, b k, b r])
        hH2_symm]
    have hcomm : (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] * ∑ k : ι, onbCovH H x b E_sec k k i j) =
        ∑ k : ι, ∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j := by
      simp_rw [Finset.mul_sum]
      have h1 :
          (∑ i : ι, ∑ j : ι, ∑ k : ι, B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j) =
            ∑ i : ι, ∑ k : ι, ∑ j : ι, B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
    rw [hcomm]; ring
  rw [hdiag_part, hskew_part]; ring

private lemma divergence_nsFluxVectorField_eq_onb {ι : Type*} [Fintype ι]
    [LinearOrder ι] (hcard : Fintype.card ι = Module.finrank ℝ E)
    (B : SmoothForm I M ℝ 2) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (hE_at : ∀ i, E_sec i x = b i)
    (hE_cd : ∀ i, ContMDiff I I.tangent ∞ (T% (E_sec i))) :
    let H := mextDerivₗ I 2 B
    divergence I (nsFluxVectorField B) x =
      (2⁻¹ : ℝ) * ∑ k : ι, ∑ i : ι, ∑ j : ι,
        (onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j] +
          B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j) := by
  classical
  intro H
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hE_md (a : ι) (y : M) : MDiffAt (T% (E_sec a)) y := (hE_cd a y).mdifferentiableAt (by simp)
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let cov := CovariantDerivative.leviCivitaConnection I M
  let cov' := g.leviCivitaConnection
  have hLC_eq : ∀ (Y : Π y : M, TangentSpace I y) (y : M) (v : TangentSpace I y),
      MDiffAt (T% Y) y → cov' Y y v = cov Y y v := fun Y y v hY ↦
    g.isLeviCivitaConnection_leviCivitaConnection.uniqueness
      (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
        I M) hY v
  have hmetric_inner : ∀ {Y Z : Π y : M, TangentSpace I y},
      MDiffAt (T% Y) x → MDiffAt (T% Z) x → ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x v =
        inner ℝ (cov' Y x v) (Z x) + inner ℝ (Y x) (cov' Z x v) := fun hY hZ v ↦ by
    have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ v
    simpa only [g, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using hmc
  let γ := onbGamma x b E_sec
  have hcov'_expand (a c : ι) : cov' (E_sec c) x (b a) = ∑ r : ι, γ a c r • b r :=
    onb_leviCivita_expand x b E_sec a c
  rw [divergence_eq_sum_inner I (nsFluxVectorField B) x b]
  let V := nsFluxVectorField B
  have hV_cd : ContMDiff I I.tangent ∞ (T% V) := contMDiff_nsFluxVectorField B
  have hV_md : MDiffAt (T% V) x := (hV_cd x).mdifferentiableAt (by simp)
  let Gram : M → Matrix ι ι ℝ := fun y ↦ Matrix.of fun i j ↦ inner ℝ (E_sec i y) (E_sec j y)
  have hGram_cd (i j : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Gram y i j) :=
    contMDiff_inner_bundle (hE_cd i) (hE_cd j)
  have hGram_x : Gram x = 1 := by
    ext i j; simp only [Gram, Matrix.of_apply, hE_at, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1]
    · simp [hij, b.orthonormal.2 hij]
  have hunit : ∀ (u : ℤˣ) (r : ℝ), u • r = ((u : ℤ) : ℝ) * r := fun u r ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hdet_cd_gen : ∀ (H' : M → Matrix ι ι ℝ),
      (∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ H' y i j) x) →
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (H' y).det) x := fun H' hH' ↦ by
    have hrew : (fun y ↦ (H' y).det) =
        fun y ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, H' y (σ i) i := by
      ext y; simp [Matrix.det_apply, hunit]
    rw [hrew]
    exact ContMDiffAt.sum fun σ _ ↦ contMDiffAt_const.mul (ContMDiffAt.prod fun i _ ↦ hH' (σ i) i)
  have hdet_cd : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (Gram y).det) x :=
    hdet_cd_gen Gram fun i j ↦ hGram_cd i j x
  have hunit_ev : ∀ᶠ y in 𝓝 x, IsUnit (Gram y).det :=
    (hdet_cd.continuousAt.eventually_ne
      (by rw [hGram_x, Matrix.det_one]; exact one_ne_zero)).mono
      fun _ h ↦ h.isUnit
  have hinv_cd (i j : ι) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (Gram y)⁻¹ i j) x := by
    have heq : (fun y ↦ (Gram y)⁻¹ i j) = fun y ↦ ((Gram y).det)⁻¹ * (Gram y).adjugate i j :=
      funext fun y ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [heq]
    have hadj : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (Gram y).adjugate i j) x := by
      have hrew : (fun y ↦ (Gram y).adjugate i j) =
          fun y ↦ ((Gram y).updateRow j (Pi.single i 1)).det := by
        ext y; exact Matrix.adjugate_apply (Gram y) i j
      rw [hrew]
      refine hdet_cd_gen _ fun μ ν ↦ ?_
      by_cases hμ : μ = j
      · subst hμ; simp [Matrix.updateRow_self, contMDiffAt_const]
      · simp [Matrix.updateRow_ne hμ, hGram_cd μ ν x]
    exact (hdet_cd.inv₀ (by rw [hGram_x, Matrix.det_one]; exact one_ne_zero)).mul hadj
  have hVE_ev (k : ι) :
      (fun y ↦ inner ℝ (V y) (E_sec k y)) =ᶠ[𝓝 x]
        fun y ↦ (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, ∑ s : ι, ∑ t : ι,
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y] := by
    filter_upwards [hunit_ev] with y hy
    have hli : LinearIndependent ℝ (fun i : ι ↦ E_sec i y) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcol : ∀ j : ι, (∑ p : ι, (Gram y) j p * c p) = 0 := fun j ↦ by
        have h0 := congrArg (inner ℝ (E_sec j y)) hc
        simpa [inner_sum, real_inner_smul_right, Gram, mul_comm] using h0
      have hmv : (Gram y) *ᵥ c = 0 := funext hcol
      have h0 := congrArg ((Gram y)⁻¹ *ᵥ ·) hmv
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hy, one_mulVec, mulVec_zero] at h0
      exact congrFun h0 i
    have hcard_y : Fintype.card ι = Module.finrank ℝ (TangentSpace I y) := hcard
    let By := basisOfLinearIndependentOfCardEqFinrank' (fun i : ι ↦ E_sec i y) hli hcard_y
    have hBy_coe (i : ι) : By i = E_sec i y := by
      simp [By]
    have hdual (i : ι) :
        LinearMap.BilinForm.dualBasis (innerₗ (TangentSpace I y)) nondegenerate_inner By i =
          ∑ s : ι, (Gram y)⁻¹ i s • E_sec s y := by
      refine InnerProductSpace.ext_inner_right_basis By fun r ↦ ?_
      rw [Module.Basis.inner_dualBasis_left, By.repr_self_apply]
      simp only [sum_inner, real_inner_smul_left, hBy_coe]
      have hprod := congrFun (congrFun (Matrix.nonsing_inv_mul (Gram y) hy) i) r
      simpa [Matrix.mul_apply, Gram, Matrix.one_apply, eq_comm] using hprod.symm
    rw [inner_nsFluxVectorField, nsFluxOneForm_apply,
      alternatingFormInner_two_eq_half_sum_basis By]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hBy_coe i, hBy_coe j, ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    have hv : Matrix.vecCons (E_sec k y)
        ![LinearMap.BilinForm.dualBasis (innerₗ (TangentSpace I y)) nondegenerate_inner By i,
          LinearMap.BilinForm.dualBasis (innerₗ (TangentSpace I y)) nondegenerate_inner By j] =
        ![E_sec k y, ∑ s : ι, (Gram y)⁻¹ i s • E_sec s y,
          ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] := by
      rw [hdual i, hdual j]
    rw [hv]
    have hs1 : H.1 y ![E_sec k y, ∑ s : ι, (Gram y)⁻¹ i s • E_sec s y,
        ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] =
        ∑ s : ι, (Gram y)⁻¹ i s *
          H.1 y ![E_sec k y, E_sec s y, ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] := by
      have hup : ![E_sec k y, ∑ s : ι, (Gram y)⁻¹ i s • E_sec s y,
          ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] =
          Function.update ![E_sec k y, 0, ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] 1
            (∑ s : ι, (Gram y)⁻¹ i s • E_sec s y) := by
        ext p; fin_cases p <;> simp
      rw [hup]
      change (H.1 y).toAlternatingMap _ = _
      rw [AlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
      have hv1 : Function.update ![E_sec k y, 0, ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] 1
          (E_sec s y) = ![E_sec k y, E_sec s y, ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] := by
        ext p; fin_cases p <;> rfl
      exact congrArg ((Gram y)⁻¹ i s * H.1 y ·) hv1
    have hs2 (s : ι) : H.1 y ![E_sec k y, E_sec s y, ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] =
        ∑ t : ι, (Gram y)⁻¹ j t * H.1 y ![E_sec k y, E_sec s y, E_sec t y] := by
      have hup : ![E_sec k y, E_sec s y, ∑ t : ι, (Gram y)⁻¹ j t • E_sec t y] =
          Function.update ![E_sec k y, E_sec s y, 0] 2
            (∑ t : ι, (Gram y)⁻¹ j t • E_sec t y) := by
        ext p; fin_cases p <;> simp
      rw [hup]
      change (H.1 y).toAlternatingMap _ = _
      rw [AlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
      have hv2 : Function.update ![E_sec k y, E_sec s y, 0] 2 (E_sec t y) =
          ![E_sec k y, E_sec s y, E_sec t y] := by
        ext p; fin_cases p <;> rfl
      exact congrArg ((Gram y)⁻¹ j t * H.1 y ·) hv2
    rw [hs1]
    simp_rw [hs2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hGram_deriv (k' a c : ι) :
      mvfderiv I (fun y ↦ Gram y a c) x (b k') = γ k' a c + γ k' c a := by
    have hm := hmetric_inner (hE_md a x) (hE_md c x) (b k')
    rw [hE_at a, hE_at c] at hm
    have hcomm : inner ℝ (b a) (cov' (E_sec c) x (b k')) =
        inner ℝ (cov' (E_sec c) x (b k')) (b a) := real_inner_comm _ _
    rw [hcomm] at hm
    exact hm
  have hGramInv_deriv (k' a c : ι) :
      mvfderiv I (fun y ↦ (Gram y)⁻¹ a c) x (b k') = -(γ k' a c + γ k' c a) := by
    rw [mvfderiv_inv_matrix_at_one (fun i j ↦ hGram_cd i j x) hGram_x (b k') a c,
      hGram_deriv]
  have hB_md (i j : ι) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x := by
    have heq : (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) =
        fun y ↦ B.1 y (fun r ↦ ![E_sec i, E_sec j] r y) :=
      funext fun y ↦ congrArg (B.1 y) (by ext r; fin_cases r <;> rfl)
    rw [heq]
    exact B.mdifferentiableAt_apply_vectorField (V := ![E_sec i, E_sec j])
      (fun r ↦ by fin_cases r; exacts [hE_md i x, hE_md j x])
  have hH_md (p q r : ι) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ H.1 y ![E_sec p y, E_sec q y, E_sec r y]) x := by
    have heq : (fun y ↦ H.1 y ![E_sec p y, E_sec q y, E_sec r y]) =
        fun y ↦ H.1 y (fun s ↦ ![E_sec p, E_sec q, E_sec r] s y) :=
      funext fun y ↦ congrArg (H.1 y) (by ext s; fin_cases s <;> rfl)
    rw [heq]
    exact H.mdifferentiableAt_apply_vectorField (V := ![E_sec p, E_sec q, E_sec r])
      (fun s ↦ by fin_cases s; exacts [hE_md p x, hE_md q x, hE_md r x])
  have hGinv_md (i j : ι) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (Gram y)⁻¹ i j) x :=
    (hinv_cd i j).mdifferentiableAt (by simp)
  have hdiff_sum (s : Finset ι) (F : ι → M → ℝ)
      (hF : ∀ p ∈ s, MDifferentiableAt I 𝓘(ℝ) (F p) x) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ p ∈ s, F p y) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [mdifferentiableAt_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun p hp ↦ hF p (Finset.mem_insert_of_mem hp))
  have hterm_div (k : ι) :
      inner ℝ (cov V x (b k)) (b k) =
        (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι,
          (onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j] +
            B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j) := by
    rw [← hLC_eq V x (b k) hV_md]
    have hm := hmetric_inner hV_md (hE_md k x) (b k)
    rw [hE_at k] at hm
    have hderiv_VE : mvfderiv I (fun y ↦ inner ℝ (V y) (E_sec k y)) x (b k) =
        (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, ∑ s : ι, ∑ t : ι,
          mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s *
            (Gram y)⁻¹ j t * H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (b k) := by
      rw [(hVE_ev k).mvfderiv_eq]
      have hdiff4 (i j s t : ι) :
          MDifferentiableAt I 𝓘(ℝ) (fun y ↦ B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s *
            (Gram y)⁻¹ j t * H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x :=
        (((hB_md i j).mul (hGinv_md i s)).mul (hGinv_md j t)).mul (hH_md k s t)
      have heq : (fun y ↦ (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, ∑ s : ι, ∑ t : ι,
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y]) =
          (2⁻¹ : ℝ) • (fun y ↦ ∑ i : ι, ∑ j : ι, ∑ s : ι, ∑ t : ι,
            B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
              H.1 y ![E_sec k y, E_sec s y, E_sec t y]) := funext fun _ ↦ rfl
      have hsmul := congrArg (· (b k)) (mvfderiv_const_smul_field
        (fun y ↦ ∑ i : ι, ∑ j : ι, ∑ s : ι, ∑ t : ι,
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (2⁻¹ : ℝ))
      rw [heq, hsmul]
      simp only [smul_apply, smul_eq_mul]
      congr 1
      rw [mvfderiv_fun_sum (u := Finset.univ) (f := fun i y ↦ ∑ j : ι, ∑ s : ι, ∑ t : ι,
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y])
        (fun i _ ↦ hdiff_sum Finset.univ _ fun j _ ↦
          hdiff_sum Finset.univ _ fun s _ ↦ hdiff_sum Finset.univ _ fun t _ ↦ hdiff4 i j s t),
        sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mvfderiv_fun_sum (u := Finset.univ) (f := fun j y ↦ ∑ s : ι, ∑ t : ι,
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y])
        (fun j _ ↦ hdiff_sum Finset.univ _ fun s _ ↦
          hdiff_sum Finset.univ _ fun t _ ↦ hdiff4 i j s t),
        sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mvfderiv_fun_sum (u := Finset.univ) (f := fun s y ↦ ∑ t : ι,
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y])
        (fun s _ ↦ hdiff_sum Finset.univ _ fun t _ ↦ hdiff4 i j s t),
        sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mvfderiv_fun_sum (u := Finset.univ) (f := fun t y ↦
          B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s * (Gram y)⁻¹ j t *
            H.1 y ![E_sec k y, E_sec s y, E_sec t y])
        (fun t _ ↦ hdiff4 i j s t),
        sum_apply]
    have hprod4 (i j s t : ι) :
        mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y] * (Gram y)⁻¹ i s *
          (Gram y)⁻¹ j t * H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (b k) =
          mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            ((1 : Matrix ι ι ℝ) i s * (1 : Matrix ι ι ℝ) j t * H.1 x ![b k, b s, b t]) +
          B.1 x ![b i, b j] * mvfderiv I (fun y ↦ (Gram y)⁻¹ i s) x (b k) *
            (1 : Matrix ι ι ℝ) j t * H.1 x ![b k, b s, b t] +
          B.1 x ![b i, b j] * (1 : Matrix ι ι ℝ) i s *
            mvfderiv I (fun y ↦ (Gram y)⁻¹ j t) x (b k) * H.1 x ![b k, b s, b t] +
          B.1 x ![b i, b j] * (1 : Matrix ι ι ℝ) i s * (1 : Matrix ι ι ℝ) j t *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (b k) := by
      let fB : M → ℝ := fun y ↦ B.1 y ![E_sec i y, E_sec j y]
      let fG1 : M → ℝ := fun y ↦ (Gram y)⁻¹ i s
      let fG2 : M → ℝ := fun y ↦ (Gram y)⁻¹ j t
      let fH : M → ℝ := fun y ↦ H.1 y ![E_sec k y, E_sec s y, E_sec t y]
      have hm1 := mvfderiv_mul (I := I) (f := (fB * fG1) * fG2) (g := fH) (x := x)
        (((hB_md i j).mul (hGinv_md i s)).mul (hGinv_md j t)) (hH_md k s t)
      have hm2 := mvfderiv_mul (I := I) (f := fB * fG1) (g := fG2) (x := x)
        ((hB_md i j).mul (hGinv_md i s)) (hGinv_md j t)
      have hm3 := mvfderiv_mul (I := I) (f := fB) (g := fG1) (x := x)
        (hB_md i j) (hGinv_md i s)
      have h1 := congrArg (· (b k)) hm1
      have h2 := congrArg (· (b k)) hm2
      have h3 := congrArg (· (b k)) hm3
      simp only [add_apply, smul_apply, smul_eq_mul] at h1 h2 h3
      change mvfderiv I (((fB * fG1) * fG2) * fH) x (b k) = _
      rw [h1, h2, h3]
      dsimp only [fB, fG1, fG2, fH]
      simp only [Pi.mul_apply, hGram_x, inv_one, hE_at k, hE_at i, hE_at j, hE_at s, hE_at t]
      ring
    have hVx_br (r : ι) : inner ℝ (V x) (b r) =
        (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] * H.1 x ![b r, b i, b j] := by
      rw [inner_nsFluxVectorField, nsFluxOneForm_apply,
        alternatingFormInner_two_eq_half_sum_onb b]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : Matrix.vecCons (b r) ![b i, b j] = ![b r, b i, b j] := by
        ext p; fin_cases p <;> rfl
      simp [H, ContinuousAlternatingMap.curryLeftTopological_apply_apply, hv]
    have hVcov : inner ℝ (V x) (cov' (E_sec k) x (b k)) =
        (2⁻¹ : ℝ) * ∑ r : ι, ∑ i : ι, ∑ j : ι,
          γ k k r * B.1 x ![b i, b j] * H.1 x ![b r, b i, b j] := by
      rw [hcov'_expand k k, inner_sum]
      simp_rw [real_inner_smul_right, hVx_br, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hprod4, hGramInv_deriv, Matrix.one_apply] at hderiv_VE
    have hst_term (i j : ι) :
        (∑ s : ι, ∑ t : ι,
          (mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            ((if i = s then (1 : ℝ) else 0) * (if j = t then (1 : ℝ) else 0) *
              H.1 x ![b k, b s, b t]) +
          B.1 x ![b i, b j] * -(γ k i s + γ k s i) *
            (if j = t then (1 : ℝ) else 0) * H.1 x ![b k, b s, b t] +
          B.1 x ![b i, b j] * (if i = s then (1 : ℝ) else 0) *
            -(γ k j t + γ k t j) * H.1 x ![b k, b s, b t] +
          B.1 x ![b i, b j] * (if i = s then (1 : ℝ) else 0) *
            (if j = t then (1 : ℝ) else 0) *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (b k))) =
          mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) * H.1 x ![b k, b i, b j] +
          B.1 x ![b i, b j] *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) -
          (∑ r : ι, γ k i r * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j] +
            ∑ r : ι, γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) -
          (∑ r : ι, γ k j r * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r] +
            ∑ r : ι, γ k r j * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r]) := by
      simp_rw [Finset.sum_add_distrib]
      have hs1 : (∑ s : ι, ∑ t : ι,
          mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            ((if i = s then (1 : ℝ) else 0) * (if j = t then (1 : ℝ) else 0) *
              H.1 x ![b k, b s, b t])) =
          mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            H.1 x ![b k, b i, b j] := by
        have h1 (s : ι) : (∑ t : ι,
            mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
              ((if i = s then (1 : ℝ) else 0) * (if j = t then (1 : ℝ) else 0) *
                H.1 x ![b k, b s, b t])) =
            if i = s then
              mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
                H.1 x ![b k, b i, b j]
            else 0 := by
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, one_mul, zero_mul, mul_zero, ite_mul, mul_ite,
              Finset.sum_ite_eq, Finset.mem_univ]
          · simp only [his, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hs2 : (∑ s : ι, ∑ t : ι,
          B.1 x ![b i, b j] * -(γ k i s + γ k s i) *
            (if j = t then (1 : ℝ) else 0) * H.1 x ![b k, b s, b t]) =
          -(∑ r : ι, γ k i r * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j] +
            ∑ r : ι, γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) := by
        have h2 (s : ι) : (∑ t : ι,
            B.1 x ![b i, b j] * -(γ k i s + γ k s i) *
              (if j = t then (1 : ℝ) else 0) * H.1 x ![b k, b s, b t]) =
            -(γ k i s * B.1 x ![b i, b j] * H.1 x ![b k, b s, b j] +
              γ k s i * B.1 x ![b i, b j] * H.1 x ![b k, b s, b j]) := by
          simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
        rw [Finset.sum_congr rfl fun s _ ↦ h2 s, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      have hs3 : (∑ s : ι, ∑ t : ι,
          B.1 x ![b i, b j] * (if i = s then (1 : ℝ) else 0) *
            -(γ k j t + γ k t j) * H.1 x ![b k, b s, b t]) =
          -(∑ r : ι, γ k j r * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r] +
            ∑ r : ι, γ k r j * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r]) := by
        have h3 (s : ι) : (∑ t : ι,
            B.1 x ![b i, b j] * (if i = s then (1 : ℝ) else 0) *
              -(γ k j t + γ k t j) * H.1 x ![b k, b s, b t]) =
            if i = s then ∑ t : ι,
              B.1 x ![b i, b j] * -(γ k j t + γ k t j) * H.1 x ![b k, b i, b t] else 0 := by
          by_cases his : i = s
          · subst his; simp only [↓reduceIte, mul_one]
          · simp only [his, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
        simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hs4 : (∑ s : ι, ∑ t : ι,
          B.1 x ![b i, b j] * (if i = s then (1 : ℝ) else 0) *
            (if j = t then (1 : ℝ) else 0) *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (b k)) =
          B.1 x ![b i, b j] *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) := by
        have h4 (s : ι) : (∑ t : ι,
            B.1 x ![b i, b j] * (if i = s then (1 : ℝ) else 0) *
              (if j = t then (1 : ℝ) else 0) *
              mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec s y, E_sec t y]) x (b k)) =
            if i = s then B.1 x ![b i, b j] *
              mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) else 0 := by
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, mul_one, mul_ite, ite_mul, zero_mul, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ]
          · simp only [his, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
        simp only [h4, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hs1, hs2, hs3, hs4]; ring
    simp_rw [hst_term] at hderiv_VE
    have hswap_bi :
        (∑ i : ι, ∑ j : ι, ∑ r : ι, γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) =
          ∑ i : ι, ∑ j : ι, ∑ r : ι, γ k i r * B.1 x ![b r, b j] * H.1 x ![b k, b i, b j] := by
      rw [Finset.sum_comm]
      have h1 :
          (∑ j : ι, ∑ i : ι, ∑ r : ι, γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) =
            ∑ j : ι, ∑ r : ι, ∑ i : ι,
              γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j] :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
    have hswap_bj :
        (∑ i : ι, ∑ j : ι, ∑ r : ι, γ k r j * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r]) =
          ∑ i : ι, ∑ j : ι, ∑ r : ι, γ k j r * B.1 x ![b i, b r] * H.1 x ![b k, b i, b j] :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hswap_v :
        (∑ r : ι, ∑ i : ι, ∑ j : ι, γ k k r * B.1 x ![b i, b j] * H.1 x ![b r, b i, b j]) =
          ∑ i : ι, ∑ j : ι, ∑ r : ι, γ k k r * B.1 x ![b i, b j] * H.1 x ![b r, b i, b j] := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hinner_eq : inner ℝ (cov' V x (b k)) (b k) =
        mvfderiv I (fun y ↦ inner ℝ (V y) (E_sec k y)) x (b k) -
          inner ℝ (V x) (cov' (E_sec k) x (b k)) := by linarith
    rw [hinner_eq, hderiv_VE, hVcov, hswap_v]
    have hsub_sum :
        (∑ i : ι, ∑ j : ι, (mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            H.1 x ![b k, b i, b j] +
          B.1 x ![b i, b j] *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k) -
          (∑ r : ι, γ k i r * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j] +
            ∑ r : ι, γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) -
          (∑ r : ι, γ k j r * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r] +
            ∑ r : ι, γ k r j * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r]))) =
          (∑ i : ι, ∑ j : ι, mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            H.1 x ![b k, b i, b j]) +
          (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k)) -
          ((∑ i : ι, ∑ j : ι, ∑ r : ι, γ k i r * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) +
            (∑ i : ι, ∑ j : ι, ∑ r : ι, γ k r i * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j])) -
          ((∑ i : ι, ∑ j : ι, ∑ r : ι, γ k j r * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r]) +
            (∑ i : ι, ∑ j : ι, ∑ r : ι,
              γ k r j * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r])) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsub_sum, hswap_bi, hswap_bj]
    have hrhs :
        (∑ i : ι, ∑ j : ι, (onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j] +
            B.1 x ![b i, b j] * onbCovH H x b E_sec k k i j)) =
          (∑ i : ι, ∑ j : ι, mvfderiv I (fun y ↦ B.1 y ![E_sec i y, E_sec j y]) x (b k) *
            H.1 x ![b k, b i, b j]) +
          (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] *
            mvfderiv I (fun y ↦ H.1 y ![E_sec k y, E_sec i y, E_sec j y]) x (b k)) -
          ((∑ i : ι, ∑ j : ι, ∑ r : ι, γ k i r * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j]) +
            (∑ i : ι, ∑ j : ι, ∑ r : ι, γ k i r * B.1 x ![b r, b j] * H.1 x ![b k, b i, b j])) -
          ((∑ i : ι, ∑ j : ι, ∑ r : ι, γ k j r * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r]) +
            (∑ i : ι, ∑ j : ι, ∑ r : ι, γ k j r * B.1 x ![b i, b r] * H.1 x ![b k, b i, b j])) -
          (∑ i : ι, ∑ j : ι, ∑ r : ι, γ k k r * B.1 x ![b i, b j] * H.1 x ![b r, b i, b j]) := by
      have hm1 : (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] *
            ∑ r : ι, γ k k r * H.1 x ![b r, b i, b j]) =
          ∑ i : ι, ∑ j : ι, ∑ r : ι, γ k k r * B.1 x ![b i, b j] * H.1 x ![b r, b i, b j] :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hm2 : (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] *
            ∑ r : ι, γ k i r * H.1 x ![b k, b r, b j]) =
          ∑ i : ι, ∑ j : ι, ∑ r : ι, γ k i r * B.1 x ![b i, b j] * H.1 x ![b k, b r, b j] :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hm3 : (∑ i : ι, ∑ j : ι, B.1 x ![b i, b j] *
            ∑ r : ι, γ k j r * H.1 x ![b k, b i, b r]) =
          ∑ i : ι, ∑ j : ι, ∑ r : ι, γ k j r * B.1 x ![b i, b j] * H.1 x ![b k, b i, b r] :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      simp only [onbCovB, onbCovH, sub_mul, mul_sub, Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      rw [hm1, hm2, hm3]; ring
    rw [hrhs]; ring
  dsimp only [cov, V] at hterm_div
  simp_rw [hterm_div, ← Finset.mul_sum]

private lemma hFlux_eq_cyclic_onb {ι : Type*} [Fintype ι]
    (B : SmoothForm I M ℝ 2) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (E_sec : ι → Π y : M, TangentSpace I y) (hE_at : ∀ i, E_sec i x = b i)
    (hE_cd : ∀ i, ContMDiff I I.tangent ∞ (T% (E_sec i))) (k i j : ι) :
    (mextDerivₗ I 2 B).1 x ![b k, b i, b j] =
      onbCovB B x b E_sec k i j + onbCovB B x b E_sec i j k + onbCovB B x b E_sec j k i := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hE_md (a : ι) (y : M) : MDiffAt (T% (E_sec a)) y := (hE_cd a y).mdifferentiableAt (by simp)
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let cov' := g.leviCivitaConnection
  have hcov'_tors : cov'.torsion = 0 := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  let γ := onbGamma x b E_sec
  have hcov'_expand (a c : ι) : cov' (E_sec c) x (b a) = ∑ r : ι, γ a c r • b r :=
    onb_leviCivita_expand x b E_sec a c
  have hmext := SmoothForm.mextDeriv_apply_two (φ := B) (U := E_sec k) (V := E_sec i)
    (W := E_sec j) (x := x) (hE_md k x) (hE_md i x) (hE_md j x)
  have hH_val : (mextDerivₗ I 2 B).1 x ![b k, b i, b j] =
      mextDeriv B.1 x ![E_sec k x, E_sec i x, E_sec j x] := by
    rw [hE_at k, hE_at i, hE_at j, mextDerivₗ_apply]
  have hbr_eval (a c : ι) :
      mlieBracket I (E_sec a) (E_sec c) x = ∑ r : ι, (γ a c r - γ c a r) • b r := by
    have htor := cov'.torsion_apply (hE_md a x) (hE_md c x)
    rw [hcov'_tors] at htor
    simp only [Pi.zero_apply] at htor
    rw [hE_at a, hE_at c] at htor
    have hbr : mlieBracket I (E_sec a) (E_sec c) x =
        cov' (E_sec c) x (b a) - cov' (E_sec a) x (b c) := (sub_eq_zero.mp htor.symm).symm
    rw [hbr, hcov'_expand a c, hcov'_expand c a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
  have hB_br (a c e : ι) :
      B.1 x ![mlieBracket I (E_sec a) (E_sec c) x, b e] =
        ∑ r : ι, γ a c r * B.1 x ![b r, b e] - ∑ r : ι, γ c a r * B.1 x ![b r, b e] := by
    rw [hbr_eval a c]
    have hup : ![∑ r : ι, (γ a c r - γ c a r) • b r, b e] =
        Function.update ![0, b e] 0 (∑ r : ι, (γ a c r - γ c a r) • b r) := by
      ext p; fin_cases p <;> rfl
    rw [hup]
    change (B.1 x).toAlternatingMap (Function.update ![0, b e] 0
      (∑ r : ι, (γ a c r - γ c a r) • b r)) = _
    rw [AlternatingMap.map_update_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [AlternatingMap.map_update_smul, smul_eq_mul]
    have hv : Function.update ![0, b e] 0 (b r) = ![b r, b e] := by
      ext p; fin_cases p <;> rfl
    change (γ a c r - γ c a r) * B.1 x (Function.update ![0, b e] 0 (b r)) = _
    rw [hv]; ring
  have hB_skew_fn (a c : ι) :
      (fun y ↦ B.1 y ![E_sec a y, E_sec c y]) = fun y ↦ -B.1 y ![E_sec c y, E_sec a y] :=
    funext fun y ↦ by
      have h := (B.1 y).map_swap ![E_sec c y, E_sec a y] Fin.zero_ne_one
      rwa [show ![E_sec c y, E_sec a y] ∘ Equiv.swap (0 : Fin 2) 1 = ![E_sec a y, E_sec c y] by
        ext p; fin_cases p <;> rfl] at h
  have hB_skew_pt (a c : ι) : B.1 x ![b a, b c] = -B.1 x ![b c, b a] := by
    have h := (B.1 x).map_swap ![b c, b a] Fin.zero_ne_one
    rwa [show ![b c, b a] ∘ Equiv.swap (0 : Fin 2) 1 = ![b a, b c] by
      ext p; fin_cases p <;> rfl] at h
  have hd_kj :
      mvfderiv I (fun y ↦ B.1 y ![E_sec k y, E_sec j y]) x (b i) =
        -mvfderiv I (fun y ↦ B.1 y ![E_sec j y, E_sec k y]) x (b i) := by
    rw [hB_skew_fn k j]
    exact congrArg (· (b i))
      (mvfderiv_neg (I := I) (g := fun y ↦ B.1 y ![E_sec j y, E_sec k y]) (x := x))
  rw [hH_val, hmext, hE_at k, hE_at i, hE_at j, hB_br k i j, hB_br k j i, hB_br i j k, hd_kj]
  simp only [onbCovB, hB_skew_pt _ i, hB_skew_pt _ j, hB_skew_pt _ k, mul_neg,
    Finset.sum_neg_distrib]
  ring

private lemma continuous_alternatingFormInner_three (H : SmoothForm I M ℝ 3) :
    Continuous (fun x ↦ alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let bE := Module.finBasis ℝ E
  have hu_mem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hu_open : IsOpen e.baseSet := e.open_baseSet
  let v : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i y ↦
    if hy : y ∈ e.baseSet then e.orthonormalBasis bE ⟨y, hy⟩ i else 0
  have hv (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (v i y)) e.baseSet :=
    e.contMDiffOn_orthonormalBasis bE i
  have hH_cd (i j k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ H.1 y ![v i y, v j y, v k y]) e.baseSet := by
    have happ := (H.contMDiff.contMDiffOn (s := e.baseSet)).continuousAlternatingMap_bundle_apply
      (b := id) (v := ![v i, v j, v k]) fun r ↦ by fin_cases r; exacts [hv i, hv j, hv k]
    exact contMDiffOn_trivial_mk_iff.mp
      (happ.congr fun y _ ↦ congrArg (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y)
        (by congr 1; ext r; fin_cases r <;> rfl))
  have hscal : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ (6⁻¹ : ℝ) * ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          H.1 y ![v i y, v j y, v k y] * H.1 y ![v i y, v j y, v k y]) e.baseSet :=
    contMDiffOn_const.mul <| contMDiffOn_finsetSum fun i _ ↦
      contMDiffOn_finsetSum fun j _ ↦ contMDiffOn_finsetSum fun k _ ↦
        (hH_cd i j k).mul (hH_cd i j k)
  have hcm : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ alternatingFormInner (TangentSpace I y) 3 (H.1 y) (H.1 y)) e.baseSet := by
    refine hscal.congr fun y hy ↦ ?_
    have h6 :=
      six_mul_alternatingFormInner_three_eq_sum_sq (e.orthonormalBasis bE ⟨y, hy⟩) (H.1 y)
    have hvi (i : Fin (Module.finrank ℝ E)) : v i y = e.orthonormalBasis bE ⟨y, hy⟩ i := by
      simp [v, hy]
    simp_rw [hvi, ← sq]
    rw [← h6]
    ring
  exact hcm.continuousOn.continuousAt (hu_open.mem_nhds hu_mem)

section Pointwise

variable [T2Space M]

/-- **Pointwise NS-NS curvature-divergence identity** (Section 5.1, Eq. (5.1)):
on any smooth Hausdorff Riemannian manifold without orientation,
`nsRicciContraction B x + div(nsFluxVectorField B)(x) = R(g)(x) - 1/2 ‖dB_x‖²`
(`= R(g)(x) - 1/12 H_{ijk} H^{ijk}`). -/
theorem nsRicciContraction_add_divergence_eq (B : SmoothForm I M ℝ 2) (x : M) :
    let H := mextDerivₗ I 2 B
    nsRicciContraction B x + divergence I (nsFluxVectorField B) x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x) := by
  intro H
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let b : OrthonormalBasis ι ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hE_ex (i : ι) :=
    ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x (b i) Filter.univ_mem
  choose E_fn hE_fn using hE_ex
  let E_sec : ι → Π y : M, TangentSpace I y := fun i y ↦ E_fn i y
  have hE_at (i : ι) : E_sec i x = b i := (hE_fn i).1
  have hE_cd (i : ι) : ContMDiff I I.tangent ∞ (T% (E_sec i)) :=
    (E_fn i).contMDiff.of_le (by simp)
  have hcard : Fintype.card ι = Module.finrank ℝ E := by
    simp only [ι, Fintype.card_fin]; rfl
  have hcontr := nsRicciContraction_eq_onb B x b E_sec hE_at hE_cd
  have hdiv := divergence_nsFluxVectorField_eq_onb hcard B x b E_sec hE_at hE_cd
  have hH_cyc_eval := fun k i j ↦ hFlux_eq_cyclic_onb B x b E_sec hE_at hE_cd k i j
  have hsum_covB_H :
      (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j]) =
        (3⁻¹ : ℝ) * ∑ k : ι, ∑ i : ι, ∑ j : ι, (H.1 x ![b k, b i, b j]) ^ 2 := by
    have hcyc1 (k i j : ι) : H.1 x ![b i, b j, b k] = H.1 x ![b k, b i, b j] := by
      have h1 := onbH_swap12 H (b i) (b j) (b k)
      have h2 := onbH_swap01 H (b i) (b k) (b j)
      linarith
    have hcyc2 (k i j : ι) : H.1 x ![b j, b k, b i] = H.1 x ![b k, b i, b j] := by
      exact (hcyc1 j k i).symm
    have hs1 :
        (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec i j k * H.1 x ![b k, b i, b j]) =
          ∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j] := by
      have hr :
          (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec i j k * H.1 x ![b k, b i, b j]) =
            ∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec i j k * H.1 x ![b i, b j, b k] :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [hcyc1 k i j]
      rw [hr, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hs2 :
        (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec j k i * H.1 x ![b k, b i, b j]) =
          ∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j] := by
      have hr :
          (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec j k i * H.1 x ![b k, b i, b j]) =
            ∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec j k i * H.1 x ![b j, b k, b i] :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [hcyc2 k i j]
      rw [hr]
      have hr2 :
          (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec j k i * H.1 x ![b j, b k, b i]) =
            ∑ k : ι, ∑ j : ι, ∑ i : ι, onbCovB B x b E_sec j k i * H.1 x ![b j, b k, b i] :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hr2, Finset.sum_comm]
    have h3 : 3 * (∑ k : ι, ∑ i : ι, ∑ j : ι,
          onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j]) =
        ∑ k : ι, ∑ i : ι, ∑ j : ι, (H.1 x ![b k, b i, b j]) ^ 2 := by
      calc 3 * (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j])
          = (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec k i j * H.1 x ![b k, b i, b j]) +
              (∑ k : ι, ∑ i : ι, ∑ j : ι, onbCovB B x b E_sec i j k * H.1 x ![b k, b i, b j]) +
              (∑ k : ι, ∑ i : ι, ∑ j : ι,
                onbCovB B x b E_sec j k i * H.1 x ![b k, b i, b j]) := by
            rw [hs1, hs2]; ring
        _ = ∑ k : ι, ∑ i : ι, ∑ j : ι,
              (onbCovB B x b E_sec k i j + onbCovB B x b E_sec i j k +
                onbCovB B x b E_sec j k i) * H.1 x ![b k, b i, b j] := by
            simp_rw [← Finset.sum_add_distrib, add_mul]
        _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, (H.1 x ![b k, b i, b j]) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hH_cyc_eval k i j, sq]
    linarith
  have hsum_sq : (∑ i : ι, ∑ k : ι, ∑ r : ι, H.1 x ![b i, b k, b r] * H.1 x ![b i, b k, b r]) =
      ∑ k : ι, ∑ i : ι, ∑ j : ι, (H.1 x ![b k, b i, b j]) ^ 2 := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hsix := six_mul_alternatingFormInner_three_eq_sum_sq b (H.1 x)
  dsimp only at hcontr hdiv
  rw [hcontr, hdiv]
  simp_rw [Finset.sum_add_distrib]
  rw [hsum_covB_H, hsum_sq]
  linarith

/-- If `B` has compact support, then `nsRicciContraction B - (R(g) - 1/2 ‖dB‖²)` has compact
support and equals `-divergence I (nsFluxVectorField B)` everywhere. -/
theorem nsRicciContraction_sub_scalarCurvature_eq_neg_divergence (B : SmoothForm I M ℝ 2) (x : M) :
    let H := mextDerivₗ I 2 B
    nsRicciContraction B x -
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
          (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x)) =
      -divergence I (nsFluxVectorField B) x := by
  have h := nsRicciContraction_add_divergence_eq B x
  linarith

section GlobalIntegral

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Stokes/divergence formulation of the NS-NS action** (Eq. (5.1)): for any
compactly supported smooth 2-form `B` on a boundaryless Riemannian manifold, the difference
`nsRicciContraction B - (R(g) - 1/2 ‖dB‖²)` is integrable with zero integral against
`riemannianVolume I M`. -/
theorem integral_nsRicciContraction_sub_eq_zero (B : SmoothForm I M ℝ 2)
    (hc : HasCompactSupport (β := E [⋀^Fin 2]→L[ℝ] ℝ) B.1) :
    let H := mextDerivₗ I 2 B
    ∫ x, (nsRicciContraction B x -
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x)))
      ∂riemannianVolume I M = 0 := by
  intro H
  have hV_cd : ContMDiff I I.tangent 1 (T% (nsFluxVectorField B)) :=
    (contMDiff_nsFluxVectorField B).of_le (by simp)
  have hV_hc : HasCompactSupport (β := E) (nsFluxVectorField B) :=
    hasCompactSupport_nsFluxVectorField B hc
  have hrew : (fun x ↦ nsRicciContraction B x -
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x))) =
      fun x ↦ -divergence I (nsFluxVectorField B) x :=
    funext (nsRicciContraction_sub_scalarCurvature_eq_neg_divergence B)
  rw [hrew, MeasureTheory.integral_neg, integral_divergence_eq_zero hV_cd hV_hc, neg_zero]

/-- **Global NS-NS gravitational action identity** (Eq. (5.1)): on any closed
(compact boundaryless) smooth Riemannian manifold `M`,
`∫ nsRicciContraction B dV = ∫ (R(g) - 1/2 ‖dB‖²) dV` (`= ∫ (R(g) - 1/12 H²) dV`). -/
theorem integral_nsRicciContraction_eq [CompactSpace M] (B : SmoothForm I M ℝ 2) :
    let H := mextDerivₗ I 2 B
    ∫ x, nsRicciContraction B x ∂riemannianVolume I M =
      ∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
          (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x))
        ∂riemannianVolume I M := by
  intro H
  have hcB : HasCompactSupport (β := E [⋀^Fin 2]→L[ℝ] ℝ) B.1 := HasCompactSupport.of_compactSpace _
  have hV_cd : ContMDiff I I.tangent 1 (T% (nsFluxVectorField B)) :=
    (contMDiff_nsFluxVectorField B).of_le (by simp)
  have hV_hc : HasCompactSupport (β := E) (nsFluxVectorField B) :=
    hasCompactSupport_nsFluxVectorField B hcB
  have hint_div : MeasureTheory.Integrable (divergence I (nsFluxVectorField B))
      (riemannianVolume I M) := integrable_divergence hV_cd hV_hc
  have hcont_H2 : Continuous (fun x ↦
      alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x)) :=
    continuous_alternatingFormInner_three H
  have hcont_rhs : Continuous (fun x ↦
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x)) :=
    (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.sub
      (continuous_const.mul hcont_H2)
  have hint_rhs : MeasureTheory.Integrable (fun x ↦
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x))
      (riemannianVolume I M) :=
    hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_lhs : MeasureTheory.Integrable (nsRicciContraction B) (riemannianVolume I M) := by
    have heq : nsRicciContraction B = fun x ↦
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
          (2⁻¹ : ℝ) * alternatingFormInner (TangentSpace I x) 3 (H.1 x) (H.1 x)) -
          divergence I (nsFluxVectorField B) x := by
      ext x; have h := nsRicciContraction_add_divergence_eq B x; linarith
    rw [heq]; exact hint_rhs.sub hint_div
  have hsub := integral_nsRicciContraction_sub_eq_zero B hcB
  dsimp only at hsub
  rw [MeasureTheory.integral_sub hint_lhs hint_rhs] at hsub
  exact sub_eq_zero.mp hsub

end GlobalIntegral

end Pointwise

end PointwiseAndIntegral

end Papers.arxiv_2106_09601
