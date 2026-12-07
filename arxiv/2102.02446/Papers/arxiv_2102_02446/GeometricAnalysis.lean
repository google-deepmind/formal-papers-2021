module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Der-Chen Chang, Ophir Frieder, Chi-Feng
   Hung, Hao-Ren Yao, "The Analysis from Nonlinear Distance Metric to Kernel-based Drug
   Prescription Prediction System", arXiv:2102.02446 (v2), https://arxiv.org/abs/2102.02446.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import PaperLib.Geometry.SubRiemannian.ChowRashevsky
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.PiecewiseCurves
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.Submanifold
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.GrushinOperator
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.SubellipticHeatKernel
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.HormanderFiltration
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.TelemanConnectivity
public import Papers.arxiv_2102_02446.PatientGraph
public import Papers.arxiv_2102_02446.GraphKernels
public import Papers.arxiv_2102_02446.UnifiedFramework
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FinCases
import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.FoliatedStep
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Riemannian and Sub-Riemannian Geometry, Heat Kernels, Connectivity, and Cohort RKHS

Formalization under standard Lean axioms of Sections 3--4 of
`main.tex` (`arXiv:2102.02446v2`): sum-of-squares elliptic and
subelliptic operators, formal adjoint integration by parts, Euclidean Gaussian heat kernels and
RKHS, asymptotic heat kernel expansion, Hamilton--Jacobi PDE, spherical cosine geometry, Chow's
theorem, generalized $m$-step Grushin brackets and connectivity, Propositions 3.1--3.2, Theorem 3.3,
subelliptic heat kernel scaling and elliptic reduction, and an end-to-end 4-patient cohort witness.

## Main declarations

- **Sum-of-squares, Riemannian/Gaussian heat kernels, and Hamilton--Jacobi**:
  `sumOfSquaresOp_laplacian_and_ibp`, `laplaceBeltrami_green_ibp_manifold`,
  `gaussianComplexKernel`,
  `posSemidef_scalarKernelMatrix_gaussian`, `gaussianGramMatrix`, `posSemidef_gaussianGramMatrix`,
  `gaussianHeatKernelRKHS`, `gaussianHeatKernel_solves_heat_eq`, `heatKernelAsymptoticApprox`,
  `tendsto_heatKernelAsymptoticApprox_div_gaussian`,
  `repaired_hamiltonJacobi_quadraticAction`, `literalHamiltonJacobiLHS_counterexample`.
- **Spherical geometry, Chow, Grushin, and Heisenberg**: `sphere_angle_eq_arccos_inner`,
  `sphere_chordal_cosine_and_erratum_bridge`, `chow_rashevsky_manifold`,
  `chow_connectivity_and_cc_dist`, `grushin_mstep_brackets_and_connectivity`,
  `heisenberg_brackets_and_connectivity`.
- **Horizontal connectivity (Propositions 3.1--3.2, Theorem 3.3)**:
  `prop31_submanifold_horizontalConnected`, `prop32_foliatedStep_coordinateMap`,
  `prop32_ambient_noninvolutive_counterexample`, `exists_chain_piecewiseHorizontalJoinedIn_of_path`,
  `piecewiseHorizontalJoinedIn_of_path_openCover`, `thm33_codimOne_local_connectivity`,
  `thm33_bracketGenerating_local_connectivity`, `thm33_sharpness_witnesses`.
- **Subelliptic heat kernel and end-to-end cohort witness**: `subellipticScaledAction`,
  `subellipticHeatKernel_eq_scaledAction_integral`,
  `subellipticScaledAction_euclidean_hamiltonJacobi`, `subellipticHeatKernel_elliptic_reduction`,
  `subellipticHeatKernel_stepTwo_model`, `cohortGraphs`, `cohortLabels`, `cohortFusedEmbedding`,
  `cohort_fused_embedding_end_to_end`.

## Source correspondence

From `main.tex` (`arXiv:2102.02446v2`): Section 3.1 (lines 122--202),
Section 3.2 (Proposition 3.1 lines 212--223, Proposition 3.2 lines 281--300, Theorem 3.3
lines 441--444), Section 3.3 (lines 462--492), and Section 4 (lines 494--555).

## Formalization notes

1. Hamilton--Jacobi PDE (lines 151--153) omits `1 / t` in the spatial sum; formalized and refuted in
   `literalHamiltonJacobiLHS_counterexample` (`3 / 8 ≠ 0` at `t = 2`) and repaired in
   `repaired_hamiltonJacobi_quadraticAction`.
2. Spherical cosine formula (line 159) applies `cos` twice; bridged with `UnifiedFramework.lean` in
   `sphere_chordal_cosine_and_erratum_bridge`.
3. Proposition 3.2 (lines 281--300) and Theorem 3.3 (lines 441--444): ambient non-involutivity fails
   on involutive subdomains (`prop32_ambient_noninvolutive_counterexample`,
   `thm33_sharpness_witnesses`), and codimension `>= 2` fails without bracket generation; repaired
   under target/nowhere non-involutivity (`prop32_foliatedStep_coordinateMap`,
   `thm33_codimOne_local_connectivity`) and bracket generation
   (`thm33_bracketGenerating_local_connectivity`). While `main.tex` states `C^1` / differentiable
   distributions, the Lie-bracket / Frobenius step requires `C^(r+1)` with `1 ≤ r` (at least
   `C^2`), and arbitrary-depth bracket generation uses `C^∞` (`IsBracketGeneratingOn`).
-/

public section
open Filter Manifold MeasureTheory PaperLib Set TopologicalSpace
open Submodule (span)
open TauCeti (IsContMDiffDistribution IsInvolutiveDistributionOn SmoothEmbedding frameDistribution)
open TauCeti.Manifold (instRiemannianBundleOpen)
open scoped Bundle ComplexOrder ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace TauCeti Topology
namespace Papers.arxiv_2102_02446

/-! ### Section 3.1: Sum-of-Squares Operators, Gaussian Heat Kernel & RKHS -/
/-- Sum-of-squares operator equals `(1 / 2) * Δ f`, formal-adjoint form, and satisfies IBP. -/
theorem sumOfSquaresOp_laplacian_and_ibp {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hf_supp : HasCompactSupport f)
    (hg_supp : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin n)) :
    sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) f x =
        (1 / 2 : ℝ) * Laplacian.laplacian f x ∧
      -(1 / 2 : ℝ) * ∑ j : Fin n, formalAdjoint 0 (fun _ ↦ EuclideanSpace.single j (1 : ℝ))
        (directionalDeriv (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) f) x =
        sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) f x ∧
      ∫ y, sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) f y * g y =
        ∫ y, f y * sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) g y :=
  ⟨sumOfSquaresOp_euclideanSingle_eq_laplacian
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x),
    neg_half_sum_formalAdjoint_eq_sumOfSquaresOp _ f x,
    integral_sumOfSquaresOp_mul_eq hf hg hf_supp hg_supp⟩

/-- Laplace–Beltrami Green's first and second integration-by-parts identities for compactly
supported smooth functions on any boundaryless smooth Riemannian manifold `(M, g)`
(`main.tex:135–143`). -/
theorem laplaceBeltrami_green_ibp_manifold {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_supp : HasCompactSupport u) (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    (∫ x, u x * TauCeti.Manifold.laplaceBeltrami I v x ∂TauCeti.riemannianVolume I M =
        -∫ x, inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I v x)
          ∂TauCeti.riemannianVolume I M) ∧
      (∫ x, u x * TauCeti.Manifold.laplaceBeltrami I v x ∂TauCeti.riemannianVolume I M =
        ∫ x, TauCeti.Manifold.laplaceBeltrami I u x * v x ∂TauCeti.riemannianVolume I M) :=
  ⟨TauCeti.Manifold.integral_mul_laplaceBeltrami (hu.of_le (by norm_num)) hu_supp hv,
    TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hu hu_supp hv⟩
/-- Complex-valued scalar Gaussian heat kernel `(euclideanHeatKernel n t x y : ℂ)`. -/
noncomputable def gaussianComplexKernel (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (euclideanHeatKernel n t x y : ℂ)
/-- Definitional equation for `gaussianComplexKernel`. -/
theorem gaussianComplexKernel_def (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianComplexKernel n t x y = (euclideanHeatKernel n t x y : ℂ) := by rfl
/-- Evaluation formula for `gaussianComplexKernel`. -/
@[simp, grind =] theorem gaussianComplexKernel_apply (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianComplexKernel n t x y = (euclideanHeatKernel n t x y : ℂ) := by rfl
/-- Pointwise Chapman–Kolmogorov factorization for the Gaussian heat kernel at `0 < t`. -/
theorem gaussianHeatKernel_pointwise_factorization {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    euclideanHeatKernel n (t / 2) x z * euclideanHeatKernel n (t / 2) y z =
      euclideanHeatKernel n t x y * euclideanHeatKernel n (t / 4) z ((1 / 2 : ℝ) • (x + y)) := by
  have hnorm : ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 +
      2 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by
    simp only [norm_sub_pow_two_real, norm_smul, Real.norm_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / 2), mul_pow, norm_add_pow_two_real, inner_smul_right, inner_add_right,
      real_inner_comm z]; ring
  have hexp : -‖x - z‖ ^ 2 / (2 * (t / 2)) + -‖y - z‖ ^ 2 / (2 * (t / 2)) =
      -‖x - y‖ ^ 2 / (2 * t) + -‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 / (2 * (t / 4)) := by
    rw [show -‖x - z‖ ^ 2 / (2 * (t / 2)) + -‖y - z‖ ^ 2 / (2 * (t / 2)) =
      -(‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / t by field_simp [ht.ne']; ring, hnorm]
    field_simp [ht.ne']; ring
  simp only [euclideanHeatKernel_apply]
  rw [mul_mul_mul_comm, ← Real.mul_rpow (by positivity) (by positivity),
    show 2 * Real.pi * (t / 2) * (2 * Real.pi * (t / 2)) = 2 * Real.pi * t *
      (2 * Real.pi * (t / 4)) by ring, Real.mul_rpow (by positivity) (by positivity),
    ← Real.exp_add, hexp, Real.exp_add]; ring
/-- Chapman–Kolmogorov semigroup identity for the Gaussian heat kernel (`0 < t`). -/
theorem gaussianHeatKernel_chapman_kolmogorov {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) : ∫ z : EuclideanSpace ℝ (Fin n),
      euclideanHeatKernel n (t / 2) x z * euclideanHeatKernel n (t / 2) y z =
      euclideanHeatKernel n t x y := by
  simp_rw [gaussianHeatKernel_pointwise_factorization ht]
  rw [integral_const_mul, integral_euclideanHeatKernel_eq_one (by positivity), mul_one]
private lemma memLp_gaussianL2Fun (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦
      (euclideanHeatKernel n (t / 2) x z : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable <| by
      simp only [euclideanHeatKernel_apply]; fun_prop),
    show (fun z ↦ ‖(euclideanHeatKernel n (t / 2) x z : ℂ)‖ ^ 2) = fun z ↦
      euclideanHeatKernel n t x x * euclideanHeatKernel n (t / 4) z x by ext z; rw [
      Complex.norm_real, Real.norm_of_nonneg (euclideanHeatKernel_pos (by positivity) x z).le, sq,
      gaussianHeatKernel_pointwise_factorization ht x x z,
      show (1 / 2 : ℝ) • (x + x) = x by rw [← two_smul ℝ x, smul_smul]; norm_num]]
  exact (integrable_euclideanHeatKernel (by positivity) x).const_mul _
/-- Positive semidefiniteness of the operator-valued scalar Gaussian kernel matrix for `0 < t`. -/
theorem posSemidef_scalarKernelMatrix_gaussian (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (RKHS.scalarKernelMatrix (gaussianComplexKernel n t)).PosSemidef := by
  let φ x := (memLp_gaussianL2Fun n ht x).toLp _
  refine RKHS.posSemidef_scalarKernelMatrix_of_eq_inner φ fun x y ↦ ?_
  have hae : (fun z ↦ ⟪φ y z, φ x z⟫_ℂ) =ᶠ[ae volume] fun z ↦
      ((euclideanHeatKernel n (t / 2) x z * euclideanHeatKernel n (t / 2) y z : ℝ) : ℂ) := by
    filter_upwards [(memLp_gaussianL2Fun n ht y).coeFn_toLp,
      (memLp_gaussianL2Fun n ht x).coeFn_toLp] with z hy hx
    rw [hy, hx, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [L2.inner_def, integral_congr_ae hae, integral_complex_ofReal,
    gaussianHeatKernel_chapman_kolmogorov ht x y, gaussianComplexKernel_apply]
/-- Real `N × N` Gaussian heat-kernel Gram matrix at time `t` on points `x`. -/
noncomputable def gaussianGramMatrix {N n : ℕ} (t : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ euclideanHeatKernel n t (x i) (x j)
/-- Definitional equation for `gaussianGramMatrix`. -/
theorem gaussianGramMatrix_def {N n : ℕ} (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    gaussianGramMatrix t x = Matrix.of fun i j ↦ euclideanHeatKernel n t (x i) (x j) := by rfl
/-- Entry evaluation of `gaussianGramMatrix`. -/
@[simp, grind =] theorem gaussianGramMatrix_apply {N n : ℕ} (t : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin N) :
    gaussianGramMatrix t x i j = euclideanHeatKernel n t (x i) (x j) := by rfl
/-- The `N × N` Gaussian heat-kernel Gram matrix is positive semidefinite for `0 < t`. -/
theorem posSemidef_gaussianGramMatrix {N n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) : (gaussianGramMatrix t x).PosSemidef := by
  have hC : (Matrix.of fun i j : Fin N ↦ (euclideanHeatKernel n t (x i) (x j) : ℂ)).PosSemidef :=
    ((RKHS.posSemidef_scalarKernelMatrix_iff _).mp
      (posSemidef_scalarKernelMatrix_gaussian n ht)).submatrix x
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [euclideanHeatKernel_apply,
    norm_sub_rev], fun v ↦ ?_⟩
  simpa [dotProduct, Matrix.mulVec, ← Complex.ofReal_mul] using
    (Complex.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg fun i ↦ (v i : ℂ))).1
/-- `Fact` witnessing positive semidefiniteness of the Gaussian heat kernel for `0 < t`. -/
instance instFactPosSemidefGaussian (n : ℕ) (t : {r : ℝ // 0 < r}) :
    Fact (RKHS.scalarKernelMatrix (gaussianComplexKernel n t.1)).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix_gaussian n t.2⟩
/-- Reproducing kernel Hilbert space generated by the `n`-dimensional Gaussian heat kernel. -/
noncomputable abbrev gaussianHeatKernelRKHS (n : ℕ) (t : {r : ℝ // 0 < r}) :=
  RKHS.OfKernel (RKHS.scalarKernelMatrix (gaussianComplexKernel n t.1))
/-- Reproducing kernel evaluation in `gaussianHeatKernelRKHS` recovers `euclideanHeatKernel`. -/
theorem gaussianHeatKernelRKHS_kernel_apply (n : ℕ) (t : {r : ℝ // 0 < r})
    (x y : EuclideanSpace ℝ (Fin n)) : RKHS.kernel (gaussianHeatKernelRKHS n t) x y 1 =
      (euclideanHeatKernel n t.1 x y : ℂ) := by
  simp [gaussianHeatKernelRKHS, RKHS.OfKernel.kernel_ofKernel,
    RKHS.scalarKernelMatrix_apply_one]
/-- The Gaussian heat-kernel RKHS is nontrivial for every dimension `n` and positive time `t`. -/
theorem nontrivial_gaussianHeatKernelRKHS (n : ℕ) (t : {r : ℝ // 0 < r}) :
    Nontrivial (gaussianHeatKernelRKHS n t) :=
  RKHS.nontrivial_ofKernel_scalarKernelMatrix_of_ne_zero (x₀ := 0) <| by
    simpa using (euclideanHeatKernel_pos t.2 0 0).ne'
/-- Bundled positivity, unit spatial mass, and heat PDE for `euclideanHeatKernel`. -/
theorem gaussianHeatKernel_solves_heat_eq {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin n)) : 0 < euclideanHeatKernel n t x x₀ ∧
      (∫ y : EuclideanSpace ℝ (Fin n), euclideanHeatKernel n t y x₀ = 1) ∧
      deriv (fun s ↦ euclideanHeatKernel n s x x₀) t = sumOfSquaresOp
        (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) (fun y ↦ euclideanHeatKernel n t y x₀) x :=
  ⟨euclideanHeatKernel_pos ht x x₀, integral_euclideanHeatKernel_eq_one ht x₀,
    deriv_euclideanHeatKernel_eq_sumOfSquaresOp ht x x₀⟩

/-! ### Section 3.1: Asymptotic Series, Hamilton–Jacobi PDE, Sphere Geometry, Chow/Grushin -/
/-- Truncated small-time asymptotic heat-kernel series. -/
noncomputable def heatKernelAsymptoticApprox {E : Type*} (d : E → E → ℝ) (a : ℕ → E → E → ℝ)
    (N n : ℕ) (t : ℝ) (x x₀ : E) : ℝ := (2 * Real.pi * t) ^ (-(n : ℝ) / 2) *
  Real.exp (-d x x₀ ^ 2 / (2 * t)) * ∑ k ∈ Finset.range (N + 1), a k x x₀ * t ^ k
/-- Definitional equation for `heatKernelAsymptoticApprox`. -/
theorem heatKernelAsymptoticApprox_def {E : Type*} (d : E → E → ℝ) (a : ℕ → E → E → ℝ)
    (N n : ℕ) (t : ℝ) (x x₀ : E) : heatKernelAsymptoticApprox d a N n t x x₀ =
      (2 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-d x x₀ ^ 2 / (2 * t)) *
        ∑ k ∈ Finset.range (N + 1), a k x x₀ * t ^ k := by rfl
/-- Evaluation formula for `heatKernelAsymptoticApprox`. -/
@[simp, grind =] theorem heatKernelAsymptoticApprox_apply {E : Type*} (d : E → E → ℝ)
    (a : ℕ → E → E → ℝ) (N n : ℕ) (t : ℝ) (x x₀ : E) :
    heatKernelAsymptoticApprox d a N n t x x₀ = (2 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-d x x₀ ^ 2 / (2 * t)) * ∑ k ∈ Finset.range (N + 1), a k x x₀ * t ^ k := by rfl
/-- Order-`0` Euclidean truncation with `a 0 x x₀ = 1` equals the Gaussian heat kernel. -/
theorem heatKernelAsymptoticApprox_zero_euclidean {n : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (t : ℝ)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (ha0 : a 0 x x₀ = 1) :
    heatKernelAsymptoticApprox (fun u v ↦ ‖u - v‖) a 0 n t x x₀ =
      euclideanHeatKernel n t x x₀ := by simp [euclideanHeatKernel_apply, ha0]
/-- Ratio of `N`-th asymptotic truncation (`a 0 x x₀ = 1`) to Gaussian converges to `1`. -/
theorem tendsto_heatKernelAsymptoticApprox_div_gaussian {n N : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x x₀ : EuclideanSpace ℝ (Fin n)} (ha0 : a 0 x x₀ = 1) :
    Filter.Tendsto (fun t : ℝ ↦ heatKernelAsymptoticApprox (fun u v ↦ ‖u - v‖) a N n t x x₀ /
        euclideanHeatKernel n t x x₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let poly : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 1), a k x x₀ * t ^ k
  refine ((show poly 0 = 1 by simp [poly, Finset.sum_range_succ', ha0]) ▸
    ((by fun_prop : Continuous poly).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (.symm <| eventually_nhdsWithin_of_forall fun t ht ↦ by dsimp only; rw [
      heatKernelAsymptoticApprox_apply, ← euclideanHeatKernel_apply,
      mul_div_cancel_left₀ _ (euclideanHeatKernel_pos ht x x₀).ne'])
/-- Repaired Hamilton–Jacobi PDE `∂_t h(t, x) + H(x, D_x h(t, x)) = 0` for `quadraticAction`. -/
theorem repaired_hamiltonJacobi_quadraticAction {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (x x₀ : EuclideanSpace ℝ (Fin n)) : deriv (fun s ↦ quadraticAction s x x₀) t +
      kineticHamiltonian (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) x
        (fderiv ℝ (fun y ↦ quadraticAction t y x₀) x) = 0 :=
  hamiltonJacobi_quadraticAction ht x x₀
/-- Literal unscaled left-hand side of the Hamilton–Jacobi PDE using `quadraticAction 1`. -/
noncomputable def literalHamiltonJacobiLHS (n : ℕ) (t : ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) : ℝ := deriv (fun s ↦ quadraticAction s x x₀) t +
  kineticHamiltonian (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) x
    (fderiv ℝ (fun y ↦ quadraticAction 1 y x₀) x)
/-- Definitional equation for `literalHamiltonJacobiLHS`. -/
theorem literalHamiltonJacobiLHS_def (n : ℕ) (t : ℝ) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    literalHamiltonJacobiLHS n t x x₀ = deriv (fun s ↦ quadraticAction s x x₀) t +
      kineticHamiltonian (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) x
        (fderiv ℝ (fun y ↦ quadraticAction 1 y x₀) x) := by rfl
/-- Exact evaluation of `literalHamiltonJacobiLHS` for `t ≠ 0`. -/
theorem literalHamiltonJacobiLHS_eq {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    literalHamiltonJacobiLHS n t x x₀ = (1 - t⁻¹ ^ 2) * ‖x - x₀‖ ^ 2 / 2 := by
  rw [literalHamiltonJacobiLHS_def, deriv_quadraticAction ht x x₀, kineticHamiltonian_apply,
    (hasFDerivAt_quadraticAction 1 x x₀).fderiv, Finset.sum_congr rfl fun j _ ↦
      show (((1 / 1 : ℝ) • innerSL ℝ (x - x₀)) (EuclideanSpace.single j (1 : ℝ))) ^ 2 =
        (x j - x₀ j) ^ 2 by simp [EuclideanSpace.inner_single_right],
    ← show ‖x - x₀‖ ^ 2 = ∑ j : Fin n, (x j - x₀ j) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]; field_simp; ring
/-- Counterexample showing `literalHamiltonJacobiLHS` fails to vanish (`3 / 8 ≠ 0` at `t = 2`). -/
theorem literalHamiltonJacobiLHS_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    literalHamiltonJacobiLHS 2 2 x x₀ = 3 / 8 ∧ literalHamiltonJacobiLHS 2 2 x x₀ ≠ 0 := by
  intro x x₀; rw [literalHamiltonJacobiLHS_eq (by norm_num),
    show ‖x - x₀‖ = 1 by simp [x, x₀, PiLp.norm_single]]; norm_num
/-- On `Metric.sphere 0 1`, `angle = arccos ⟪x₁, x₂⟫` and `cosineDistance = 1 - cos(angle)`. -/
theorem sphere_angle_eq_arccos_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₁ x₂ : E} (hx₁ : x₁ ∈ Metric.sphere (0 : E) 1) (hx₂ : x₂ ∈ Metric.sphere (0 : E) 1) :
    InnerProductGeometry.angle x₁ x₂ = Real.arccos ⟪x₁, x₂⟫_ℝ ∧
      cosineDistance x₁ x₂ = 1 - Real.cos (InnerProductGeometry.angle x₁ x₂) := by
  have hcos : ⟪x₁, x₂⟫_ℝ = Real.cos (InnerProductGeometry.angle x₁ x₂) := by
    rw [InnerProductGeometry.cos_angle, mem_sphere_zero_iff_norm.mp hx₁,
      mem_sphere_zero_iff_norm.mp hx₂, mul_one, div_one]
  exact ⟨hcos ▸ (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _)).symm, by rw [cosineDistance_def, ←
    InnerProductGeometry.cos_angle]⟩
/-- Unit-sphere chordal-to-cosine identity and spherical errata from `UnifiedFramework`. -/
theorem sphere_chordal_cosine_and_erratum_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₁ x₂ : E} (hx₁ : x₁ ∈ Metric.sphere (0 : E) 1)
    (hx₂ : x₂ ∈ Metric.sphere (0 : E) 1) : ‖x₁ - x₂‖ ^ 2 = 2 * cosineDistance x₁ x₂ ∧
      2 * cosineDistance x₁ x₂ = 4 * (Real.sin (InnerProductGeometry.angle x₁ x₂ / 2)) ^ 2 ∧
      0 < literalSphereCosineFormula x₁ x₁ ∧ ∃ a b c : EuclideanSpace ℝ (Fin 2),
        a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        cosineDistance a b + cosineDistance b c < cosineDistance a c :=
  ⟨norm_sub_sq_eq_two_mul_cosineDistance_of_mem_sphere hx₁ hx₂,
    by rw [cosineDistance_eq_two_mul_sin_half_angle_sq]; ring,
    literalSphereCosineFormula_self_pos_of_ne_zero (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hx₁]; norm_num)), cosineDistance_not_triangle_on_unit_sphere⟩
/-- Chow–Rashevskii theorem on connected smooth boundaryless manifolds (`main.tex:168–179`):
for any bracket-generating tangent distribution `D` on `M`, every pair of points `q, p : M` is
joined by both a smooth horizontal curve and an absolutely continuous horizontal curve. -/
theorem chow_rashevsky_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) (q : M) :
    smoothHorizontalOrbit I D q = Set.univ ∧ horizontalOrbit I D q = Set.univ :=
  ⟨chow_rashevsky_smoothHorizontalOrbit hD q, chow_rashevsky hD q⟩

/-- Chow–Rashevskii global horizontal connectivity and finite Carnot–Carathéodory distance. -/
theorem chow_connectivity_and_cc_dist {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {U U₁ : Set F} (hU₁ : IsOpen U₁)
    (hconn : IsPreconnected U₁) (hsub : U₁ ⊆ U) {D : F → Submodule ℝ F}
    (hD : IsBracketGeneratingOn U D) :
    (∀ p ∈ U₁, ∀ q ∈ U₁, PiecewiseHorizontalJoinedIn U₁ D p q) ∧ ∀ p q : Opens.mk U₁ hU₁,
      (let _ : Bundle.RiemannianBundle (fun z : Opens.mk U₁ hU₁ ↦ TangentSpace 𝓘(ℝ, F) z) :=
        instRiemannianBundleOpen ⟨U₁, hU₁⟩; carnotCaratheodoryEDist 𝓘(ℝ, F)
        (openSubmanifoldDistribution hU₁ D) p q) < ⊤ :=
  ⟨chow_rashevskii_global_horizontal_connectivity hU₁ hconn hsub hD,
    chow_rashevskii_carnotCaratheodoryEDist_lt_top hU₁ hconn hsub hD⟩
/-- Iterated brackets, singular rank drop, bracket generation, and CC connectivity for Grushin. -/
theorem grushin_mstep_brackets_and_connectivity (m : ℕ) (p q : EuclideanSpace ℝ (Fin 2)) :
    iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m (p 0, p 1) =
        (0, (Nat.factorial m : ℝ)) ∧ (1 ≤ m → (Module.finrank ℝ
        (frameDistribution (grushinStepFrame m) (p 0, p 1)) = 2 ↔ p 0 ≠ 0)) ∧
      span ℝ {grushinStepFrame m 0 (p 0, p 1), grushinStepFrame m 1 (p 0, p 1),
        iteratedLieBracket (grushinStepFrame m 0) (grushinStepFrame m 1) m (p 0, p 1)} = ⊤ ∧
      IsBracketGeneratingOn Set.univ (grushinStepDistribution m) ∧
      PiecewiseHorizontalJoinedIn Set.univ (grushinStepDistribution m) p q ∧
      ∀ p' q' : Opens.mk (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) isOpen_univ,
        (let _ : Bundle.RiemannianBundle (fun z : Opens.mk (Set.univ : Set (EuclideanSpace ℝ
            (Fin 2))) isOpen_univ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) :=
          instRiemannianBundleOpen ⟨_, isOpen_univ⟩; carnotCaratheodoryEDist 𝓘(ℝ,
          EuclideanSpace ℝ (Fin 2)) (openSubmanifoldDistribution isOpen_univ
          (grushinStepDistribution m)) p' q') < ⊤ :=
  ⟨iteratedLieBracket_grushinStepFrame m _,
    fun hm ↦ finrank_frameDistribution_grushinStepFrame_eq_two_iff hm _,
    span_grushinStepFrame_and_iteratedBracket m _, isBracketGeneratingOn_grushinStepDistribution m,
    grushinStep_global_horizontal_connectivity m p q, chow_rashevskii_carnotCaratheodoryEDist_lt_top
      isOpen_univ isPreconnected_univ subset_rfl (isBracketGeneratingOn_grushinStepDistribution m)⟩
/-- Foliated chart, bracket generation, global connectivity, and CC distance for Heisenberg. -/
theorem heisenberg_brackets_and_connectivity (p q : EuclideanSpace ℝ (Fin 3)) :
    (∃ (Φ : FoliatedHorizontalChart (EuclideanSpace ℝ (Fin 3)) (⊤ : ℕ∞) Set.univ
          heisenbergDistribution 2),
        Φ.basePoint = 0 ∧ Module.finrank ℝ (heisenbergDistribution 0) = 2) ∧
      IsBracketGeneratingOn Set.univ heisenbergDistribution ∧
      PiecewiseHorizontalJoinedIn Set.univ heisenbergDistribution p q ∧
      ∀ p' q' : Opens.mk (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) isOpen_univ,
        (let _ : Bundle.RiemannianBundle (fun z : Opens.mk (Set.univ : Set (EuclideanSpace ℝ
            (Fin 3))) isOpen_univ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z) :=
          instRiemannianBundleOpen ⟨_, isOpen_univ⟩; carnotCaratheodoryEDist 𝓘(ℝ,
          EuclideanSpace ℝ (Fin 3)) (openSubmanifoldDistribution isOpen_univ
          heisenbergDistribution) p' q') < ⊤ := by
  obtain ⟨Φ, hΦ, hdim, -⟩ := heisenbergFoliatedChart_witness
  exact ⟨⟨Φ, hΦ, hdim⟩, isBracketGeneratingOn_heisenbergDistribution,
    chow_rashevskii_global_horizontal_connectivity isOpen_univ isPreconnected_univ subset_rfl
      isBracketGeneratingOn_heisenbergDistribution p (mem_univ p) q (mem_univ q),
    chow_rashevskii_carnotCaratheodoryEDist_lt_top isOpen_univ isPreconnected_univ subset_rfl
      isBracketGeneratingOn_heisenbergDistribution⟩

/-! ### Section 3.2: Horizontal Connectivity (Propositions 3.1–3.2, Erratum 3a, Theorem 3.3) -/
/-- Local `m`-dimensional `C^(n+1)` horizontally connected submanifold (`n = 0` gives `C^1`). -/
theorem prop31_submanifold_horizontalConnected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ∞) {U : Set E} (hU : IsOpen U)
    {p : E} (hp : p ∈ U) {m : ℕ} (X : Fin m → E → E) (hX : ∀ j, ContDiffOn ℝ (n + 1) (X j) U)
    (hlin : LinearIndependent ℝ (fun j ↦ X j p)) : ∃ r > 0, ∃ φ : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (n + 1)
      (Opens.mk (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) Metric.isOpen_ball) E,
      p ∈ Set.range φ ∧ Set.range φ ⊆ U ∧ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m ∧
      (∀ x ∈ Set.range φ, ∀ y ∈ Set.range φ, PiecewiseHorizontalJoinedIn U (fun z ↦ span ℝ
        (Set.range (X · z))) x y) ∧ ∀ x y : Opens.mk U hU, (x : E) ∈ Set.range φ →
      (y : E) ∈ Set.range φ → (let _ : Bundle.RiemannianBundle (fun z : Opens.mk U hU ↦
        TangentSpace 𝓘(ℝ, E) z) := instRiemannianBundleOpen ⟨U, hU⟩; carnotCaratheodoryEDist
        𝓘(ℝ, E) (openSubmanifoldDistribution hU (fun z ↦ span ℝ (Set.range (X · z)))) x y) < ⊤ :=
  exists_submanifold_carnotCaratheodoryEDist_lt_top n hU hp X hX hlin
/-- Coordinate-map dimension-raising step (`k ↦ k + 1`) producing a `C^(r+1)` foliated chart. -/
theorem prop32_foliatedStep_coordinateMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ∞} {U : Set E} {D : E → Submodule ℝ E} {k : ℕ} (hr : 1 ≤ r)
    (hk : k ≤ Module.finrank ℝ E) {paramOpen : Set (Fin (Module.finrank ℝ E - k) → ℝ)}
    (hparam : IsOpen paramOpen) {leafOpen : Set (Fin k → ℝ)} (hleaf : IsOpen leafOpen)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc₀ : c₀ ∈ paramOpen) {ξ₀ : Fin k → ℝ}
    (hξ₀ : ξ₀ ∈ leafOpen) {f : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) → E}
    (hf : ContDiffOn ℝ (r + 1) f (paramOpen ×ˢ leafOpen)) (hf_inj : InjOn f (paramOpen ×ˢ leafOpen))
    (hf_inv : ∀ x ∈ paramOpen ×ˢ leafOpen, (fderiv ℝ f x).IsInvertible)
    (hf_maps : MapsTo f (paramOpen ×ˢ leafOpen) U) (hslice : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen,
      ∀ ξ₂ ∈ leafOpen, PiecewiseHorizontalJoinedIn U D (f (c, ξ₁)) (f (c, ξ₂)))
    (hD : IsContMDiffDistribution 𝓘(ℝ, E) ((r : ℕ∞ω) + 1) k D)
    (hni : ¬ IsInvolutiveDistributionOn 𝓘(ℝ, E) D (f '' (paramOpen ×ˢ leafOpen))) :
    ∃ Φ' : FoliatedHorizontalChart E r U D (k + 1), Φ'.targetOpen ⊆ f '' (paramOpen ×ˢ leafOpen) ∧
      (∀ p ∈ Φ'.targetOpen, ∃ (c : Fin (Module.finrank ℝ E - (k + 1)) → ℝ)
        (hc : c ∈ Φ'.paramOpen), p ∈ Set.range (Φ'.leafEmbeddingAt hc) ∧
        Set.range (Φ'.leafEmbeddingAt hc) ⊆ f '' (paramOpen ×ˢ leafOpen) ∧
        Set.range (Φ'.leafEmbeddingAt hc) ⊆ U ∧ ∀ x ∈ Set.range (Φ'.leafEmbeddingAt hc),
        ∀ y ∈ Set.range (Φ'.leafEmbeddingAt hc), PiecewiseHorizontalJoinedIn U D x y) ∧
      ∀ x ∈ Φ'.paramOpen ×ˢ Φ'.leafOpen, (fderiv ℝ Φ'.toFun x).IsInvertible ∧
        Φ'.toFun x ∈ f '' (paramOpen ×ˢ leafOpen) := by
  obtain ⟨Φ', hsub⟩ := FoliatedHorizontalChart.stepSucc_of_coordinateMap hr hk hparam hleaf hc₀
    hξ₀ hf hf_inj hf_inv hf_maps hslice hD hni
  refine ⟨Φ', hsub, fun p hp ↦ ?_,
    fun x hx ↦ ⟨Φ'.fderiv_toFun_isInvertible hx, hsub (Φ'.mapsTo_toFun_target hx)⟩⟩
  have hc := (Φ'.mapsTo_invFun hp).1
  obtain ⟨hU, hjoin⟩ := Φ'.range_leafEmbeddingAt_subset_and_joined hc
  refine ⟨_, hc, ⟨⟨_, (Φ'.mapsTo_invFun hp).2⟩, ?_⟩, ?_, hU, hjoin⟩
  · rw [Φ'.leafEmbeddingAt_apply, Φ'.right_inv hp]
  · rintro _ ⟨ξ', hξ'⟩
    rw [← hξ', Φ'.leafEmbeddingAt_apply]
    exact hsub (Φ'.mapsTo_toFun_target ⟨hc, ξ'.2⟩)

private noncomputable def prop32G (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 0 * Real.smoothTransition (p 0)

private noncomputable def prop32Frame (j : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  if j = 0 then EuclideanSpace.single 0 (1 : ℝ)
  else EuclideanSpace.single 1 (1 : ℝ) + prop32G p • EuclideanSpace.single 2 (1 : ℝ)

/-- Smooth rank-2 distribution `span {∂₀, ∂₁ + x₀ ψ(x₀) ∂₂}` non-involutive only on `x₀ > 0`. -/
noncomputable def prop32CounterexampleDist (p : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := span ℝ {EuclideanSpace.single 0 (1 : ℝ),
  EuclideanSpace.single 1 (1 : ℝ) + prop32G p • EuclideanSpace.single 2 (1 : ℝ)}

/-- Definitional equation for `prop32CounterexampleDist`. -/
theorem prop32CounterexampleDist_def (p : EuclideanSpace ℝ (Fin 3)) : prop32CounterexampleDist p =
    span ℝ {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ) +
      (p 0 * Real.smoothTransition (p 0)) • EuclideanSpace.single 2 (1 : ℝ)} := by rfl

/-- Coordinate chart map `(c, ξ) ↦ ξ₀ e₀ + ξ₁ e₁ + c₀ e₂` on `ℝ¹ × ℝ² → ℝ³`. -/
noncomputable def prop32CounterexampleMap :
    (Fin 1 → ℝ) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x ↦ x.2 0 •
  EuclideanSpace.single 0 (1 : ℝ) + x.2 1 • EuclideanSpace.single 1 (1 : ℝ) +
  x.1 0 • EuclideanSpace.single 2 (1 : ℝ)

/-- Definitional equation for `prop32CounterexampleMap`. -/
theorem prop32CounterexampleMap_def : prop32CounterexampleMap = fun x ↦ x.2 0 •
    EuclideanSpace.single 0 (1 : ℝ) + x.2 1 • EuclideanSpace.single 1 (1 : ℝ) +
    x.1 0 • EuclideanSpace.single 2 (1 : ℝ) := by rfl

/-- Coordinate evaluation of `prop32CounterexampleMap`. -/
@[simp, grind =] theorem prop32CounterexampleMap_apply (c : Fin 1 → ℝ) (ξ : Fin 2 → ℝ)
    (i : Fin 3) : prop32CounterexampleMap (c, ξ) i =
      if i = 0 then ξ 0 else if i = 1 then ξ 1 else c 0 := by
  fin_cases i <;> simp [prop32CounterexampleMap, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single]

private noncomputable def prop32Equiv :
    ((Fin 1 → ℝ) × (Fin 2 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := prop32CounterexampleMap, invFun := fun p ↦ (fun _ ↦ p 2, ![p 0, p 1])
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp)
        (funext fun k ↦ by fin_cases k <;> simp)
      right_inv := fun p ↦ by ext i; fin_cases i <;> simp
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> simp }
private lemma prop32Dist_eq_frame : (prop32CounterexampleDist : ∀ p : EuclideanSpace ℝ (Fin 3),
    Submodule ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p)) =
    fun p ↦ span ℝ (Set.range (prop32Frame · p)) := by
  funext p; change span ℝ _ = span ℝ (Set.range fun j : Fin 2 ↦ (prop32Frame j p : _))
  congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun | .inl h => ⟨0, h.symm⟩ | .inr h => ⟨1, h.symm⟩,
    fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact Or.inl hj.symm; exact Or.inr hj.symm]⟩
private lemma coord2_eq_of_piecewiseHorizontalJoinedIn_neg {p q : EuclideanSpace ℝ (Fin 3)}
    (hpq : PiecewiseHorizontalJoinedIn {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0}
      prop32CounterexampleDist p q) : p 2 = q 2 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 2 (1 : ℝ))
  have hL (v) : L v = v 2 := by simp [L, EuclideanSpace.inner_single_left]
  obtain ⟨_, hchain⟩ := hpq; induction hchain with
  | refl => rfl
  | @tail b c _ hstep ih =>
    refine ih.trans ?_; obtain ⟨γ, hγ, h0, h1, hmaps, hhor⟩ := hstep
    have hc := constant_of_has_deriv_right_zero (L.continuous.comp hγ.continuous).continuousOn
      fun t ht ↦ by
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hhor t (mem_Icc_of_Ico ht))
        have hg : prop32G (γ t) = 0 := mul_eq_zero_of_right _
          (Real.smoothTransition.zero_of_nonpos (hmaps (mem_Icc_of_Ico ht)).le)
        have hd := L.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable one_ne_zero t).hasDerivAt
        rw [← hab, hg, zero_smul, add_zero, map_add, map_smul, map_smul, hL, hL] at hd
        simpa [EuclideanSpace.single] using hd.hasDerivWithinAt
    simpa [hL, h0, h1] using (hc 1 (right_mem_Icc.mpr zero_le_one)).symm
/-- Ambient non-involutivity counterexample for coordinate-map dimension raising (Erratum 3a). -/
theorem prop32_ambient_noninvolutive_counterexample :
    let paramOpen : Set (Fin 1 → ℝ) := Set.univ
    let leafOpen : Set (Fin 2 → ℝ) := {ξ : Fin 2 → ℝ | ξ 0 < 0}
    let U : Set (EuclideanSpace ℝ (Fin 3)) := {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0}
    IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 prop32CounterexampleDist ∧
      ¬ IsInvolutiveDistributionOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) prop32CounterexampleDist
        Set.univ ∧ ContDiffOn ℝ ∞ prop32CounterexampleMap (paramOpen ×ˢ leafOpen) ∧
      InjOn prop32CounterexampleMap (paramOpen ×ˢ leafOpen) ∧ (∀ x ∈ paramOpen ×ˢ leafOpen,
        (fderiv ℝ prop32CounterexampleMap x).IsInvertible) ∧ prop32CounterexampleMap ''
        (paramOpen ×ˢ leafOpen) = U ∧ MapsTo prop32CounterexampleMap (paramOpen ×ˢ leafOpen)
        Set.univ ∧ (∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen, HorizontalCurveStepIn U
          prop32CounterexampleDist (prop32CounterexampleMap (c, ξ₁)) (prop32CounterexampleMap
          (c, ξ₂)) ∧ PiecewiseHorizontalJoinedIn Set.univ prop32CounterexampleDist
          (prop32CounterexampleMap (c, ξ₁)) (prop32CounterexampleMap (c, ξ₂))) ∧ (∀ R₁ ⊆ U,
        R₁.Nonempty → IsOpen R₁ → ¬ ∀ p ∈ R₁, ∀ q ∈ R₁, PiecewiseHorizontalJoinedIn U
          prop32CounterexampleDist p q) ∧ IsEmpty (FoliatedHorizontalChart
        (EuclideanSpace ℝ (Fin 3)) 1 U prop32CounterexampleDist 3) := by
  intro paramOpen leafOpen U
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  let c0 := innerSL ℝ (e 0)
  have hc0 : ⇑c0 = fun p ↦ p 0 := funext fun p ↦ by simp [c0, e, EuclideanSpace.inner_single_left]
  have hg : ContDiff ℝ ∞ prop32G := (hc0 ▸ c0.contDiff).mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (hc0 ▸ c0.contDiff))
  have hX1 : ContDiffOn ℝ ∞ (fun p ↦ (prop32Frame 1 p : EuclideanSpace ℝ (Fin 3))) Set.univ :=
    (contDiff_const.add (hg.smul contDiff_const)).contDiffOn
  have dot (i : Fin 3) {u v : EuclideanSpace ℝ (Fin 3)} (h : u = v) :
      ⟪e i, u⟫_ℝ = ⟪e i, v⟫_ℝ := congrArg _ h
  have hdist : IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2
      prop32CounterexampleDist := by
    rw [prop32Dist_eq_frame]; refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution
      ⟨fun j ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        (by fin_cases j <;> [exact contDiffOn_const; exact hX1]), fun {p} _ ↦ ?_, fun _ ↦ rfl⟩
    rw [Fintype.linearIndependent_iff]; intro c hc j; rw [Fin.sum_univ_two] at hc
    have hc' : c 0 • e 0 + c 1 • (e 1 + prop32G p • e 2) = 0 := hc
    have h0 := dot 0 hc'; have h1 := dot 1 hc'
    simp [e, EuclideanSpace.inner_single_right, inner_add_right, inner_smul_right] at h0 h1
    fin_cases j <;> assumption
  have hni : ¬ IsInvolutiveDistributionOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      prop32CounterexampleDist Set.univ := by
    rw [prop32Dist_eq_frame]; intro hinv; let p₂ : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e 0
    have hX0_md : MDiff[Set.univ] (T% (prop32Frame 0)) :=
      (contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        (contDiffOn_const : ContDiffOn ℝ (1 : ℕ∞ω) _ Set.univ)).mdifferentiableOn one_ne_zero
    have hmem := hinv.mlieBracket_mem isOpen_univ subset_rfl hX0_md
      ((contMDiffOn_vectorSpace_iff_contDiffOn.mpr hX1).mdifferentiableOn (by simp))
      (fun _ _ ↦ Submodule.subset_span ⟨0, rfl⟩)
      (fun _ _ ↦ Submodule.subset_span ⟨1, rfl⟩) (mem_univ p₂)
    have heq : prop32G =ᶠ[𝓝 p₂] fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 := by
      filter_upwards [(isOpen_lt continuous_const (hc0 ▸ c0.continuous)).mem_nhds
        (by simp [p₂, e, EuclideanSpace.single] : (1 : ℝ) < p₂ 0)] with q hq
      simp [prop32G, Real.smoothTransition.one_of_one_le hq.le]
    have hmlie : (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (prop32Frame 0) (prop32Frame 1) p₂ : EuclideanSpace ℝ (Fin 3)) =
        VectorField.lieBracket ℝ (fun p ↦ (prop32Frame 0 p : EuclideanSpace ℝ (Fin 3)))
          (fun p ↦ (prop32Frame 1 p : EuclideanSpace ℝ (Fin 3))) p₂ :=
      congrFun (VectorField.mlieBracket_eq_lieBracket
        (V := prop32Frame 0) (W := prop32Frame 1)) p₂
    have hbr : (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (prop32Frame 0) (prop32Frame 1) p₂ : EuclideanSpace ℝ (Fin 3)) = e 2 := by
      have h0fun : (fun p ↦ (prop32Frame 0 p : EuclideanSpace ℝ (Fin 3))) = fun _ ↦ e 0 := rfl
      have h1fun : (fun p ↦ (prop32Frame 1 p : EuclideanSpace ℝ (Fin 3))) =
          fun p ↦ e 1 + prop32G p • e 2 := rfl
      have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ e 1 + prop32G q • e 2)
          (c0.smulRight (e 2)) p₂ :=
        (((hc0 ▸ c0.hasFDerivAt).congr_of_eventuallyEq heq).smul_const (e 2)).const_add (e 1)
      rw [hmlie, h0fun, h1fun, VectorField.lieBracket, hd1.fderiv, fderiv_const_apply]
      simp [hc0, e, EuclideanSpace.single]; rfl
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    rw [Fin.sum_univ_two] at hc
    have hbr' : c 0 • e 0 + c 1 • (e 1 + prop32G p₂ • e 2) = e 2 := hc.trans hbr
    have h1 := dot 1 hbr'; have h2 := dot 2 hbr'
    simp [e, EuclideanSpace.inner_single_right, inner_add_right, inner_smul_right] at h1 h2
    simp [h1] at h2
  have himg : prop32CounterexampleMap '' (paramOpen ×ˢ leafOpen) = U := Set.ext fun p ↦
    ⟨by rintro ⟨⟨c, ξ⟩, ⟨_, hξ⟩, rfl⟩; simpa [U, leafOpen] using hξ,
      fun hp ↦ ⟨(fun _ ↦ p 2, ![p 0, p 1]), ⟨mem_univ _, hp⟩, by ext i; fin_cases i <;> simp⟩⟩
  have hstep : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen, HorizontalCurveStepIn U
      prop32CounterexampleDist (prop32CounterexampleMap (c, ξ₁))
      (prop32CounterexampleMap (c, ξ₂)) := fun c _ ξ₁ hξ₁ ξ₂ hξ₂ ↦ by
    let v : EuclideanSpace ℝ (Fin 3) := (ξ₂ 0 - ξ₁ 0) • e 0 + (ξ₂ 1 - ξ₁ 1) • e 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ prop32CounterexampleMap (c, ξ₁) + t • v
    have hm : MapsTo γ (Icc 0 1) U := fun t ht ↦ by
      have hξ₁' : ξ₁ 0 < 0 := hξ₁
      have hξ₂' : ξ₂ 0 < 0 := hξ₂
      change (γ t) 0 < 0; rw [show (γ t) 0 = (1 - t) * ξ₁ 0 + t * ξ₂ 0 by
        simp [γ, v, e, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]; ring]
      rcases eq_or_lt_of_le ht.1 with rfl | htp; · simpa using hξ₁'
      · nlinarith [ht.2, mul_neg_of_pos_of_neg htp hξ₂',
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hξ₁'.le]
    refine ⟨γ, contDiff_const.add (contDiff_id.smul contDiff_const), by simp [γ],
      by ext i; fin_cases i <;> simp [γ, v, e, PiLp.add_apply, PiLp.smul_apply,
        EuclideanSpace.single], hm, fun t ht ↦ ?_⟩
    rw [((hasDerivAt_const t _).fun_add ((hasDerivAt_id' t).smul_const v)).deriv, zero_add,
      one_smul, show v = (ξ₂ 0 - ξ₁ 0) • e 0 + (ξ₂ 1 - ξ₁ 1) • (e 1 + prop32G (γ t) • e 2) by
        simp [v, prop32G, Real.smoothTransition.zero_of_nonpos (hm ht).le],
      prop32CounterexampleDist_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e, prop32G])))
  have hno_open : ∀ R₁ ⊆ U, R₁.Nonempty → IsOpen R₁ → ¬ ∀ p ∈ R₁, ∀ q ∈ R₁,
      PiecewiseHorizontalJoinedIn U prop32CounterexampleDist p q := by
    intro R₁ _ ⟨p, hp⟩ hR₁ hconn; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hR₁ p hp
    have hq : p + (ε / 2) • e 2 ∈ R₁ := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), PiLp.norm_single]; simpa using half_lt_self hε
    have hpq2 := coord2_eq_of_piecewiseHorizontalJoinedIn_neg (hconn p hp _ hq)
    simp [e, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] at hpq2; linarith
  exact ⟨hdist, hni, prop32Equiv.toContinuousLinearMap.contDiff.contDiffOn,
    prop32Equiv.injective.injOn,
    fun _ _ ↦ ⟨prop32Equiv, prop32Equiv.toContinuousLinearMap.fderiv.symm⟩, himg,
    mapsTo_univ _ _, fun c hc ξ₁ hξ₁ ξ₂ hξ₂ ↦ ⟨hstep c hc ξ₁ hξ₁ ξ₂ hξ₂,
      (hstep c hc ξ₁ hξ₁ ξ₂ hξ₂).piecewiseHorizontalJoinedIn.mono (subset_univ _) fun _ _ ↦ le_rfl⟩,
    hno_open, ⟨fun Φ' ↦ hno_open Φ'.targetOpen (fun _ hy ↦ Φ'.mem_domain_of_mem_targetOpen hy)
      ⟨Φ'.basePoint, Φ'.basePoint_mem_targetOpen⟩ Φ'.isOpen_targetOpen
      (fun p hp q hq ↦ Φ'.joined_of_finrank_eq finrank_euclideanSpace_fin.symm hp hq)⟩⟩
/-- Lebesgue-number finite chain lemma along a continuous path covered by joined open sets. -/
theorem exists_chain_piecewiseHorizontalJoinedIn_of_path {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U₂ s : Set E} {D : E → Submodule ℝ E} (hcov : ∀ x ∈ s, ∃ W : Set E,
      IsOpen W ∧ x ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, PiecewiseHorizontalJoinedIn U₂ D a b)
    {p q : E} (γ : Path p q) (hγ : ∀ t : unitInterval, γ t ∈ s) :
    ∃ (l : ℕ) (_ : 1 ≤ l) (x : Fin (l + 1) → E), x 0 = p ∧ x ⟨l, Nat.lt_succ_self l⟩ = q ∧
      (∀ k : Fin l, ∃ W : Set E, IsOpen W ∧ x k.castSucc ∈ W ∧ x k.succ ∈ W ∧
        (∀ a ∈ W, ∀ b ∈ W, PiecewiseHorizontalJoinedIn U₂ D a b) ∧
        PiecewiseHorizontalJoinedIn U₂ D (x k.castSucc) (x k.succ)) ∧
      PiecewiseHorizontalJoinedIn U₂ D p q := by
  let Cov := {W : Set E // IsOpen W ∧ ∀ a ∈ W, ∀ b ∈ W, PiecewiseHorizontalJoinedIn U₂ D a b}
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun W : Cov ↦ W.2.1.preimage γ.continuous_extend) fun t ht ↦
      let ⟨W, hWo, hxW, hWj⟩ := hcov (γ.extend t) (by rw [γ.extend_apply ht]; exact hγ ⟨t, ht⟩)
      Set.mem_iUnion.mpr ⟨⟨W, hWo, hWj⟩, hxW⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let l : ℕ := n + 1; have hl : 1 ≤ l := Nat.succ_pos n
  let x : Fin (l + 1) → E := fun k ↦ γ.extend ((k : ℝ) / l)
  have hchain : ∀ k : Fin l, ∃ W : Set E, IsOpen W ∧ x k.castSucc ∈ W ∧ x k.succ ∈ W ∧
      (∀ a ∈ W, ∀ b ∈ W, PiecewiseHorizontalJoinedIn U₂ D a b) ∧
      PiecewiseHorizontalJoinedIn U₂ D (x k.castSucc) (x k.succ) := fun k ↦ by
    obtain ⟨W, hW⟩ := hleb ((k : ℝ) / l) ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr k.isLt.le) (Nat.cast_nonneg _)⟩
    refine ⟨W.1, W.2.1, hW (Metric.mem_ball_self hδ), ?_, W.2.2, W.2.2 _
      (hW (Metric.mem_ball_self hδ)) _ ?_⟩ <;> exact hW (Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, Fin.val_succ, Nat.cast_succ, ← sub_div, add_sub_cancel_left,
        abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hl))]; simpa [l] using hn)
  have hjoin : ∀ m (hm : m ≤ l),
      PiecewiseHorizontalJoinedIn U₂ D (x 0) (x ⟨m, Nat.lt_succ_of_le hm⟩) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ .refl (hchain ⟨0, hl⟩).choose_spec.2.2.2.2.mem_left
    | succ m ih => exact fun hm ↦
        (ih (Nat.le_of_succ_le hm)).trans (hchain ⟨m, hm⟩).choose_spec.2.2.2.2
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact ⟨l, hl, x, by simp [x], by simp [x, hl0], hchain, by simpa [x, hl0] using hjoin l le_rfl⟩
/-- Path-connectedness along an open horizontally connected cover yields horizontal joining. -/
theorem piecewiseHorizontalJoinedIn_of_path_openCover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U₂ s : Set E} {D : E → Submodule ℝ E} (hcov : ∀ x ∈ s, ∃ W : Set E,
      IsOpen W ∧ x ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, PiecewiseHorizontalJoinedIn U₂ D a b)
    {p q : E} (γ : Path p q) (hγ : ∀ t : unitInterval, γ t ∈ s) :
    PiecewiseHorizontalJoinedIn U₂ D p q := by
  obtain ⟨_, _, _, _, _, _, h⟩ := exists_chain_piecewiseHorizontalJoinedIn_of_path hcov γ hγ
  exact h
/-- Teleman's local horizontal connectivity in the codimension-one nowhere-involutive regime. -/
theorem thm33_codimOne_local_connectivity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) {r : ℕ∞}
    (hr : 1 ≤ r) {U : Set E} {D : E → Submodule ℝ E} (hD : IsContMDiffDistribution 𝓘(ℝ, E)
      ((r : ℕ∞ω) + 1) (Module.finrank ℝ E - 1) D) (hni : IsNowhereInvolutiveOn U D)
    {U₁ : Set E} (hU₁ : IsOpen U₁) (hU₁U : U₁ ⊆ U) (hU₁_ne : U₁.Nonempty) :
    ∃ U₂ ⊆ U₁, U₂.Nonempty ∧ IsOpen U₂ ∧
      ∀ p ∈ U₂, ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn U₂ D p q :=
  teleman_local_horizontal_connectivity_codimOne hdim hr hD hni hU₁ hU₁U hU₁_ne
/-- Teleman's local horizontal connectivity in the Hörmander bracket-generating regime. -/
theorem thm33_bracketGenerating_local_connectivity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} {D : E → Submodule ℝ E}
    (hD : IsBracketGeneratingOn U D) {U₁ : Set E} (hU₁ : IsOpen U₁) (hU₁U : U₁ ⊆ U)
    (hU₁_ne : U₁.Nonempty) : ∃ U₂ ⊆ U₁, U₂.Nonempty ∧ IsOpen U₂ ∧
      ∀ p ∈ U₂, ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn U₂ D p q :=
  teleman_local_horizontal_connectivity_bracketGenerating hD hU₁ hU₁U hU₁_ne
/-- Combined sharpness witnesses for nowhere non-involutivity, codimension one, and degeneracy. -/
theorem thm33_sharpness_witnesses :
    (∃ D : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 D ∧ ¬ IsInvolutiveDistributionOn
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) D Set.univ ∧ ∀ U₂ ⊆ {p : EuclideanSpace ℝ (Fin 3) | p 0 <
        0}, U₂.Nonempty → IsOpen U₂ → ¬ ∀ p ∈ U₂, ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn
        {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0} D p q) ∧
    (∃ D : EuclideanSpace ℝ (Fin 4) → Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ 2 D ∧ IsNowhereInvolutiveOn
        Set.univ D ∧ (∀ p q : EuclideanSpace ℝ (Fin 4), PiecewiseHorizontalJoinedIn Set.univ D p q →
        p 3 = q 3) ∧ ∀ U₂ : Set (EuclideanSpace ℝ (Fin 4)), U₂.Nonempty → IsOpen U₂ → ¬ ∀ p ∈ U₂,
        ∀ q ∈ U₂, PiecewiseHorizontalJoinedIn Set.univ D p q) ∧
    (∃ D : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      IsContMDiffDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 D ∧ IsNowhereInvolutiveOn
        Set.univ D ∧ (∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 → D p = span ℝ
        {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)}) ∧
        ¬ IsBracketGeneratingOn Set.univ D) :=
  ⟨not_teleman_codimOne_globalNotLocal_witness,
    not_teleman_codimTwo_everywhereNonInvolutive_witness, prop_stepSucc_degeneracyLocus_witness⟩

/-! ### Section 3.3: Subelliptic Heat Kernel and Elliptic Reduction -/
/-- Scaled subelliptic action `t⁻¹ * g(x, x₀, t • τ)` arising from `λ = t • τ`. -/
noncomputable def subellipticScaledAction {n d : ℕ} (g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ) (x x₀ : EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := t⁻¹ * g x x₀ (t • τ)
/-- Evaluation formula for `subellipticScaledAction`. -/
@[simp, grind =] theorem subellipticScaledAction_apply {n d : ℕ} (g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ) (x x₀ : EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    subellipticScaledAction g x x₀ τ t = t⁻¹ * g x x₀ (t • τ) := by rfl
/-- Change-of-variables `λ = t • τ` expressing `subellipticHeatKernel` via
`subellipticScaledAction` for `0 < t`. -/
theorem subellipticHeatKernel_eq_scaledAction_integral {n m : ℕ} {α t : ℝ} (ht : 0 < t)
    (g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    subellipticHeatKernel n m α t g V x x₀ =
      (2 * Real.pi * t) ^ (-α) * t ^ (n - m) *
        ∫ τ : EuclideanSpace ℝ (Fin (n - m)),
          Real.exp (-subellipticScaledAction g x x₀ τ t / 2) * V x x₀ (t • τ) := by
  let E := EuclideanSpace ℝ (Fin (n - m))
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hL_apply (τ : E) : L τ = t • τ := by simp [L]
  have himg : (⇑L) '' Set.univ = Set.univ := Set.eq_univ_iff_forall.mpr fun lam ↦
    ⟨t⁻¹ • lam, Set.mem_univ _, by rw [hL_apply, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  have hinj : Set.InjOn (⇑L) Set.univ := fun a _ b _ hab ↦
    smul_right_injective E ht.ne' (by simpa [hL_apply] using hab)
  have hdet : |L.det| = t ^ (n - m) := by
    change |LinearMap.det (t • (LinearMap.id : E →ₗ[ℝ] E))| = t ^ (n - m)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg ht.le _)]
  rw [subellipticHeatKernel_apply, ← setIntegral_univ, ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun τ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj,
    setIntegral_univ]
  simp only [hdet, hL_apply, smul_eq_mul, integral_const_mul, subellipticScaledAction_apply]
  rw [← mul_assoc]
  congr 2
  ext τ
  rw [show -g x x₀ (t • τ) / (2 * t) = -(t⁻¹ * g x x₀ (t • τ)) / 2 by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring]
/-- For the Euclidean action `g(a, b, λ) = ‖a - b‖ ^ 2 / 2`, `subellipticScaledAction` equals
`quadraticAction` and satisfies the Hamilton–Jacobi PDE for `t ≠ 0`. -/
theorem subellipticScaledAction_euclidean_hamiltonJacobi {n d : ℕ} (t : ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) (τ : EuclideanSpace ℝ (Fin d)) :
    subellipticScaledAction (fun a b (_ : EuclideanSpace ℝ (Fin d)) ↦ ‖a - b‖ ^ 2 / 2)
        x x₀ τ t = quadraticAction t x x₀ ∧
      (t ≠ 0 → deriv (fun s ↦ subellipticScaledAction
        (fun a b (_ : EuclideanSpace ℝ (Fin d)) ↦ ‖a - b‖ ^ 2 / 2) x x₀ τ s) t +
        kineticHamiltonian (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) x
          (fderiv ℝ (fun y ↦ subellipticScaledAction
            (fun a b (_ : EuclideanSpace ℝ (Fin d)) ↦ ‖a - b‖ ^ 2 / 2) y x₀ τ t) x) = 0) := by
  have hact (s : ℝ) (y y₀ : EuclideanSpace ℝ (Fin n)) :
      subellipticScaledAction (fun a b (_ : EuclideanSpace ℝ (Fin d)) ↦ ‖a - b‖ ^ 2 / 2)
        y y₀ τ s = quadraticAction s y y₀ := by
    rw [subellipticScaledAction_apply, quadraticAction_apply, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv]
    ring
  refine ⟨hact t x x₀, fun ht ↦ ?_⟩
  rw [show (fun s ↦ subellipticScaledAction
      (fun a b (_ : EuclideanSpace ℝ (Fin d)) ↦ ‖a - b‖ ^ 2 / 2) x x₀ τ s) =
      fun s ↦ quadraticAction s x x₀ from funext fun s ↦ hact s x x₀,
    show (fun y ↦ subellipticScaledAction
      (fun a b (_ : EuclideanSpace ℝ (Fin d)) ↦ ‖a - b‖ ^ 2 / 2) y x₀ τ t) =
      fun y ↦ quadraticAction t y x₀ from funext fun y ↦ hact t y x₀]
  exact repaired_hamiltonJacobi_quadraticAction ht x x₀
/-- Elliptic `m = n` reduction of `subellipticHeatKernel` (`α = n / 2`). -/
theorem subellipticHeatKernel_elliptic_reduction {n m : ℕ} (hmn : m = n) {α : ℝ}
    (hα : α = (n : ℝ) / 2) {t : ℝ} {g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ lam, g x x₀ lam = ‖x - x₀‖ ^ 2) :
    subellipticHeatKernel n m α t g V x x₀ = euclideanHeatKernel n t x x₀ * V x x₀ 0 :=
  subellipticHeatKernel_eq_euclideanHeatKernel hmn hα hg
/-- Step-two Gaussian Lagrange-multiplier evaluation (`n = 2`, `m = 1`, `α = 1`). -/
theorem subellipticHeatKernel_stepTwo_model {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin 2)) : subellipticHeatKernel 2 1 1 t (fun a b lam ↦ ‖a - b‖ ^ 2 +
      (lam 0) ^ 2) (fun _ _ _ ↦ 1) x x₀ =
    (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t)) :=
  Manifold.subellipticHeatKernel_stepTwo_model ht x x₀

/-! ### Section 4: End-to-End Four-Patient Cohort Integration Witness -/
private noncomputable def cohortPg2v (b : Bool) : PatientGraph 2 Bool :=
  (PatientGraph.ofEventTimes (fun _ : Fin 1 ↦ b) (fun _ ↦ (1 : ℝ)) fun _ _ _ ↦ le_rfl
    ).augmentDemographic b 1 zero_le_one
private noncomputable def cohortPg3v (b : Bool) : PatientGraph 3 Bool :=
  (PatientGraph.ofEventTimes (fun _ : Fin 2 ↦ b) (fun k : Fin 2 ↦ (k.1 : ℝ) + 1) fun _ _ h ↦ by
    linarith [show (_ : ℝ) ≤ _ from Nat.cast_le.mpr h]).augmentDemographic b 2 (by norm_num)
/-- Explicit four-patient cohort (`2` positive `true`, `2` negative `false`). -/
noncomputable def cohortGraphs (i : Fin 4) : Σ n : ℕ, PatientGraph n Bool :=
  if i = 0 then ⟨2, cohortPg2v true⟩ else if i = 1 then ⟨3, cohortPg3v true⟩
  else if i = 2 then ⟨2, cohortPg2v false⟩ else ⟨3, cohortPg3v false⟩
/-- Binary outcome labels for the four-patient cohort (`true` for `0, 1`, `false` for `2, 3`). -/
def cohortLabels (i : Fin 4) : Bool := decide (i.1 < 2)
/-- Definitional equation for `cohortLabels`. -/
theorem cohortLabels_def (i : Fin 4) : cohortLabels i = decide (i.1 < 2) := by rfl
/-- Evaluation formula for `cohortLabels`. -/
@[simp, grind =] theorem cohortLabels_apply (i : Fin 4) :
    cohortLabels i = decide (i.1 < 2) := by rfl
/-- Row-fusion map combining WL, temporal topological, and vertex histogram rows into `ℝ²`. -/
noncomputable def cohortFusedMap (r_wl r_tp r_vh : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  embedVec2 (r_vh 0 * (2 + (r_wl 0 + r_tp 0) / (r_wl 0 + r_tp 0 + 1)))
    (r_vh 2 * (2 + (r_wl 2 + r_tp 2) / (r_wl 2 + r_tp 2 + 1)))
/-- Definitional equation for `cohortFusedMap`. -/
theorem cohortFusedMap_def (r_wl r_tp r_vh : Fin 4 → ℝ) : cohortFusedMap r_wl r_tp r_vh =
    embedVec2 (r_vh 0 * (2 + (r_wl 0 + r_tp 0) / (r_wl 0 + r_tp 0 + 1)))
      (r_vh 2 * (2 + (r_wl 2 + r_tp 2) / (r_wl 2 + r_tp 2 + 1))) := by rfl
/-- Evaluation formula for `cohortFusedMap`. -/
@[simp, grind =] theorem cohortFusedMap_apply (r_wl r_tp r_vh : Fin 4 → ℝ) :
    cohortFusedMap r_wl r_tp r_vh =
      embedVec2 (r_vh 0 * (2 + (r_wl 0 + r_tp 0) / (r_wl 0 + r_tp 0 + 1)))
        (r_vh 2 * (2 + (r_wl 2 + r_tp 2) / (r_wl 2 + r_tp 2 + 1))) := by rfl
/-- Four-patient fused kernel embedding obtained from the three graph-kernel Gram matrices. -/
noncomputable def cohortFusedEmbedding : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fusedKernelEmbedding cohortFusedMap (weisfeilerLehmanGramMatrix 1 cohortGraphs)
    (temporalTopologicalGramMatrix cohortGraphs) (vertexHistogramGramMatrix cohortGraphs)
/-- Definitional equation for `cohortFusedEmbedding`. -/
theorem cohortFusedEmbedding_def : cohortFusedEmbedding = fusedKernelEmbedding cohortFusedMap
    (weisfeilerLehmanGramMatrix 1 cohortGraphs) (temporalTopologicalGramMatrix cohortGraphs)
    (vertexHistogramGramMatrix cohortGraphs) := by rfl
private lemma cohortGraphs_vh_col (b : Bool) (i : Fin 4) :
    vertexHistogramKernel (cohortGraphs i).2 (cohortGraphs (if b then 0 else 2)).2 =
      if b then (if i = 0 then 4 else if i = 1 then 6 else 0)
      else (if i = 2 then 4 else if i = 3 then 6 else 0) := by
  have hvc {n} {pg : PatientGraph n Bool} (c : Bool) (hc : ∀ k, pg.event k = c) :
      vertexCount pg true = (if c then n else 0) ∧
        vertexCount pg false = (if c then 0 else n) := by cases c <;> simp [vertexCount_def, hc]
  have h2 (c) := hvc (pg := cohortPg2v c) c fun k ↦ by fin_cases k <;> rfl
  have h3 (c) := hvc (pg := cohortPg3v c) c fun k ↦ by fin_cases k <;> rfl
  cases b <;> fin_cases i <;>
    simp [cohortGraphs, vertexHistogramKernel_eq_sum, h2, h3] <;> norm_num
private lemma cohortFusedEmbedding_coords :
    ∃ r : Fin 4 → ℝ, (∀ i, 8 ≤ r i) ∧ r 0 < 12 ∧ 12 ≤ r 1 ∧ ∀ i : Fin 4,
      cohortFusedEmbedding i = if i.1 < 2 then embedVec2 (r i) 0 else embedVec2 0 (r i) := by
  let a (i j : Fin 4) : ℝ := weisfeilerLehmanKernel 1 (cohortGraphs i).2 (cohortGraphs j).2 +
    temporalTopologicalKernel (cohortGraphs i).2 (cohortGraphs j).2
  have ha (i j) : 0 ≤ a i j :=
    add_nonneg (weisfeilerLehmanKernel_nonneg 1 _ _) (temporalTopologicalKernel_nonneg _ _)
  have hf {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x / (x + 1) ∧ x / (x + 1) < 1 :=
    ⟨div_nonneg hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  let r : Fin 4 → ℝ := ![4 * (2 + a 0 0 / (a 0 0 + 1)), 6 * (2 + a 1 0 / (a 1 0 + 1)),
    4 * (2 + a 2 2 / (a 2 2 + 1)), 6 * (2 + a 3 2 / (a 3 2 + 1))]
  refine ⟨r, fun i ↦ by fin_cases i <;> dsimp [r] <;> linarith [(hf (ha 0 0)).1,
    (hf (ha 1 0)).1, (hf (ha 2 2)).1, (hf (ha 3 2)).1], by dsimp [r]; linarith [(hf (ha 0 0)).2],
    by dsimp [r]; linarith [(hf (ha 1 0)).1], fun i ↦ ?_⟩
  have h0 j := by simpa using cohortGraphs_vh_col true j
  have h2 j := by simpa using cohortGraphs_vh_col false j
  have hwl i j : weisfeilerLehmanGramMatrix 1 cohortGraphs i j =
      weisfeilerLehmanKernel 1 (cohortGraphs i).2 (cohortGraphs j).2 := by rfl
  have htp i j : temporalTopologicalGramMatrix cohortGraphs i j =
      temporalTopologicalKernel (cohortGraphs i).2 (cohortGraphs j).2 := by rfl
  have hvh i j : vertexHistogramGramMatrix cohortGraphs i j =
      vertexHistogramKernel (cohortGraphs i).2 (cohortGraphs j).2 := by rfl
  rw [cohortFusedEmbedding_def, fusedKernelEmbedding_apply, cohortFusedMap_apply]
  fin_cases i <;> simp [h0, h2, hwl, htp, hvh, r, a]
private lemma norm_embedVec2_eq_of_sq {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖embedVec2 a b‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, ← real_inner_self_eq_norm_sq, inner_embedVec2]; linarith
/-- End-to-end 4-patient witness: PSD Grams, RKHS kernel, cosine=0<euc loss, separation & J>0. -/
theorem cohort_fused_embedding_end_to_end :
    (weisfeilerLehmanGramMatrix 1 cohortGraphs).PosSemidef ∧
      (temporalTopologicalGramMatrix cohortGraphs).PosSemidef ∧
      (vertexHistogramGramMatrix cohortGraphs).PosSemidef ∧
      (gaussianGramMatrix 1 cohortFusedEmbedding).PosSemidef ∧ (∀ i j : Fin 4, RKHS.kernel
        (gaussianHeatKernelRKHS 2 ⟨1, zero_lt_one⟩) (cohortFusedEmbedding i)
        (cohortFusedEmbedding j) 1 = (gaussianGramMatrix 1 cohortFusedEmbedding i j : ℂ)) ∧
      contrastiveLoss 1 cohortLabels (cosineDistanceMatrix cohortFusedEmbedding) = 0 ∧
      0 < contrastiveLoss 1 cohortLabels (euclideanDistanceMatrix cohortFusedEmbedding) ∧
      (∀ i : Fin 4, cohortLabels i = true → (1 / 2 : ℝ) < sigmoidDecision (embedVec2 1 (-1)) 0
        (cohortFusedEmbedding i)) ∧ (∀ i : Fin 4, cohortLabels i = false →
        sigmoidDecision (embedVec2 1 (-1)) 0 (cohortFusedEmbedding i) < 1 / 2) ∧ 0 <
      unifiedObjective 1 cohortLabels (cosineDistanceMatrix cohortFusedEmbedding)
        (fun i ↦ sigmoidDecision (embedVec2 1 (-1)) 0 (cohortFusedEmbedding i)) := by
  obtain ⟨r, hr_lo, hr0, hr1, he⟩ := cohortFusedEmbedding_coords
  have hr_pos (i : Fin 4) : 0 < r i := lt_of_lt_of_le (by norm_num) (hr_lo i)
  have hcos_ray {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      cosineDistance (embedVec2 a 0) (embedVec2 b 0) = 0 ∧
        cosineDistance (embedVec2 0 a) (embedVec2 0 b) = 0 := by
    constructor <;> [rw [cosineDistance_def, inner_embedVec2,
      norm_embedVec2_eq_of_sq ha.le (by ring), norm_embedVec2_eq_of_sq hb.le (by ring)];
      rw [cosineDistance_def, inner_embedVec2, norm_embedVec2_eq_of_sq ha.le (by ring),
        norm_embedVec2_eq_of_sq hb.le (by ring)]] <;> simp [div_self (mul_pos ha hb).ne']
  have hcos0 : contrastiveLoss 1 cohortLabels (cosineDistanceMatrix cohortFusedEmbedding) = 0 := by
    rw [contrastiveLoss_eq_zero_iff (by decide) 1 cohortLabels (cosineDistanceMatrix_nonneg _)]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    all_goals simp only [cohortLabels_apply, ne_eq, decide_eq_decide] at hij
    all_goals rw [cosineDistanceMatrix_apply, he i, he j]
    · by_cases hi : i.1 < 2
      · simpa [hi, hij.mp hi] using (hcos_ray (hr_pos i) (hr_pos j)).1
      · simpa [hi, mt hij.mpr hi] using (hcos_ray (hr_pos i) (hr_pos j)).2
    · by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;> first
        | exact absurd (iff_of_true hi hj) hij | exact absurd (iff_of_false hi hj) hij
        | simp [hi, hj, cosineDistance_def, inner_embedVec2]
  have heuc_pos :
      0 < contrastiveLoss 1 cohortLabels (euclideanDistanceMatrix cohortFusedEmbedding) := by
    refine lt_of_le_of_ne (contrastiveLoss_euclideanDistanceMatrix_nonneg _ _ _) fun h0 ↦ ?_
    have hsame := ((contrastiveLoss_euclideanDistanceMatrix_eq_zero_iff (by decide) 1
      cohortLabels cohortFusedEmbedding).mp h0.symm).1 0 1 rfl
    have hin := congrArg (fun v ↦ ⟪embedVec2 1 0, v⟫_ℝ) (by simpa [he] using hsame)
    simp only [inner_embedVec2] at hin; linarith [hr0, hr1]
  have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
  refine ⟨posSemidef_weisfeilerLehmanGramMatrix 1 cohortGraphs,
    posSemidef_temporalTopologicalGramMatrix cohortGraphs,
    posSemidef_vertexHistogramGramMatrix cohortGraphs,
    posSemidef_gaussianGramMatrix zero_lt_one cohortFusedEmbedding,
    fun i j ↦ by rw [gaussianHeatKernelRKHS_kernel_apply, gaussianGramMatrix_apply], hcos0,
    heuc_pos, fun i hi ↦ ?_, fun i hi ↦ ?_, by
      rw [unifiedObjective_def, hcos0, zero_add]; exact binaryCrossEntropyLoss_pos (by decide)
        cohortLabels (fun i ↦ sigmoidDecision_pos _ _ _) (fun i ↦ sigmoidDecision_lt_one _ _ _)⟩
  all_goals
    rw [hhalf, sigmoidDecision_def, add_zero, he i]
    simp only [cohortLabels_apply, decide_eq_true_eq, decide_eq_false_iff_not] at hi
    exact Real.sigmoid_lt (by simp [hi, inner_embedVec2]; linarith [hr_pos i])

end Papers.arxiv_2102_02446
