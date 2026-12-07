module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Trace.Prod

/-!
# Linear-Flow Liouville Determinants, Transverse Switching Jacobians, and Codimension-Two Null Sets

This module develops the calculus, linear-algebraic, and Haar-measure tools underlying the
piecewise-linear agent flow and Jacobian analysis in Sections 3 and 4 of
Benedetto–Caglioti–Rossi (arXiv:2110.08099v2):

1. **Rank-one determinant (`det_id_add_smulRight`, `clm_det_id_add_smulRight`)**: the determinant
   of a rank-one perturbation of the identity $\det(I + v \otimes \varphi) = 1 + \varphi(v)$.
2. **Liouville determinant and Haar pushforward for operator exponentials**:
   $\det(\exp(A)) = \exp(\mathrm{tr}(A))$ and $\det(\exp(t A)) = \exp(t\,\mathrm{tr}(A))$ for
   continuous linear endomorphisms on finite-dimensional real normed spaces, together with exact
   Haar-measure image and pushforward scaling, invertibility via $\exp(-A)$, and time-space strict
   Fréchet derivatives of $(t, x) \mapsto \exp(t A) x$.
3. **Trace and Liouville ODE for damped velocity coupling**: exact trace formulas on general
   phase-space products $E \times E$, general $N$-agent velocity spaces $(\mathrm{Fin}\ N \to F)$,
   and concrete Euclidean phase space
   $(\mathrm{Fin}\ N \to \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d))^2$, yielding
   $\mathrm{tr}(T) = -\frac{d}{N} \sum_{i} \sum_{j \neq i} w_{ij}$ and the Jacobian ODE.
4. **Transverse switching time and saltation Jacobian**: implicit-function construction and
   uniqueness of the local switching time $\tau(z)$ across $\{h = 0\}$ when $dh(F_1) \neq 0$,
   strict Fréchet differentiability of the switched flow
   $\Phi(z) = \Phi_2(t - \tau(z), \Phi_1(\tau(z), z))$, the general saltation determinant formula
   $\det(D\Phi(z_0)) = \frac{dh(F_2)}{dh(F_1)} \det(D_w \Phi_2) \det(D_z \Phi_1)$, and Jacobian
   continuity when $dh(F_1) = dh(F_2)$ (in particular for linear exponential flows).
5. **Codimension-two null sets and flow pullbacks**: countable $C^1$ implicit-function charts for
   regular zero loci $\{z \in U \mid G(z) = 0\}$ of maps $G : E \to \mathbb{R} \times \mathbb{R}$,
   Haar nullity of such loci, and Haar nullity of initial states whose trajectories hit either a
   regular codimension-two zero locus or a linear subspace of codimension at least two.

## Main declarations

* Rank-one determinant: `det_id_add_smulRight`, `clm_det_id_add_smulRight`.
* Operator exponential calculus, Liouville determinant, and Haar scaling:
  `expContinuousLinearEquiv`, `exp_neg_apply_exp_apply`, `exp_apply_exp_neg_apply`,
  `preimage_exp_continuousLinearMap_eq_image_exp_neg`, `hasStrictDerivAt_exp_smul_apply`,
  `hasDerivAt_exp_smul_apply`, `hasStrictFDerivAt_exp_smul_apply`, `continuousLinearMap_det_exp`,
  `continuousLinearMap_det_exp_smul`, `hasDerivAt_det_exp_smul`,
  `volume_image_exp_continuousLinearMap`, `measure_map_exp_continuousLinearMap`.
* Damped velocity-coupling trace and Jacobian ODE:
  `phaseSpaceSecondOrderLin`, `trace_phaseSpaceSecondOrderLin`, `dampedVelocityCouplingLin`,
  `trace_dampedVelocityCouplingLin`, `trace_phaseSpaceDampedCouplingLin`, `agentLinearFieldCLM`,
  `trace_agentLinearFieldCLM`, `det_exp_smul_agentLinearFieldCLM`,
  `hasDerivAt_det_exp_smul_agentLinearFieldCLM`.
* Transverse switching time and Jacobian:
  `exists_switchingTime_hasStrictFDerivAt`, `hasStrictFDerivAt_switchingTime_of_eventually_zero`,
  `hasStrictFDerivAt_switchedFlow`, `det_fderiv_switchedFlow_saltation`,
  `det_fderiv_switchedFlow_eq`, `abs_det_fderiv_switchedFlow_eq`, `abs_det_fderiv_switchedExp_eq`.
* Codimension-two null-measure and flow-hitting lemmas:
  `addHaar_image_differentiableOn_prod_subspace_eq_zero`,
  `addHaar_codimTwo_zeroSet_countable_charts`, `addHaar_codimTwo_zeroSet_eq_zero`,
  `addHaar_flow_hitting_codimTwo_zeroSet_eq_zero`, `addHaar_flow_hitting_subspace_eq_zero`.

## Source correspondence

* Section 3 (``, ``, ``):
  `Papers.arxiv_2110_08099.det_id_add_smulRight`,
  `Papers.arxiv_2110_08099.clm_det_id_add_smulRight`,
  `Papers.arxiv_2110_08099.continuousLinearMap_det_exp`,
  `Papers.arxiv_2110_08099.continuousLinearMap_det_exp_smul`,
  `Papers.arxiv_2110_08099.volume_image_exp_continuousLinearMap`,
  `Papers.arxiv_2110_08099.measure_map_exp_continuousLinearMap`,
  `Papers.arxiv_2110_08099.hasDerivAt_exp_smul_apply`,
  `Papers.arxiv_2110_08099.trace_agentLinearFieldCLM`,
  `Papers.arxiv_2110_08099.det_exp_smul_agentLinearFieldCLM`,
  `Papers.arxiv_2110_08099.hasDerivAt_det_exp_smul_agentLinearFieldCLM`,
  `Papers.arxiv_2110_08099.exists_switchingTime_hasStrictFDerivAt`,
  `Papers.arxiv_2110_08099.abs_det_fderiv_switchedFlow_eq`,
  `Papers.arxiv_2110_08099.abs_det_fderiv_switchedExp_eq`.
* Section 3 (``, ``, ``):
  `Papers.arxiv_2110_08099.addHaar_image_differentiableOn_prod_subspace_eq_zero`,
  `Papers.arxiv_2110_08099.addHaar_codimTwo_zeroSet_countable_charts`,
  `Papers.arxiv_2110_08099.addHaar_codimTwo_zeroSet_eq_zero`,
  `Papers.arxiv_2110_08099.addHaar_flow_hitting_codimTwo_zeroSet_eq_zero`,
  `Papers.arxiv_2110_08099.addHaar_flow_hitting_subspace_eq_zero`.
* Section 4 (``):
  `Papers.arxiv_2110_08099.continuousLinearMap_det_exp_smul`,
  `Papers.arxiv_2110_08099.measure_map_exp_continuousLinearMap`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2110_08099

/-! ### 1. Rank-One Determinant Perturbation -/

/-- Determinant of a rank-one perturbation of the identity on a finite free module:
$\det(\mathrm{id} + \varphi.\mathrm{smulRight}(v)) = 1 + \varphi(v)$. -/
theorem det_id_add_smulRight {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] (φ : E →ₗ[R] R) (v : E) :
    LinearMap.det (LinearMap.id + φ.smulRight v) = 1 + φ v := by
  have hfac : LinearMap.id + φ.smulRight v = 1 + (LinearMap.toSpanSingleton R E v).comp φ := by
    ext x; simp
  rw [hfac, LinearMap.det_one_add_comp_comm]
  simp

/-- Determinant of a continuous rank-one perturbation of the identity on a finite-dimensional
normed vector space: $\det(\mathrm{id} + \varphi.\mathrm{smulRight}(v)) = 1 + \varphi(v)$. -/
theorem clm_det_id_add_smulRight {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (φ : E →L[𝕜] 𝕜) (v : E) :
    (ContinuousLinearMap.id 𝕜 E + φ.smulRight v).det = 1 + φ v :=
  det_id_add_smulRight φ.toLinearMap v

/-! ### 2. Liouville Determinant, Haar Pushforward, and Derivatives of Operator Exponentials -/
section OperatorExponentialComplete
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem mem_eball_expSeries (B : E →L[ℝ] E) :
    B ∈ Metric.eball (0 : E →L[ℝ] E) (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius :=
  (NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _

/-- Applying $\exp(-A)$ after $\exp(A)$ recovers the original vector. -/
@[simp]
theorem exp_neg_apply_exp_apply (A : E →L[ℝ] E) (x : E) :
    NormedSpace.exp (-A) (NormedSpace.exp A x) = x := by
  have hmul : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl A).neg_left
      (mem_eball_expSeries (-A)) (mem_eball_expSeries A), neg_add_cancel, NormedSpace.exp_zero]
  exact DFunLike.congr_fun hmul x

/-- Applying $\exp(A)$ after $\exp(-A)$ recovers the original vector. -/
@[simp]
theorem exp_apply_exp_neg_apply (A : E →L[ℝ] E) (x : E) :
    NormedSpace.exp A (NormedSpace.exp (-A) x) = x := by
  have hmul : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl A).neg_right
      (mem_eball_expSeries A) (mem_eball_expSeries (-A)), add_neg_cancel, NormedSpace.exp_zero]
  exact DFunLike.congr_fun hmul x

/-- The continuous linear automorphism $\exp(A) : E \simeq_L E$ with inverse $\exp(-A)$. -/
def expContinuousLinearEquiv (A : E →L[ℝ] E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (NormedSpace.exp A) (NormedSpace.exp (-A))
    (exp_neg_apply_exp_apply A) (exp_apply_exp_neg_apply A)

@[simp]
theorem expContinuousLinearEquiv_apply (A : E →L[ℝ] E) (x : E) :
    expContinuousLinearEquiv A x = NormedSpace.exp A x := rfl

@[simp]
theorem expContinuousLinearEquiv_symm_apply (A : E →L[ℝ] E) (x : E) :
    (expContinuousLinearEquiv A).symm x = NormedSpace.exp (-A) x := rfl

/-- The preimage of a set under $\exp(A)$ equals its image under $\exp(-A)$. -/
theorem preimage_exp_continuousLinearMap_eq_image_exp_neg (A : E →L[ℝ] E) (s : Set E) :
    (fun x ↦ NormedSpace.exp A x) ⁻¹' s = (fun x ↦ NormedSpace.exp (-A) x) '' s := by
  ext x
  constructor
  · exact fun hx ↦ ⟨NormedSpace.exp A x, hx, exp_neg_apply_exp_apply A x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, exp_apply_exp_neg_apply] using hy

/-- Strict time derivative of the orbit $s \mapsto \exp(s A) x$ at time $t$. -/
theorem hasStrictDerivAt_exp_smul_apply (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasStrictDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) x)
      (A (NormedSpace.exp (t • A) x)) t :=
  (ContinuousLinearMap.apply ℝ E x).hasStrictFDerivAt.comp_hasStrictDerivAt t
    (hasStrictDerivAt_exp_smul_const' A t)

/-- Time derivative of the linear flow orbit $s \mapsto \exp(s A) x$:
$\frac{d}{ds}\big|_{s = t} \exp(s A) x = A(\exp(t A) x)$. -/
theorem hasDerivAt_exp_smul_apply (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) x) (A (NormedSpace.exp (t • A) x)) t :=
  (hasStrictDerivAt_exp_smul_apply A x t).hasDerivAt

/-- Joint strict Fréchet derivative of the linear flow $(s, y) \mapsto \exp(s A) y$ at $(t, x)$,
expressed in semigroup form $(\delta s, \delta x) \mapsto \exp(t A)(\delta x + \delta s \cdot A x)$.
-/
theorem hasStrictFDerivAt_exp_smul_apply (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    HasStrictFDerivAt (fun p : ℝ × E ↦ NormedSpace.exp (p.1 • A) p.2)
      ((NormedSpace.exp (t • A)).comp
        (ContinuousLinearMap.snd ℝ ℝ E + (ContinuousLinearMap.fst ℝ ℝ E).smulRight (A x)))
      (t, x) := by
  have h1 := (hasStrictFDerivAt_exp_smul_const ℝ A t).comp (t, x)
    (ContinuousLinearMap.fst ℝ ℝ E).hasStrictFDerivAt
  have h2 := (ContinuousLinearMap.snd ℝ ℝ E).hasStrictFDerivAt (x := (t, x))
  refine ((isBoundedBilinearMap_apply.hasStrictFDerivAt (NormedSpace.exp (t • A), x)).comp
    (t, x) (h1.prodMk h2)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_)
  change NormedSpace.exp (t • A) dx + ((NormedSpace.exp (t • A) • (dt • A)) x) =
    NormedSpace.exp (t • A) (dx + dt • A x)
  rw [map_add, map_smul]
  congr 1
  change (NormedSpace.exp (t • A) * (dt • A)) x = dt • NormedSpace.exp (t • A) (A x)
  rw [mul_smul_comm]
  rfl

end OperatorExponentialComplete

section OperatorExponentialFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Liouville determinant formula for a continuous linear operator exponential**:
$\det(\exp(A)) = \exp(\mathrm{tr}(A))$. -/
theorem continuousLinearMap_det_exp (A : E →L[ℝ] E) :
    (NormedSpace.exp A).toLinearMap.det = Real.exp (LinearMap.trace ℝ E A.toLinearMap) := by
  let b := Module.finBasis ℝ E
  let φ : (E →L[ℝ] E) →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      { toFun := ContinuousLinearMap.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
  have hcont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hexp : φ (NormedSpace.exp A) = NormedSpace.exp (φ A) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) φ hcont A (mem_eball_expSeries A)
  have hdet : (NormedSpace.exp A).toLinearMap.det = (φ (NormedSpace.exp A)).det :=
    (LinearMap.det_toMatrix b (NormedSpace.exp A).toLinearMap).symm
  rw [hdet, hexp, Matrix.det_exp, ← Real.exp_eq_exp_ℝ]
  exact congrArg Real.exp (LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap).symm

/-- **Liouville determinant formula for a time-scaled operator exponential**:
$\det(\exp(t A)) = \exp(t\,\mathrm{tr}(A))$. -/
theorem continuousLinearMap_det_exp_smul (t : ℝ) (A : E →L[ℝ] E) :
    (NormedSpace.exp (t • A)).toLinearMap.det =
      Real.exp (t * LinearMap.trace ℝ E A.toLinearMap) := by
  rw [continuousLinearMap_det_exp, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Differential form of Liouville's identity:
$\frac{d}{ds}\big|_{s = t} \det(\exp(s A)) = \mathrm{tr}(A) \det(\exp(t A))$. -/
theorem hasDerivAt_det_exp_smul (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).toLinearMap.det)
      (LinearMap.trace ℝ E A.toLinearMap * (NormedSpace.exp (t • A)).toLinearMap.det) t := by
  simp_rw [continuousLinearMap_det_exp_smul]
  have hlin : HasDerivAt (fun s : ℝ ↦ s * LinearMap.trace ℝ E A.toLinearMap)
      (LinearMap.trace ℝ E A.toLinearMap) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (LinearMap.trace ℝ E A.toLinearMap)
  exact hlin.exp.congr_deriv (mul_comm _ _)

end OperatorExponentialFiniteDim

section OperatorExponentialHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Haar volume scaling under an operator exponential**:
$\mu(\exp(A)(s)) = \exp(\mathrm{tr}(A)) \mu(s)$ for every additive Haar measure $\mu$. -/
theorem volume_image_exp_continuousLinearMap (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E →L[ℝ] E) (s : Set E) :
    μ ((fun x ↦ NormedSpace.exp A x) '' s) =
      ENNReal.ofReal (Real.exp (LinearMap.trace ℝ E A.toLinearMap)) * μ s := by
  rw [show (fun x ↦ NormedSpace.exp A x) = ⇑(NormedSpace.exp A) from rfl,
    Measure.addHaar_image_continuousLinearMap μ (NormedSpace.exp A) s]
  change ENNReal.ofReal |(NormedSpace.exp A).toLinearMap.det| * μ s = _
  rw [continuousLinearMap_det_exp, abs_of_pos (Real.exp_pos _)]

/-- **Haar pushforward under an operator exponential**:
$\mu.\mathrm{map}(\exp(A)) = \exp(-\mathrm{tr}(A)) \cdot \mu$ for every additive Haar measure
$\mu$. -/
theorem measure_map_exp_continuousLinearMap (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E →L[ℝ] E) :
    μ.map (fun x ↦ NormedSpace.exp A x) =
      ENNReal.ofReal (Real.exp (-LinearMap.trace ℝ E A.toLinearMap)) • μ := by
  have hdet : LinearMap.det (NormedSpace.exp A).toLinearMap ≠ 0 := by
    rw [continuousLinearMap_det_exp]
    exact Real.exp_ne_zero _
  change Measure.map (NormedSpace.exp A).toLinearMap μ = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet, continuousLinearMap_det_exp,
    ← Real.exp_neg, abs_of_pos (Real.exp_pos _)]

end OperatorExponentialHaar

/-! ### 3. Trace and Liouville Formula for Damped Velocity Coupling -/

section DampedCouplingTrace

/-- Block second-order linear map $(X, V) \mapsto (V, L V)$ on a product phase space $E \times E$.
-/
def phaseSpaceSecondOrderLin {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (L : E →ₗ[R] E) : (E × E) →ₗ[R] E × E :=
  (LinearMap.snd R E E).prod (L.comp (LinearMap.snd R E E))

/-- Defining equation for `phaseSpaceSecondOrderLin`. -/
theorem phaseSpaceSecondOrderLin_def {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (L : E →ₗ[R] E) :
    phaseSpaceSecondOrderLin L = (LinearMap.snd R E E).prod (L.comp (LinearMap.snd R E E)) := rfl

@[simp]
theorem phaseSpaceSecondOrderLin_apply {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (L : E →ₗ[R] E) (p : E × E) :
    phaseSpaceSecondOrderLin L p = (p.2, L p.2) := rfl

/-- On a finite free module $E$, the second-order phase-space operator $(X, V) \mapsto (V, L V)$
has trace equal to $\mathrm{tr}(L)$. -/
theorem trace_phaseSpaceSecondOrderLin {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] (L : E →ₗ[R] E) :
    LinearMap.trace R (E × E) (phaseSpaceSecondOrderLin L) = LinearMap.trace R E L := by
  have hblk : phaseSpaceSecondOrderLin L =
      LinearMap.prodMap (0 : E →ₗ[R] E) L +
        LinearMap.inl R E E ∘ₗ LinearMap.id ∘ₗ LinearMap.snd R E E :=
    LinearMap.ext fun ⟨x, v⟩ ↦ Prod.ext (by simp) (by simp)
  rw [hblk, LinearMap.trace_prodMap_add_inl_comp_snd, map_zero, zero_add]

/-- Linear velocity-alignment operator on $N$-agent velocity space $\mathrm{Fin}\ N \to F$ with
weights $w_{ij}$: $(L V)_i = N^{-1} \sum_j w_{ij} (V_j - V_i)$. -/
def dampedVelocityCouplingLin {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (w : Fin N → Fin N → ℝ) : (Fin N → F) →ₗ[ℝ] (Fin N → F) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, ∑ j : Fin N,
    w i j • (LinearMap.single ℝ (fun _ : Fin N ↦ F) i ∘ₗ
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) j -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) i))

/-- Defining equation for `dampedVelocityCouplingLin`. -/
theorem dampedVelocityCouplingLin_def {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (w : Fin N → Fin N → ℝ) :
    dampedVelocityCouplingLin (F := F) w =
      (N : ℝ)⁻¹ • ∑ i : Fin N, ∑ j : Fin N,
        w i j • (LinearMap.single ℝ (fun _ : Fin N ↦ F) i ∘ₗ
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) j -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) i)) := rfl

@[simp]
theorem dampedVelocityCouplingLin_apply {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (w : Fin N → Fin N → ℝ) (V : Fin N → F) (i : Fin N) :
    dampedVelocityCouplingLin w V i = (N : ℝ)⁻¹ • ∑ j : Fin N, w i j • (V j - V i) := by
  rw [dampedVelocityCouplingLin_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.sub_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single, Pi.smul_apply,
    Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Pi.single_eq_of_ne hbi.symm, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Trace of the $N$-agent velocity-alignment operator on $\mathrm{Fin}\ N \to F$ for any finite
free real module $F$:
$\mathrm{tr}(L) = -\mathrm{finrank}_{\mathbb{R}}(F) \cdot N^{-1} \sum_i \sum_{j \neq i} w_{ij}$,
independent of the diagonal entries $w_{ii}$. -/
theorem trace_dampedVelocityCouplingLin {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module.Free ℝ F] [Module.Finite ℝ F] {N : ℕ} (w : Fin N → Fin N → ℝ) :
    LinearMap.trace ℝ (Fin N → F) (dampedVelocityCouplingLin (F := F) w) =
      -(Module.finrank ℝ F : ℝ) * (N : ℝ)⁻¹ *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j := by
  have hterm (i j : Fin N) :
      LinearMap.trace ℝ (Fin N → F)
        (LinearMap.single ℝ (fun _ : Fin N ↦ F) i ∘ₗ
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) j -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) i)) =
        if j = i then 0 else -(Module.finrank ℝ F : ℝ) := by
    rw [LinearMap.trace_comp_comm']
    by_cases hji : j = i
    · subst hji; simp
    · have hcomp :
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) j -
              LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ F) i) ∘ₗ
            LinearMap.single ℝ (fun _ : Fin N ↦ F) i = -LinearMap.id := by
        refine LinearMap.ext fun v ↦ ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
          LinearMap.coe_proj, Function.eval, LinearMap.coe_single, Pi.single_eq_of_ne hji,
          Pi.single_eq_same, zero_sub, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
      rw [ite_eq_right hji, hcomp, map_neg, LinearMap.trace_id]
  rw [dampedVelocityCouplingLin_def, map_smul, map_sum]
  simp_rw [map_sum, map_smul, hterm, smul_eq_mul]
  have hinner (i : Fin N) :
      (∑ j : Fin N, w i j * if j = i then 0 else -(Module.finrank ℝ F : ℝ)) =
        (∑ j ∈ Finset.univ.erase i, w i j) * (-(Module.finrank ℝ F : ℝ)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, mul_zero, add_zero]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  simp_rw [hinner, ← Finset.sum_mul]
  ring

/-- Trace of the phase-space second-order operator $(X, V) \mapsto (V, L V)$ on
$(\mathrm{Fin}\ N \to F) \times (\mathrm{Fin}\ N \to F)$. -/
theorem trace_phaseSpaceDampedCouplingLin {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module.Free ℝ F] [Module.Finite ℝ F] {N : ℕ} (w : Fin N → Fin N → ℝ) :
    LinearMap.trace ℝ ((Fin N → F) × (Fin N → F))
      (phaseSpaceSecondOrderLin (dampedVelocityCouplingLin (F := F) w)) =
      -(Module.finrank ℝ F : ℝ) * (N : ℝ)⁻¹ *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j := by
  rw [trace_phaseSpaceSecondOrderLin, trace_dampedVelocityCouplingLin]

/-- Continuous linear phase-space generator $(X, V) \mapsto (V, L V)$ on Euclidean $N$-agent phase
space $(\mathrm{Fin}\ N \to \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d))^2$ for fixed
interaction weights $w_{ij}$. -/
def agentLinearFieldCLM {N d : ℕ} (w : Fin N → Fin N → ℝ) :
    ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →L[ℝ]
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  (phaseSpaceSecondOrderLin
    (dampedVelocityCouplingLin (F := EuclideanSpace ℝ (Fin d)) w)).toContinuousLinearMap

/-- Defining equation for `agentLinearFieldCLM`. -/
theorem agentLinearFieldCLM_def {N d : ℕ} (w : Fin N → Fin N → ℝ) :
    agentLinearFieldCLM (d := d) w =
      (phaseSpaceSecondOrderLin
        (dampedVelocityCouplingLin (F := EuclideanSpace ℝ (Fin d)) w)).toContinuousLinearMap :=
  rfl

@[simp]
theorem agentLinearFieldCLM_apply {N d : ℕ} (w : Fin N → Fin N → ℝ)
    (p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    agentLinearFieldCLM (d := d) w p =
      (p.2, fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, w i j • (p.2 j - p.2 i)) := by
  ext i k <;> simp [agentLinearFieldCLM_def]

/-- Exact trace of the $N$-agent Cucker–Smale linear generator on Euclidean phase space:
$\mathrm{tr}(T) = -\frac{d}{N} \sum_i \sum_{j \neq i} w_{ij}$. -/
theorem trace_agentLinearFieldCLM {N d : ℕ} (w : Fin N → Fin N → ℝ) :
    LinearMap.trace ℝ
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
      (agentLinearFieldCLM (d := d) w).toLinearMap =
      -(d : ℝ) * (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j := by
  change LinearMap.trace ℝ _
    (phaseSpaceSecondOrderLin (dampedVelocityCouplingLin (F := EuclideanSpace ℝ (Fin d)) w)) = _
  rw [trace_phaseSpaceDampedCouplingLin, finrank_euclideanSpace_fin]

/-- Exact Jacobian determinant of the $N$-agent linear flow $\exp(t T)$ on Euclidean phase space.
-/
theorem det_exp_smul_agentLinearFieldCLM {N d : ℕ} (w : Fin N → Fin N → ℝ) (t : ℝ) :
    (NormedSpace.exp (t • agentLinearFieldCLM (d := d) w)).toLinearMap.det =
      Real.exp (-(d : ℝ) * (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j) * t) := by
  rw [continuousLinearMap_det_exp_smul, trace_agentLinearFieldCLM]
  ring_nf

/-- Liouville ODE for the Jacobian determinant $J(t) = \det(\exp(t T))$ of the $N$-agent linear
flow: $J'(t) = -\left(\frac{d}{N} \sum_i \sum_{j \neq i} w_{ij}\right) J(t)$. -/
theorem hasDerivAt_det_exp_smul_agentLinearFieldCLM {N d : ℕ} (w : Fin N → Fin N → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (NormedSpace.exp (s • agentLinearFieldCLM (d := d) w)).toLinearMap.det)
      (-((d : ℝ) * (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j) *
        (NormedSpace.exp (t • agentLinearFieldCLM (d := d) w)).toLinearMap.det) t := by
  simpa only [trace_agentLinearFieldCLM, neg_mul] using
    hasDerivAt_det_exp_smul (agentLinearFieldCLM (d := d) w) t

end DampedCouplingTrace

/-! ### 4. Transverse Switching Time, Strict Derivative, and Saltation Jacobian -/

section TransverseSwitching

section CompleteSpaceSwitching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Implicit switching time under transversality.** If $\Phi_1(\tau_0, z_0)$ lies on $\{h = 0\}$
and the normal velocity $dh(D\Phi_1(1, 0))$ is nonzero, then there exists a locally unique
switching time $\tau : E \to \mathbb{R}$ near $z_0$ satisfying $h(\Phi_1(\tau(z), z)) = 0$,
$\tau(z_0) = \tau_0$, and strict Fréchet derivative
$D\tau(z_0) = -(dh(F_1))^{-1} (dh \circ D_z \Phi_1)$. -/
theorem exists_switchingTime_hasStrictFDerivAt {Φ₁ : ℝ × E → E} {h : E → ℝ}
    {DΦ₁ : ℝ × E →L[ℝ] E} {dh : E →L[ℝ] ℝ} {τ₀ : ℝ} {z₀ : E}
    (hz : h (Φ₁ (τ₀, z₀)) = 0) (hΦ₁ : HasStrictFDerivAt Φ₁ DΦ₁ (τ₀, z₀))
    (hh : HasStrictFDerivAt h dh (Φ₁ (τ₀, z₀))) (htrans : dh (DΦ₁ (1, 0)) ≠ 0) :
    ∃ (τ : E → ℝ) (U : Set E) (ε : ℝ),
      IsOpen U ∧ z₀ ∈ U ∧ 0 < ε ∧ τ z₀ = τ₀ ∧
      (∀ z ∈ U, |τ z - τ₀| < ε ∧ h (Φ₁ (τ z, z)) = 0) ∧
      (∀ z ∈ U, ∀ s : ℝ, |s - τ₀| < ε → h (Φ₁ (s, z)) = 0 → s = τ z) ∧
      HasStrictFDerivAt τ
        (-(dh (DΦ₁ (1, 0)))⁻¹ • (dh.comp (DΦ₁.comp (ContinuousLinearMap.inr ℝ ℝ E)))) z₀ := by
  let c : ℝ := dh (DΦ₁ (1, 0))
  let L₁ : E →L[ℝ] E := DΦ₁.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let Ψ : ℝ × E → ℝ × E := fun p ↦ (h (Φ₁ p), p.2)
  let DΨ_fwd : ℝ × E →L[ℝ] ℝ × E := (dh.comp DΦ₁).prod (ContinuousLinearMap.snd ℝ ℝ E)
  let DΨ_inv : ℝ × E →L[ℝ] ℝ × E :=
    (c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ E -
        (dh.comp L₁).comp (ContinuousLinearMap.snd ℝ ℝ E))).prod
      (ContinuousLinearMap.snd ℝ ℝ E)
  have hdecomp (dt : ℝ) (dz : E) : DΦ₁ (dt, dz) = dt • DΦ₁ (1, 0) + L₁ dz := by
    conv_lhs => rw [show (dt, dz) = dt • ((1 : ℝ), (0 : E)) + (0, dz) by simp]
    rw [map_add, map_smul]; rfl
  have hleft_lin (p : ℝ × E) : DΨ_inv (DΨ_fwd p) = p := by
    rcases p with ⟨dt, dz⟩
    refine Prod.ext ?_ rfl
    change c⁻¹ * (dh (DΦ₁ (dt, dz)) - dh (L₁ dz)) = dt
    rw [hdecomp dt dz, map_add, map_smul, smul_eq_mul, add_sub_cancel_right]
    field_simp [c, htrans]; dsimp only [c]; ring
  have hright_lin (q : ℝ × E) : DΨ_fwd (DΨ_inv q) = q := by
    rcases q with ⟨u, w⟩
    refine Prod.ext ?_ rfl
    change dh (DΦ₁ (c⁻¹ * (u - dh (L₁ w)), w)) = u
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
    field_simp [c, htrans]; dsimp only [c]; ring
  let DΨe : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    ContinuousLinearEquiv.equivOfInverse DΨ_fwd DΨ_inv hleft_lin hright_lin
  have hΨ_strict : HasStrictFDerivAt Ψ (DΨe : ℝ × E →L[ℝ] ℝ × E) (τ₀, z₀) :=
    (hh.comp (τ₀, z₀) hΦ₁).prodMk (ContinuousLinearMap.snd ℝ ℝ E).hasStrictFDerivAt
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  let g : ℝ × E → ℝ × E := hΨ_strict.localInverse Ψ DΨe (τ₀, z₀)
  let τ : E → ℝ := fun z ↦ (g (0, z)).1
  have hΨ₀ : Ψ (τ₀, z₀) = (0, z₀) := Prod.ext hz rfl
  have hτ₀ : τ z₀ = τ₀ := congrArg Prod.fst (hΨ₀ ▸ hΨ_strict.localInverse_apply_image)
  have hτ_strict : HasStrictFDerivAt τ (-(c⁻¹) • (dh.comp L₁)) z₀ := by
    have hg_strict : HasStrictFDerivAt g (DΨe.symm : ℝ × E →L[ℝ] ℝ × E) (0, z₀) :=
      hΨ₀ ▸ hΨ_strict.to_localInverse
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ E).hasStrictFDerivAt.comp z₀
      (hg_strict.comp z₀ (ContinuousLinearMap.inr ℝ ℝ E).hasStrictFDerivAt)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
    change c⁻¹ * (0 - dh (L₁ dz)) = -c⁻¹ * dh (L₁ dz); ring
  have hsrc_nhds : e.source ∈ 𝓝 (τ₀, z₀) :=
    e.open_source.mem_nhds hΨ_strict.mem_toOpenPartialHomeomorph_source
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsrc_nhds
  obtain ⟨V₁, hV₁, U₁, hU₁, hVU_sub⟩ := hsrc_nhds
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hV₁
  obtain ⟨U₂, hU₂_sub, hU₂_open, hz₀_U₂⟩ := mem_nhds_iff.mp hU₁
  have htgt_mem : ((0 : ℝ), z₀) ∈ e.target :=
    hΨ₀ ▸ hΨ_strict.image_mem_toOpenPartialHomeomorph_target
  have hcont_τ : ContinuousAt τ z₀ := hτ_strict.hasFDerivAt.continuousAt
  have hball_nhds : Metric.ball τ₀ ε ∈ 𝓝 (τ z₀) := hτ₀.symm ▸ Metric.ball_mem_nhds τ₀ hε_pos
  obtain ⟨U₃, hU₃_sub, hU₃_open, hz₀_U₃⟩ := mem_nhds_iff.mp (hcont_τ.preimage_mem_nhds hball_nhds)
  let U : Set E := U₂ ∩ U₃ ∩ (fun z : E ↦ ((0 : ℝ), z)) ⁻¹' e.target
  have hU_open : IsOpen U :=
    (hU₂_open.inter hU₃_open).inter (e.open_target.preimage (continuous_const.prodMk continuous_id))
  have hz₀_U : z₀ ∈ U := ⟨⟨hz₀_U₂, hz₀_U₃⟩, htgt_mem⟩
  have hzero_on_U : ∀ z ∈ U, |τ z - τ₀| < ε ∧ h (Φ₁ (τ z, z)) = 0 := by
    intro z ⟨⟨_, hz₃⟩, hztgt⟩
    have hdist : |τ z - τ₀| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hU₃_sub hz₃
    have hrinv : Ψ (g (0, z)) = (0, z) := e.right_inv hztgt
    have hg_snd : (g (0, z)).2 = z := congrArg Prod.snd hrinv
    have hg_eq : g (0, z) = (τ z, z) := Prod.ext rfl hg_snd
    rw [hg_eq] at hrinv
    exact ⟨hdist, congrArg Prod.fst hrinv⟩
  refine ⟨τ, U, ε, hU_open, hz₀_U, hε_pos, hτ₀, hzero_on_U, ?_, by simpa [c, L₁] using hτ_strict⟩
  intro z hz s hs hsz
  have hs_src : (s, z) ∈ e.source :=
    hVU_sub ⟨hball_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs), hU₂_sub hz.1.1⟩
  have hτ_src : (τ z, z) ∈ e.source := hVU_sub
    ⟨hball_sub (by simpa [Metric.mem_ball, Real.dist_eq] using (hzero_on_U z hz).1),
      hU₂_sub hz.1.1⟩
  have heqΨ : e (s, z) = e (τ z, z) :=
    (Prod.ext hsz rfl : Ψ (s, z) = (0, z)).trans
      (Prod.ext (hzero_on_U z hz).2 rfl : Ψ (τ z, z) = (0, z)).symm
  exact congrArg Prod.fst (e.injOn hs_src hτ_src heqΨ)

/-- Any switching-time map $\tau : E \to \mathbb{R}$ that is continuous at $z_0$ with
$\tau(z_0) = \tau_0$ and satisfies $h(\Phi_1(\tau(z), z)) = 0$ near $z_0$ has strict Fréchet
derivative $-(dh(F_1))^{-1} (dh \circ D_z \Phi_1)$ at $z_0$. -/
theorem hasStrictFDerivAt_switchingTime_of_eventually_zero {Φ₁ : ℝ × E → E} {h : E → ℝ}
    {DΦ₁ : ℝ × E →L[ℝ] E} {dh : E →L[ℝ] ℝ} {τ : E → ℝ} {τ₀ : ℝ} {z₀ : E}
    (hz : h (Φ₁ (τ₀, z₀)) = 0) (hΦ₁ : HasStrictFDerivAt Φ₁ DΦ₁ (τ₀, z₀))
    (hh : HasStrictFDerivAt h dh (Φ₁ (τ₀, z₀))) (htrans : dh (DΦ₁ (1, 0)) ≠ 0)
    (hτ₀ : τ z₀ = τ₀) (hτ_cont : ContinuousAt τ z₀)
    (hτ_zero : ∀ᶠ z in 𝓝 z₀, h (Φ₁ (τ z, z)) = 0) :
    HasStrictFDerivAt τ
      (-(dh (DΦ₁ (1, 0)))⁻¹ • (dh.comp (DΦ₁.comp (ContinuousLinearMap.inr ℝ ℝ E)))) z₀ := by
  obtain ⟨τ_imp, U, ε, hU_open, hz₀_U, hε_pos, _, _, huniq, hstrict⟩ :=
    exists_switchingTime_hasStrictFDerivAt hz hΦ₁ hh htrans
  have hball_nhds : Metric.ball τ₀ ε ∈ 𝓝 (τ z₀) := hτ₀.symm ▸ Metric.ball_mem_nhds τ₀ hε_pos
  have hev_ball : ∀ᶠ z in 𝓝 z₀, |τ z - τ₀| < ε := by
    filter_upwards [hτ_cont.preimage_mem_nhds hball_nhds] with z hz_b
    simpa [Metric.mem_ball, Real.dist_eq] using hz_b
  refine hstrict.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hz₀_U, hev_ball, hτ_zero] with z hzU hzB hz0
  exact (huniq z hzU (τ z) hzB hz0).symm

end CompleteSpaceSwitching

section SwitchedFlowDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Strict Fréchet derivative of a switched two-stage flow**
$z \mapsto \Phi_2(t - \tau(z), \Phi_1(\tau(z), z))$ at $z_0$. -/
theorem hasStrictFDerivAt_switchedFlow {Φ₁ Φ₂ : ℝ × E → E} {τ : E → ℝ}
    {DΦ₁ DΦ₂ : ℝ × E →L[ℝ] E} {dτ : E →L[ℝ] ℝ} {t τ₀ : ℝ} {z₀ : E}
    (hτ₀ : τ z₀ = τ₀) (hτ : HasStrictFDerivAt τ dτ z₀)
    (hΦ₁ : HasStrictFDerivAt Φ₁ DΦ₁ (τ₀, z₀))
    (hΦ₂ : HasStrictFDerivAt Φ₂ DΦ₂ (t - τ₀, Φ₁ (τ₀, z₀))) :
    HasStrictFDerivAt (fun z ↦ Φ₂ (t - τ z, Φ₁ (τ z, z)))
      ((DΦ₂.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp
          (DΦ₁.comp (ContinuousLinearMap.inr ℝ ℝ E)) +
        dτ.smulRight (DΦ₂ (-1, DΦ₁ (1, 0)))) z₀ := by
  have hpair1 : HasStrictFDerivAt (fun z ↦ (τ z, z)) (dτ.prod (ContinuousLinearMap.id ℝ E)) z₀ :=
    hτ.prodMk (hasStrictFDerivAt_id z₀)
  have hstage1 := HasStrictFDerivAt.comp (g := Φ₁) (f := fun z ↦ (τ z, z)) z₀
    (by rw [hτ₀]; exact hΦ₁) hpair1
  have htime : HasStrictFDerivAt (fun z ↦ t - τ z) (-dτ) z₀ := hτ.const_sub t
  have hpair2 : HasStrictFDerivAt (fun z ↦ (t - τ z, Φ₁ (τ z, z)))
      ((-dτ).prod (DΦ₁.comp (dτ.prod (ContinuousLinearMap.id ℝ E)))) z₀ := htime.prodMk hstage1
  have hstage2 := HasStrictFDerivAt.comp (g := Φ₂) (f := fun z ↦ (t - τ z, Φ₁ (τ z, z))) z₀
    (by change HasStrictFDerivAt Φ₂ DΦ₂ (t - τ z₀, Φ₁ (τ z₀, z₀)); rw [hτ₀]; exact hΦ₂) hpair2
  refine hstage2.congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
  have hsplit1 : (dτ dz, dz) = dτ dz • ((1 : ℝ), (0 : E)) + (0, dz) := by simp
  have hsplit2 : (-dτ dz, DΦ₁ (dτ dz, dz)) =
      dτ dz • ((-1 : ℝ), DΦ₁ (1, 0)) + (0, DΦ₁ (0, dz)) := by
    rw [hsplit1, map_add, map_smul]; ext <;> simp
  change DΦ₂ (-dτ dz, DΦ₁ (dτ dz, dz)) =
    DΦ₂ (0, DΦ₁ (0, dz)) + dτ dz • DΦ₂ (-1, DΦ₁ (1, 0))
  rw [hsplit2, map_add, map_smul, add_comm]

end SwitchedFlowDerivative

section FiniteDimSwitchingJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Saltation determinant formula for a transverse switched flow.** If the post-switching flow
satisfies the semigroup velocity relation $D\Phi_2(1, 0) = D_w \Phi_2(F_2)$ at
$(t - \tau_0, z_*)$, then
$\det(D\Phi(z_0)) = \frac{dh(F_2)}{dh(F_1)} \det(D_w \Phi_2(z_*)) \det(D_z \Phi_1(z_0))$. -/
theorem det_fderiv_switchedFlow_saltation {Φ₁ Φ₂ : ℝ × E → E} {h : E → ℝ} {τ : E → ℝ}
    {DΦ₁ DΦ₂ : ℝ × E →L[ℝ] E} {dh : E →L[ℝ] ℝ} {F₂ : E} {t τ₀ : ℝ} {z₀ : E}
    (hz : h (Φ₁ (τ₀, z₀)) = 0) (hΦ₁ : HasStrictFDerivAt Φ₁ DΦ₁ (τ₀, z₀))
    (hΦ₂ : HasStrictFDerivAt Φ₂ DΦ₂ (t - τ₀, Φ₁ (τ₀, z₀)))
    (hh : HasStrictFDerivAt h dh (Φ₁ (τ₀, z₀))) (htrans : dh (DΦ₁ (1, 0)) ≠ 0)
    (hsemigroup : DΦ₂ (1, 0) = DΦ₂ (0, F₂)) (hτ₀ : τ z₀ = τ₀)
    (hτ_cont : ContinuousAt τ z₀) (hτ_zero : ∀ᶠ z in 𝓝 z₀, h (Φ₁ (τ z, z)) = 0) :
    (fderiv ℝ (fun z ↦ Φ₂ (t - τ z, Φ₁ (τ z, z))) z₀).det =
      (dh F₂ / dh (DΦ₁ (1, 0))) *
        (fderiv ℝ (fun w ↦ Φ₂ (t - τ₀, w)) (Φ₁ (τ₀, z₀))).det *
        (fderiv ℝ (fun z ↦ Φ₁ (τ₀, z)) z₀).det := by
  let F₁ : E := DΦ₁ (1, 0)
  let L₁ : E →L[ℝ] E := DΦ₁.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let L₂ : E →L[ℝ] E := DΦ₂.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hτ_strict :=
    hasStrictFDerivAt_switchingTime_of_eventually_zero hz hΦ₁ hh htrans hτ₀ hτ_cont hτ_zero
  have hΦ_strict := hasStrictFDerivAt_switchedFlow hτ₀ hτ_strict hΦ₁ hΦ₂
  have hL₁_fd : fderiv ℝ (fun z ↦ Φ₁ (τ₀, z)) z₀ = L₁ :=
    (hΦ₁.hasFDerivAt.comp z₀ ((hasFDerivAt_const τ₀ z₀).prodMk (hasFDerivAt_id z₀))).fderiv
  have hL₂_fd : fderiv ℝ (fun w ↦ Φ₂ (t - τ₀, w)) (Φ₁ (τ₀, z₀)) = L₂ :=
    (hΦ₂.hasFDerivAt.comp (Φ₁ (τ₀, z₀))
      ((hasFDerivAt_const (t - τ₀) (Φ₁ (τ₀, z₀))).prodMk (hasFDerivAt_id _))).fderiv
  have hjump : DΦ₂ (-1, F₁) = L₂ (F₁ - F₂) := by
    change DΦ₂ (-1, F₁) = DΦ₂ (0, F₁ - F₂)
    rw [show ((-1 : ℝ), F₁) = -(1, (0 : E)) + (0, F₁) by ext <;> simp, map_add, map_neg,
      hsemigroup, show ((0 : ℝ), F₁ - F₂) = (0, F₁) - (0, F₂) by ext <;> simp, map_sub]
    abel
  let ψ : E →L[ℝ] ℝ := -(dh F₁)⁻¹ • dh
  have hfac :
      L₂.comp L₁ + (-(dh F₁)⁻¹ • (dh.comp L₁)).smulRight (DΦ₂ (-1, F₁)) =
        L₂.comp ((ContinuousLinearMap.id ℝ E + ψ.smulRight (F₁ - F₂)).comp L₁) := by
    rw [hjump]; ext dz; simp [ψ]
  rw [hΦ_strict.hasFDerivAt.fderiv, hL₁_fd, hL₂_fd]
  change (L₂.comp L₁ + (-(dh F₁)⁻¹ • (dh.comp L₁)).smulRight (DΦ₂ (-1, F₁))).det = _
  rw [hfac]
  change LinearMap.det (L₂.toLinearMap.comp
      ((ContinuousLinearMap.id ℝ E + ψ.smulRight (F₁ - F₂)).toLinearMap.comp L₁.toLinearMap)) = _
  rw [LinearMap.det_comp, LinearMap.det_comp]
  have hrank1 : (ContinuousLinearMap.id ℝ E + ψ.smulRight (F₁ - F₂)).det = dh F₂ / dh F₁ := by
    rw [clm_det_id_add_smulRight]
    change 1 + -(dh F₁)⁻¹ * dh (F₁ - F₂) = dh F₂ / dh F₁
    rw [map_sub]
    have hF₁_ne : dh F₁ ≠ 0 := htrans
    field_simp [hF₁_ne]
    ring
  change L₂.det * ((ContinuousLinearMap.id ℝ E + ψ.smulRight (F₁ - F₂)).det * L₁.det) =
    dh F₂ / dh F₁ * L₂.det * L₁.det
  rw [hrank1]
  ring

/-- When the pre- and post-switching vector fields have equal normal component across $\{h = 0\}$
($dh(F_1) = dh(F_2)$), the saltation factor equals $1$ and the Jacobian determinant factors
directly as $\det(D_w \Phi_2(z_*)) \cdot \det(D_z \Phi_1(z_0))$. -/
theorem det_fderiv_switchedFlow_eq {Φ₁ Φ₂ : ℝ × E → E} {h : E → ℝ} {τ : E → ℝ}
    {DΦ₁ DΦ₂ : ℝ × E →L[ℝ] E} {dh : E →L[ℝ] ℝ} {F₂ : E} {t τ₀ : ℝ} {z₀ : E}
    (hz : h (Φ₁ (τ₀, z₀)) = 0) (hΦ₁ : HasStrictFDerivAt Φ₁ DΦ₁ (τ₀, z₀))
    (hΦ₂ : HasStrictFDerivAt Φ₂ DΦ₂ (t - τ₀, Φ₁ (τ₀, z₀)))
    (hh : HasStrictFDerivAt h dh (Φ₁ (τ₀, z₀))) (htrans : dh (DΦ₁ (1, 0)) ≠ 0)
    (hsemigroup : DΦ₂ (1, 0) = DΦ₂ (0, F₂)) (hnormal : dh (DΦ₁ (1, 0)) = dh F₂)
    (hτ₀ : τ z₀ = τ₀) (hτ_cont : ContinuousAt τ z₀)
    (hτ_zero : ∀ᶠ z in 𝓝 z₀, h (Φ₁ (τ z, z)) = 0) :
    (fderiv ℝ (fun z ↦ Φ₂ (t - τ z, Φ₁ (τ z, z))) z₀).det =
      (fderiv ℝ (fun w ↦ Φ₂ (t - τ₀, w)) (Φ₁ (τ₀, z₀))).det *
        (fderiv ℝ (fun z ↦ Φ₁ (τ₀, z)) z₀).det := by
  rw [det_fderiv_switchedFlow_saltation hz hΦ₁ hΦ₂ hh htrans hsemigroup hτ₀ hτ_cont hτ_zero,
    ← hnormal, div_self htrans, one_mul]

/-- Absolute-value Jacobian identity for a transverse switched flow with continuous normal
velocity $dh(F_1) = dh(F_2)$:
$|\det(D\Phi(z_0))| = |\det(D_w \Phi_2(t - \tau_0, z_*))| \cdot |\det(D_z \Phi_1(\tau_0, z_0))|$.
-/
theorem abs_det_fderiv_switchedFlow_eq {Φ₁ Φ₂ : ℝ × E → E} {h : E → ℝ} {τ : E → ℝ}
    {DΦ₁ DΦ₂ : ℝ × E →L[ℝ] E} {dh : E →L[ℝ] ℝ} {F₂ : E} {t τ₀ : ℝ} {z₀ : E}
    (hz : h (Φ₁ (τ₀, z₀)) = 0) (hΦ₁ : HasStrictFDerivAt Φ₁ DΦ₁ (τ₀, z₀))
    (hΦ₂ : HasStrictFDerivAt Φ₂ DΦ₂ (t - τ₀, Φ₁ (τ₀, z₀)))
    (hh : HasStrictFDerivAt h dh (Φ₁ (τ₀, z₀))) (htrans : dh (DΦ₁ (1, 0)) ≠ 0)
    (hsemigroup : DΦ₂ (1, 0) = DΦ₂ (0, F₂)) (hnormal : dh (DΦ₁ (1, 0)) = dh F₂)
    (hτ₀ : τ z₀ = τ₀) (hτ_cont : ContinuousAt τ z₀)
    (hτ_zero : ∀ᶠ z in 𝓝 z₀, h (Φ₁ (τ z, z)) = 0) :
    |(fderiv ℝ (fun z ↦ Φ₂ (t - τ z, Φ₁ (τ z, z))) z₀).det| =
      |(fderiv ℝ (fun w ↦ Φ₂ (t - τ₀, w)) (Φ₁ (τ₀, z₀))).det| *
        |(fderiv ℝ (fun z ↦ Φ₁ (τ₀, z)) z₀).det| := by
  rw [det_fderiv_switchedFlow_eq hz hΦ₁ hΦ₂ hh htrans hsemigroup hnormal hτ₀ hτ_cont hτ_zero,
    abs_mul]

/-- **Jacobian of a transverse switched linear exponential flow.** For
$\Phi(z) = \exp((t - \tau(z)) A_2) \exp(\tau(z) A_1) z$ switching across $\{h = 0\}$ at
$z_* = \exp(\tau_0 A_1) z_0$ with $dh(A_1 z_*) = dh(A_2 z_*) \neq 0$,
$|\det(D\Phi(z_0))| = \exp((t - \tau_0)\,\mathrm{tr}(A_2) + \tau_0\,\mathrm{tr}(A_1))$. -/
theorem abs_det_fderiv_switchedExp_eq {A₁ A₂ : E →L[ℝ] E} {h : E → ℝ} {dh : E →L[ℝ] ℝ}
    {τ : E → ℝ} {t τ₀ : ℝ} {z₀ : E}
    (hz : h (NormedSpace.exp (τ₀ • A₁) z₀) = 0)
    (hh : HasStrictFDerivAt h dh (NormedSpace.exp (τ₀ • A₁) z₀))
    (htrans : dh (A₁ (NormedSpace.exp (τ₀ • A₁) z₀)) ≠ 0)
    (hnormal : dh (A₁ (NormedSpace.exp (τ₀ • A₁) z₀)) =
      dh (A₂ (NormedSpace.exp (τ₀ • A₁) z₀)))
    (hτ₀ : τ z₀ = τ₀) (hτ_cont : ContinuousAt τ z₀)
    (hτ_zero : ∀ᶠ z in 𝓝 z₀, h (NormedSpace.exp (τ z • A₁) z) = 0) :
    |(fderiv ℝ
        (fun z ↦ NormedSpace.exp ((t - τ z) • A₂) (NormedSpace.exp (τ z • A₁) z)) z₀).det| =
      Real.exp ((t - τ₀) * LinearMap.trace ℝ E A₂.toLinearMap +
        τ₀ * LinearMap.trace ℝ E A₁.toLinearMap) := by
  let z_star : E := NormedSpace.exp (τ₀ • A₁) z₀
  have hcomm1 : NormedSpace.exp (τ₀ • A₁) (A₁ z₀) = A₁ z_star :=
    DFunLike.congr_fun
      ((hasDerivAt_exp_smul_const A₁ τ₀).unique (hasDerivAt_exp_smul_const' A₁ τ₀)) z₀
  have hΦ₁ := hasStrictFDerivAt_exp_smul_apply A₁ τ₀ z₀
  have hΦ₂ := hasStrictFDerivAt_exp_smul_apply A₂ (t - τ₀) z_star
  have hD₁_vel :
      ((NormedSpace.exp (τ₀ • A₁)).comp
        (ContinuousLinearMap.snd ℝ ℝ E + (ContinuousLinearMap.fst ℝ ℝ E).smulRight (A₁ z₀)))
        (1, 0) = A₁ z_star := by simpa using hcomm1
  have htrans' := hD₁_vel.symm ▸ htrans
  have hnormal' := hD₁_vel.symm ▸ hnormal
  have hsemi :
      ((NormedSpace.exp ((t - τ₀) • A₂)).comp
        (ContinuousLinearMap.snd ℝ ℝ E +
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight (A₂ z_star))) (1, 0) =
      ((NormedSpace.exp ((t - τ₀) • A₂)).comp
        (ContinuousLinearMap.snd ℝ ℝ E +
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight (A₂ z_star))) (0, A₂ z_star) := by simp
  have habs := abs_det_fderiv_switchedFlow_eq (Φ₁ := fun p : ℝ × E ↦ NormedSpace.exp (p.1 • A₁) p.2)
    (Φ₂ := fun p : ℝ × E ↦ NormedSpace.exp (p.1 • A₂) p.2)
    hz hΦ₁ hΦ₂ hh htrans' hsemi hnormal' hτ₀ hτ_cont hτ_zero
  dsimp only at habs
  rw [habs, (NormedSpace.exp ((t - τ₀) • A₂)).fderiv, (NormedSpace.exp (τ₀ • A₁)).fderiv]
  change |(NormedSpace.exp ((t - τ₀) • A₂)).toLinearMap.det| *
      |(NormedSpace.exp (τ₀ • A₁)).toLinearMap.det| = _
  rw [continuousLinearMap_det_exp_smul, continuousLinearMap_det_exp_smul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]

end FiniteDimSwitchingJacobian

end TransverseSwitching

/-! ### 5. Codimension-Two Null-Measure and Flow-Pullback Lemmas -/

section CodimensionTwoNull

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_localChart_codimTwo_zeroSet {U : Set E} (hU : IsOpen U) {G : E → ℝ × ℝ}
    (hG : ContDiffOn ℝ 1 G U) {z₀ : E} (hz₀U : z₀ ∈ U)
    (hsurj : Function.Surjective (fderiv ℝ G z₀)) :
    ∃ (K : Submodule ℝ E) (W : Set E) (φ : K → E) (s : Set K),
      Module.finrank ℝ K + 2 ≤ Module.finrank ℝ E ∧
      IsOpen W ∧ z₀ ∈ W ∧
      DifferentiableOn ℝ φ s ∧
      {z ∈ U | G z = 0} ∩ W = φ '' s := by
  let DG : E →L[ℝ] ℝ × ℝ := fderiv ℝ G z₀
  let K : Submodule ℝ E := LinearMap.ker DG.toLinearMap
  have hdim : Module.finrank ℝ K + 2 ≤ Module.finrank ℝ E := by
    have hrk := LinearMap.finrank_range_add_finrank_ker DG.toLinearMap
    have htop : LinearMap.range DG.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self ℝ] at hrk
    change (1 + 1) + Module.finrank ℝ K = Module.finrank ℝ E at hrk
    omega
  obtain ⟨Q, hKQ⟩ := Submodule.exists_isCompl K
  let projK : E →L[ℝ] K := (K.projectionOnto Q hKQ).toContinuousLinearMap
  let Ψ : E → (ℝ × ℝ) × K := fun z ↦ (G z, projK z)
  let DΨ : E →L[ℝ] (ℝ × ℝ) × K := DG.prod projK
  have hbij : Function.Bijective DΨ.toLinearMap := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv ↦ ?_), fun ⟨y, w⟩ ↦ ?_⟩
    · have hvK : v ∈ K := congrArg Prod.fst hv
      have hproj : projK v = ⟨v, hvK⟩ := Submodule.projectionOnto_apply_left hKQ ⟨v, hvK⟩
      exact congrArg Subtype.val (hproj.symm.trans (congrArg Prod.snd hv))
    · obtain ⟨u, hu⟩ := hsurj y
      refine ⟨u + ((w : E) - (projK u : E)), Prod.ext ?_ ?_⟩
      · have hwK : DG (w : E) = 0 := w.2
        have hpuK : DG (projK u : E) = 0 := (projK u).2
        change DG (u + ((w : E) - (projK u : E))) = y
        rw [map_add, map_sub, hu, hwK, hpuK, sub_zero, add_zero]
      · have hwP : projK (w : E) = w := Submodule.projectionOnto_apply_left hKQ w
        have hpuP : projK (projK u : E) = projK u :=
          Submodule.projectionOnto_apply_left hKQ (projK u)
        change projK (u + ((w : E) - (projK u : E))) = w
        rw [map_add, map_sub, hwP, hpuP, add_sub_cancel]
  let DΨe : E ≃L[ℝ] (ℝ × ℝ) × K :=
    (LinearEquiv.ofBijective DΨ.toLinearMap hbij).toContinuousLinearEquiv
  have hG_cd : ContDiffAt ℝ 1 G z₀ := hG.contDiffAt (hU.mem_nhds hz₀U)
  have hΨ_cd : ContDiffAt ℝ 1 Ψ z₀ := hG_cd.prodMk projK.contDiff.contDiffAt
  have hΨ_fd : HasFDerivAt Ψ (DΨe : E →L[ℝ] (ℝ × ℝ) × K) z₀ :=
    (hG_cd.differentiableAt one_ne_zero).hasFDerivAt.prodMk projK.hasFDerivAt
  let e := hΨ_cd.toOpenPartialHomeomorph Ψ hΨ_fd one_ne_zero
  let g : (ℝ × ℝ) × K → E := hΨ_cd.localInverse hΨ_fd one_ne_zero
  have hg_cd : ContDiffAt ℝ 1 g (Ψ z₀) := hΨ_cd.to_localInverse hΨ_fd one_ne_zero
  obtain ⟨W₀, hW₀_cd, hW₀_open, hW₀_mem⟩ := eventually_nhds_iff.mp (hg_cd.eventually (by simp))
  let W : Set E := (e.source ∩ Ψ ⁻¹' W₀) ∩ U
  refine ⟨K, W, fun w ↦ g (0, w),
    {w : K | ((0 : ℝ × ℝ), w) ∈ W₀ ∧ g (0, w) ∈ {z ∈ U | G z = 0} ∩ W},
    hdim, (e.isOpen_inter_preimage hW₀_open).inter hU,
    ⟨⟨hΨ_cd.mem_toOpenPartialHomeomorph_source hΨ_fd one_ne_zero, hW₀_mem⟩, hz₀U⟩, ?_, ?_⟩
  · intro w hw
    have hdiff_g : DifferentiableAt ℝ g (0, w) := (hW₀_cd (0, w) hw.1).differentiableAt one_ne_zero
    exact (hdiff_g.comp w
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) K).differentiableAt).differentiableWithinAt
  · ext z
    constructor
    · rintro ⟨hzZ, ⟨hz_src, hz_W₀⟩, hzU⟩
      have hleft : g (0, projK z) = z := by
        rw [show ((0 : ℝ × ℝ), projK z) = Ψ z by simp [Ψ, hzZ.2]]
        exact e.left_inv hz_src
      exact ⟨projK z, ⟨by simpa [Ψ, hzZ.2] using hz_W₀,
        hleft.symm ▸ ⟨hzZ, ⟨hz_src, hz_W₀⟩, hzU⟩⟩, hleft⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw.2

/-- **Countable differentiable parameterization of a regular codimension-two zero locus.**
If $U \subseteq E$ is open, $G : E \to \mathbb{R} \times \mathbb{R}$ is $C^1$ on $U$, and
$DG(z)$ is surjective at every $z \in U$ with $G(z) = 0$, then $\{z \in U \mid G(z) = 0\}$ equals
a countable union of images $\varphi_i(s_i)$ of differentiable maps from subspaces $K_i \le E$ of
codimension at least two. -/
theorem addHaar_codimTwo_zeroSet_countable_charts {U : Set E} (hU : IsOpen U) {G : E → ℝ × ℝ}
    (hG : ContDiffOn ℝ 1 G U)
    (hreg : ∀ z ∈ U, G z = 0 → Function.Surjective (fderiv ℝ G z)) :
    ∃ (ι : Type) (_ : Countable ι) (K : ι → Submodule ℝ E) (φ : ∀ i, K i → E)
      (s : ∀ i, Set (K i)),
      (∀ i, Module.finrank ℝ (K i) + 2 ≤ Module.finrank ℝ E) ∧
      (∀ i, DifferentiableOn ℝ (φ i) (s i)) ∧
      {z ∈ U | G z = 0} = ⋃ i, φ i '' s i := by
  classical
  let Z : Set E := {z ∈ U | G z = 0}
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · refine ⟨Empty, inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩
    simp [Z, hZ_empty]
  have hchart (p : Z) := exists_localChart_codimTwo_zeroSet hU hG p.2.1 (hreg p.1 p.2.1 p.2.2)
  choose K W φ s hdim hW_open hp_W hdiff hZW_eq using hchart
  obtain ⟨T, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  have hT_ne : T.Nonempty := by
    rcases hZ_ne with ⟨z₀, hz₀⟩
    have hz₀_mem : z₀ ∈ ⋃ p : Z, W p := mem_iUnion.mpr ⟨⟨z₀, hz₀⟩, hp_W ⟨z₀, hz₀⟩⟩
    rw [← hT_union, mem_iUnion₂] at hz₀_mem
    rcases hz₀_mem with ⟨p, hpT, _⟩
    exact ⟨p, hpT⟩
  obtain ⟨idx, hidx_surj⟩ := hT_count.exists_surjective hT_ne
  refine ⟨ℕ, inferInstance, fun n ↦ K (idx n).1, fun n ↦ φ (idx n).1, fun n ↦ s (idx n).1,
    fun n ↦ hdim (idx n).1, fun n ↦ hdiff (idx n).1, ?_⟩
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    have hz_all : z ∈ ⋃ p : Z, W p := mem_iUnion.mpr ⟨⟨z, hz⟩, hp_W ⟨z, hz⟩⟩
    rw [← hT_union, mem_iUnion₂] at hz_all
    rcases hz_all with ⟨p, hpT, hzWp⟩
    obtain ⟨n, hn⟩ := hidx_surj ⟨p, hpT⟩
    have hzn : z ∈ Z ∩ W (idx n).1 := by rw [hn]; exact ⟨hz, hzWp⟩
    rw [hZW_eq (idx n).1] at hzn
    exact ⟨n, hzn⟩
  · rintro ⟨n, hzn⟩
    rw [← hZW_eq (idx n).1] at hzn
    exact hzn.1

end Charts

section HaarNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sard low-dimension nullity on $\mathbb{R} \times V$.** If $V \le E$ has codimension at least
two, then any map $g : \mathbb{R} \times V \to E$ differentiable on $s$ maps $s$ to an
additive-Haar-null set. -/
theorem addHaar_image_differentiableOn_prod_subspace_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Submodule ℝ E} (hV : Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E)
    {s : Set (ℝ × V)} {g : ℝ × V → E} (hg : DifferentiableOn ℝ g s) :
    μ (g '' s) = 0 := by
  have hlt : Module.finrank ℝ (ℝ × V) < Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self ℝ]
    omega
  exact hg.addHaar_image_eq_zero_of_finrank_lt_finrank μ hlt

/-- **A regular codimension-two $C^1$ zero locus has additive Haar measure zero.** -/
theorem addHaar_codimTwo_zeroSet_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {G : E → ℝ × ℝ} (hG : ContDiffOn ℝ 1 G U)
    (hreg : ∀ z ∈ U, G z = 0 → Function.Surjective (fderiv ℝ G z)) :
    μ {z ∈ U | G z = 0} = 0 := by
  obtain ⟨ι, hι, K, φ, s, hdim, hdiff, hZ⟩ := addHaar_codimTwo_zeroSet_countable_charts hU hG hreg
  rw [hZ]
  exact measure_iUnion_null fun i ↦
    (hdiff i).addHaar_image_eq_zero_of_finrank_lt_finrank μ (by have := hdim i; omega)

/-- **Flow-pullback nullity for a regular codimension-two zero locus.** If
$\Phi : \mathbb{R} \times E \to E$ is differentiable on $I \times U$ and
$\{z \in U \mid G(z) = 0\}$ is a regular $C^1$ codimension-two zero locus in an open set $U$, then
the set of points $\Phi(t, z)$ swept out over $t \in I$ and $z \in \{z \in U \mid G(z) = 0\}$ has
additive Haar measure zero. -/
theorem addHaar_flow_hitting_codimTwo_zeroSet_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {G : E → ℝ × ℝ} (hG : ContDiffOn ℝ 1 G U)
    (hreg : ∀ z ∈ U, G z = 0 → Function.Surjective (fderiv ℝ G z))
    {I : Set ℝ} {Φ : ℝ × E → E} (hΦ : DifferentiableOn ℝ Φ (I ×ˢ U)) :
    μ {y : E | ∃ t ∈ I, ∃ z ∈ {z ∈ U | G z = 0}, y = Φ (t, z)} = 0 := by
  obtain ⟨ι, hι, K, φ, s, hdim, hdiff, hZ⟩ := addHaar_codimTwo_zeroSet_countable_charts hU hG hreg
  have hsub : {y : E | ∃ t ∈ I, ∃ z ∈ {z ∈ U | G z = 0}, y = Φ (t, z)} ⊆
      ⋃ i : ι, (fun p : ℝ × K i ↦ Φ (p.1, φ i p.2)) '' (I ×ˢ s i) := by
    rintro y ⟨t, ht, z, hz, rfl⟩
    rw [hZ, mem_iUnion] at hz
    rcases hz with ⟨i, w, hw, rfl⟩
    exact mem_iUnion.mpr ⟨i, (t, w), ⟨ht, hw⟩, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hφU : MapsTo (fun p : ℝ × K i ↦ (p.1, φ i p.2)) (I ×ˢ s i) (I ×ˢ U) := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    refine ⟨ht, ?_⟩
    have hmem : φ i w ∈ ⋃ j, φ j '' s j := mem_iUnion.mpr ⟨i, w, hw, rfl⟩
    rw [← hZ] at hmem
    exact hmem.1
  have hpair_diff : DifferentiableOn ℝ (fun p : ℝ × K i ↦ (p.1, φ i p.2)) (I ×ˢ s i) :=
    differentiable_fst.differentiableOn.prodMk
      ((hdiff i).comp differentiable_snd.differentiableOn fun _ hp ↦ hp.2)
  exact addHaar_image_differentiableOn_prod_subspace_eq_zero μ (hdim i)
    (hΦ.comp hpair_diff hφU)

/-- **Flow-pullback nullity for a linear subspace of codimension at least two.** If $V \le E$
satisfies $\mathrm{finrank}_{\mathbb{R}}(V) + 2 \le \mathrm{finrank}_{\mathbb{R}}(E)$ and
$\Phi : \mathbb{R} \times E \to E$ is differentiable on $I \times V$, then the set of points
$\Phi(t, z)$ swept out over $t \in I$ and $z \in V$ has additive Haar measure zero. -/
theorem addHaar_flow_hitting_subspace_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Submodule ℝ E} (hV : Module.finrank ℝ V + 2 ≤ Module.finrank ℝ E)
    {I : Set ℝ} {Φ : ℝ × E → E} (hΦ : DifferentiableOn ℝ Φ (I ×ˢ (V : Set E))) :
    μ {y : E | ∃ t ∈ I, ∃ z ∈ V, y = Φ (t, z)} = 0 := by
  let g : ℝ × V → E := fun p ↦ Φ (p.1, p.2.1)
  have hsub : {y : E | ∃ t ∈ I, ∃ z ∈ V, y = Φ (t, z)} ⊆ g '' (I ×ˢ univ) := by
    rintro y ⟨t, ht, z, hz, rfl⟩
    exact ⟨(t, ⟨z, hz⟩), ⟨ht, trivial⟩, rfl⟩
  have hpair : Differentiable ℝ (fun p : ℝ × V ↦ (p.1, (p.2 : E))) :=
    differentiable_fst.prodMk (V.subtypeL.differentiable.comp differentiable_snd)
  have hmaps : MapsTo (fun p : ℝ × V ↦ (p.1, (p.2 : E))) (I ×ˢ univ) (I ×ˢ (V : Set E)) :=
    fun ⟨_, w⟩ ⟨ht, _⟩ ↦ ⟨ht, w.2⟩
  exact measure_mono_null hsub (addHaar_image_differentiableOn_prod_subspace_eq_zero μ hV
    (hΦ.comp hpair.differentiableOn hmaps))

end HaarNull

end CodimensionTwoNull

end Papers.arxiv_2110_08099
