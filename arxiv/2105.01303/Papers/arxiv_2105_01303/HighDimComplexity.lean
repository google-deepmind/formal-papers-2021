module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01303.Oscillators

/-!
# Arbitrary-Dimension Linear and Diagonal Quadratic Systems (`arXiv:2105.01303v3`, Remark 1 & SM5)

Formalization under standard Lean axioms of dimension-free parameter complexity, arbitrary-dimension
autonomous linear systems $\dot{\mathbf{y}} = A \mathbf{y}$ and diagonal quadratic systems
$\dot{\mathbf{y}} = B \mathbf{y}^2$ on `EuclideanSpace ℝ (Fin d)`, coordinatewise stage decoupling,
dimension-free 2-stage 3rd-order RK-NN accuracy, and a joint intended-domain witness across the
benchmark families of *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators*
by Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis,
and Qianxiao Li (`method.tex` and
`supplementary_materials.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Arbitrary-dimension linear systems** (`namespace Papers.arxiv_2105_01303`):
  - `matrixLinearCLM`, `matrixLinearField`, `contDiff_matrixLinearField`,
    `lipschitzWith_matrixLinearField`, `isConsistentIntegrator_step_matrixLinearField`,
    `hasGlobalOrderOnHorizon_step_matrixLinearField`,
    `isConvergentOnHorizon_step_matrixLinearField`, `step_matrixLinearField_eq_taylor`,
    `isBigO_step_matrixLinearField_sub_taylor`.
- **Arbitrary-dimension diagonal quadratic systems and joint intended-domain witness**:
  - `diagSquareField`, `contDiff_diagSquareField`, `explicitStages_diagSquareField_ofLp`,
    `explicitStep_diagSquareField_ofLp`, `step_diagSquareField_ofLp`, `diagSquareExactSol`,
    `hasDerivAt_diagSquareExactSol`, `diagSquareOrder3RKNN`,
    `not_isOrderThree_diagSquareOrder3RKNN`, `diagSquareOrder3RKNN_step_scalar`,
    `isBigO_diagSquareOrder3RKNN_step_sub`, `taylorOrderRegularizer_diagSquareOrder3RKNN_eq_zero`,
    `joint_benchmark_intended_domain_witness`.

## Source correspondence

- `method.tex` (Remark 1, `method.tex:381–394`) and
  `supplementary_materials.tex` (SM5, Figure 16, Table 2, `supplementary_materials.tex:150–188`):
  `matrixLinearCLM`, `matrixLinearField`, `lipschitzWith_matrixLinearField`,
  `isConsistentIntegrator_step_matrixLinearField`, `isConvergentOnHorizon_step_matrixLinearField`,
  `step_matrixLinearField_eq_taylor`, `diagSquareField`, `explicitStages_diagSquareField_ofLp`,
  `explicitStep_diagSquareField_ofLp`, `diagSquareOrder3RKNN`,
  `isBigO_diagSquareOrder3RKNN_step_sub`, `joint_benchmark_intended_domain_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology
open scoped Asymptotics ContDiff NNReal
open ButcherTableau (kuttaRK3Tableau kuttaRK3Tableau_def kuttaRK3Tableau_matrix_apply
  kuttaRK3Tableau_weights_apply kuttaRK3Tableau_nodes_apply kuttaRK3Tableau_isExplicit
  kuttaRK3Tableau_isNodeConsistent kuttaRK3Tableau_isOrderThree
  kuttaRK3Tableau_isLinearAutonomousOrder_three not_kuttaRK3Tableau_isLinearAutonomousOrder_four
  kuttaRK3Tableau_rowSumNorm kuttaRK3Tableau_weightNorm)

private noncomputable def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    coordCLM d i y = y.ofLp i := by rfl

private lemma contDiff_ofLp_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
  (coordCLM d i).contDiff


/-! ### SM5 & Remark 1: Arbitrary-Dimension Linear & Diagonal Quadratic Systems -/

section HighDimensionalComplexity

/-- Continuous `ℝ`-linear operator on `EuclideanSpace ℝ (Fin d)` induced by `A : Matrix (Fin d)
(Fin d) ℝ`. -/
noncomputable def matrixLinearCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

lemma matrixLinearCLM_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixLinearCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by rfl
@[simp, grind =] lemma matrixLinearCLM_ofLp_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (matrixLinearCLM A y).ofLp i = ∑ j : Fin d, A i j * y.ofLp j := by
  simp [matrixLinearCLM_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

/-- Autonomous linear vector field `y ↦ matrixLinearCLM A y` (`y' = A y`) on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matrixLinearField {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matrixLinearCLM A y

lemma matrixLinearField_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixLinearField A = fun y ↦ matrixLinearCLM A y := by rfl
@[simp, grind =] lemma matrixLinearField_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    matrixLinearField A y = matrixLinearCLM A y := by rfl

/-- `matrixLinearField A` is `C^∞` on `EuclideanSpace ℝ (Fin d)` for every `d : ℕ`. -/
theorem contDiff_matrixLinearField {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (matrixLinearField A) :=
  (matrixLinearCLM A).contDiff

/-- `matrixLinearField A` is globally Lipschitz on `EuclideanSpace ℝ (Fin d)` with constant equal to
the Euclidean operator norm `‖matrixLinearCLM A‖₊`. -/
theorem lipschitzWith_matrixLinearField {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    LipschitzWith ‖matrixLinearCLM A‖₊ (matrixLinearField A) :=
  (matrixLinearCLM A).lipschitzWith

/-- For any `[NeZero m]`, `θ : RKNNWeights m`, and `d`-dimensional matrix `A`, `θ.step` is a
consistent integrator for `matrixLinearField A` with `m * (m + 1) / 2` trainable parameters
independent of `d`. -/
theorem isConsistentIntegrator_step_matrixLinearField {d m : ℕ} [NeZero m] (θ : RKNNWeights m)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    IsConsistentIntegrator (θ.step (matrixLinearField A))
      (TauCeti.flowOfLipschitz (matrixLinearField A) (lipschitzWith_matrixLinearField A)) :=
  θ.isConsistentIntegrator_step (lipschitzWith_matrixLinearField A)

/-- For any `[NeZero m]` and `θ : RKNNWeights m`, `θ.step (matrixLinearField A)` achieves global
convergence order `1` on `[0, T]` in every state-space dimension `d : ℕ`. -/
theorem hasGlobalOrderOnHorizon_step_matrixLinearField {d m : ℕ} [NeZero m] (θ : RKNNWeights m)
    (A : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    HasGlobalOrderOnHorizon (θ.step (matrixLinearField A))
      (fun t ↦ TauCeti.flowOfLipschitz (matrixLinearField A)
        (lipschitzWith_matrixLinearField A) t y₀)
      T 1 y₀ :=
  θ.hasGlobalOrderOnHorizon_step (lipschitzWith_matrixLinearField A) T y₀

/-- For any `[NeZero m]` and `θ : RKNNWeights m`, `θ.step (matrixLinearField A)` is
physical-horizon convergent on `[0, T]` in every state-space dimension `d : ℕ`. -/
theorem isConvergentOnHorizon_step_matrixLinearField {d m : ℕ} [NeZero m] (θ : RKNNWeights m)
    (A : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    IsConvergentOnHorizon (θ.step (matrixLinearField A))
      (fun t ↦ TauCeti.flowOfLipschitz (matrixLinearField A)
        (lipschitzWith_matrixLinearField A) t y₀)
      T y₀ :=
  θ.isConvergentOnHorizon_step (lipschitzWith_matrixLinearField A) T y₀

private lemma end_pow_apply_eq_clm_pow_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E) (l : ℕ) (y₀ : E) :
    ((L : Module.End ℝ E) ^ l) y₀ = (L ^ l) y₀ := by
  induction l with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ']; exact congrArg L ih

/-- When a `p`-stage `θ : RKNNWeights p` satisfies `θ.toButcherTableau.IsLinearAutonomousOrder p`,
its one-step update on `matrixLinearField A` in arbitrary dimension `d` equals the degree-`p`
matrix-exponential Taylor polynomial `∑_{l = 0}^p (h ^ l / l!) • (matrixLinearCLM A ^ l) y₀`,
using `Module.finrank ℝ (RKNNWeights p) = p * (p + 1) / 2` parameters independent of `d`. -/
theorem step_matrixLinearField_eq_taylor {d p : ℕ} {θ : RKNNWeights p}
    (hord : θ.toButcherTableau.IsLinearAutonomousOrder p) (A : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    θ.step (matrixLinearField A) h y₀ =
      ∑ l ∈ Finset.range (p + 1), (h ^ l / (l.factorial : ℝ)) • (matrixLinearCLM A ^ l) y₀ := by
  rw [RKNNWeights.step_apply]
  have heq := θ.toButcherTableau.explicitStep_linearMap_eq_taylor θ.toButcherTableau_isExplicit hord
    (matrixLinearCLM A : Module.End ℝ (EuclideanSpace ℝ (Fin d))) h y₀
  change θ.toButcherTableau.explicitStep
    (fun y ↦ (matrixLinearCLM A : Module.End ℝ (EuclideanSpace ℝ (Fin d))) y) h y₀ = _
  rw [heq]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [end_pow_apply_eq_clm_pow_apply]

/-- For an `m`-stage `θ : RKNNWeights m` of arbitrary stage count `m` satisfying
`θ.toButcherTableau.IsLinearAutonomousOrder p`, the discrepancy between `θ.step (matrixLinearField
A) h y₀` and the degree-`p` matrix-exponential Taylor polynomial is `O(h ^ (p + 1))` as `h → 0` in
every dimension `d : ℕ`. -/
theorem isBigO_step_matrixLinearField_sub_taylor {d m p : ℕ} {θ : RKNNWeights m}
    (hord : θ.toButcherTableau.IsLinearAutonomousOrder p) (A : Matrix (Fin d) (Fin d) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    (fun h : ℝ ↦ θ.step (matrixLinearField A) h y₀ -
        ∑ l ∈ Finset.range (p + 1),
          (h ^ l / (l.factorial : ℝ)) • (matrixLinearCLM A ^ l) y₀) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (p + 1) := by
  have hpm : p ≤ m := by
    by_contra hgt
    exact ButcherTableau.not_isLinearAutonomousOrder_of_lt θ.toButcherTableau_isExplicit
      (Nat.lt_of_not_ge hgt) hord
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := matrixLinearCLM A
  have hdiff : ∀ h : ℝ, θ.step (matrixLinearField A) h y₀ -
      ∑ l ∈ Finset.range (p + 1), (h ^ l / (l.factorial : ℝ)) • (L ^ l) y₀ =
      h ^ (p + 1) • ∑ j ∈ Finset.range (m - p),
        ((∑ i : Fin m, θ.toButcherTableau.weights i *
          θ.toButcherTableau.iterStageCoeff i (p + j)) * h ^ j) • (L ^ (p + 1 + j)) y₀ := fun h ↦ by
    rw [RKNNWeights.step_apply]
    change θ.toButcherTableau.explicitStep (fun y ↦ (L : Module.End ℝ _) y) h y₀ - _ = _
    rw [θ.toButcherTableau.explicitStep_linearMap θ.toButcherTableau_isExplicit
      (L : Module.End ℝ _) h y₀]
    simp_rw [end_pow_apply_eq_clm_pow_apply]
    have hsplit : Finset.range m = Finset.range (p + (m - p)) :=
      congrArg Finset.range (by omega)
    rw [hsplit, Finset.sum_range_add]
    have hlow : y₀ + ∑ l ∈ Finset.range p,
        ((∑ i : Fin m, θ.toButcherTableau.weights i * θ.toButcherTableau.iterStageCoeff i l) *
          h ^ (l + 1)) • (L ^ (l + 1)) y₀ =
        ∑ l ∈ Finset.range (p + 1), (h ^ l / (l.factorial : ℝ)) • (L ^ l) y₀ := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, one_smul]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ButcherTableau.isLinearAutonomousOrder_iff.mp hord l hl]; congr 1; ring
    rw [← add_assoc, hlow, add_sub_cancel_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, show p + j + 1 = p + 1 + j by omega, pow_add h (p + 1) j]
    congr 1; ring
  have htail_cont : Continuous fun h : ℝ ↦ ∑ j ∈ Finset.range (m - p),
      ((∑ i : Fin m, θ.toButcherTableau.weights i *
        θ.toButcherTableau.iterStageCoeff i (p + j)) * h ^ j) • (L ^ (p + 1 + j)) y₀ := by fun_prop
  have htail_bigO : (fun h : ℝ ↦ ∑ j ∈ Finset.range (m - p),
      ((∑ i : Fin m, θ.toButcherTableau.weights i *
        θ.toButcherTableau.iterStageCoeff i (p + j)) * h ^ j) • (L ^ (p + 1 + j)) y₀) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) :=
    htail_cont.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hprod : (fun h : ℝ ↦ h ^ (p + 1) • ∑ j ∈ Finset.range (m - p),
      ((∑ i : Fin m, θ.toButcherTableau.weights i *
        θ.toButcherTableau.iterStageCoeff i (p + j)) * h ^ j) • (L ^ (p + 1 + j)) y₀) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (p + 1) := by
    simpa only [smul_eq_mul, mul_one] using
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0)).smul htail_bigO
  exact hprod.congr' (Eventually.of_forall fun h ↦ (hdiff h).symm) EventuallyEq.rfl

/-- Autonomous diagonal quadratic vector field `y ↦ (i ↦ b i * (y.ofLp i) ^ 2)` on
`EuclideanSpace ℝ (Fin d)` with diagonal coefficients `b : Fin d → ℝ`. -/
noncomputable def diagSquareField {d : ℕ} (b : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ b i * (y.ofLp i) ^ 2

lemma diagSquareField_def {d : ℕ} (b : Fin d → ℝ) :
    diagSquareField b = fun y : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ b i * (y.ofLp i) ^ 2 := by rfl
@[simp, grind =] lemma diagSquareField_ofLp_apply {d : ℕ} (b : Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagSquareField b y).ofLp i = b i * (y.ofLp i) ^ 2 := by rfl

/-- `diagSquareField b` is `C^∞` on `EuclideanSpace ℝ (Fin d)` for every `d : ℕ` and
`b : Fin d → ℝ`. -/
theorem contDiff_diagSquareField {d : ℕ} (b : Fin d → ℝ) : ContDiff ℝ ⊤ (diagSquareField b) := by
  rw [diagSquareField_def]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_const.mul ((contDiff_ofLp_coord i).pow 2))

/-- Exact coordinatewise stage decoupling for `diagSquareField b`: for EVERY `s`-stage
`ButcherTableau`, the `i`-th coordinate of internal stage `k` on `EuclideanSpace ℝ (Fin d)` equals
stage `k` of the 1D quadratic ODE `u' = b i * u ^ 2` from `y₀.ofLp i`. -/
theorem explicitStages_diagSquareField_ofLp {s d : ℕ} (T : ButcherTableau s) (b : Fin d → ℝ)
    (h : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : Fin s) (i : Fin d) :
    (T.explicitStages (diagSquareField b) h y₀ k).ofLp i =
      T.explicitStages (fun u : ℝ ↦ b i * u ^ 2) h (y₀.ofLp i) k := by
  suffices hrec : ∀ n : ℕ, ∀ m : Fin s, m.1 = n →
      (T.explicitStages (diagSquareField b) h y₀ m).ofLp i =
        T.explicitStages (fun u : ℝ ↦ b i * u ^ 2) h (y₀.ofLp i) m from hrec k.1 k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    rw [T.explicitStages_apply, T.explicitStages_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 2
    change coordCLM d i _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j.1 < m.1
    · simp only [hjm, ↓reduceIte, coordCLM_apply, PiLp.smul_apply, smul_eq_mul,
        diagSquareField_ofLp_apply, ih j.1 (hm ▸ hjm) j rfl]
    · simp [hjm]

/-- Exact coordinatewise one-step decoupling for `diagSquareField b`: for EVERY `s`-stage
`ButcherTableau`, the `i`-th coordinate of `T.explicitStep (diagSquareField b) h y₀` equals
`T.explicitStep (fun u ↦ b i * u ^ 2) h (y₀.ofLp i)`. -/
theorem explicitStep_diagSquareField_ofLp {s d : ℕ} (T : ButcherTableau s) (b : Fin d → ℝ)
    (h : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (T.explicitStep (diagSquareField b) h y₀).ofLp i =
      T.explicitStep (fun u : ℝ ↦ b i * u ^ 2) h (y₀.ofLp i) := by
  rw [T.explicitStep_eq_add_smul, T.explicitStep_eq_add_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 2
  change coordCLM d i _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coordCLM_apply, PiLp.smul_apply, smul_eq_mul, diagSquareField_ofLp_apply,
    explicitStages_diagSquareField_ofLp]

/-- Coordinatewise decoupling of `RKNNWeights.step` on `diagSquareField b` in every dimension
`d : ℕ`. -/
theorem step_diagSquareField_ofLp {m d : ℕ} (θ : RKNNWeights m) (b : Fin d → ℝ) (h : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (θ.step (diagSquareField b) h y₀).ofLp i =
      θ.step (fun u : ℝ ↦ b i * u ^ 2) h (y₀.ofLp i) := by
  simpa only [RKNNWeights.step_apply] using
    explicitStep_diagSquareField_ofLp θ.toButcherTableau b h y₀ i

/-- Exact local analytical flow `h ↦ (i ↦ ((y₀.ofLp i)⁻¹ - b i * h)⁻¹)` of `diagSquareField b` on
`EuclideanSpace ℝ (Fin d)` for non-vanishing initial coordinates `y₀.ofLp i ≠ 0`. -/
noncomputable def diagSquareExactSol {d : ℕ} (b : Fin d → ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ ((y₀.ofLp i)⁻¹ - b i * h)⁻¹

lemma diagSquareExactSol_def {d : ℕ} (b : Fin d → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    diagSquareExactSol b y₀ = fun h : ℝ ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ ((y₀.ofLp i)⁻¹ - b i * h)⁻¹ := by rfl
@[simp, grind =] lemma diagSquareExactSol_ofLp_apply {d : ℕ} (b : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (i : Fin d) :
    (diagSquareExactSol b y₀ h).ofLp i = ((y₀.ofLp i)⁻¹ - b i * h)⁻¹ := by rfl

/-- At `h = 0`, `diagSquareExactSol b y₀ 0 = y₀` unconditionally. -/
@[simp, grind =] theorem diagSquareExactSol_zero {d : ℕ} (b : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) : diagSquareExactSol b y₀ 0 = y₀ := by ext i; simp

/-- Wherever `(y₀.ofLp i)⁻¹ - b i * h ≠ 0` for all `i : Fin d`, `diagSquareExactSol b y₀` satisfies
the differential equation `HasDerivAt (diagSquareExactSol b y₀) (diagSquareField b
(diagSquareExactSol b y₀ h)) h`. -/
theorem hasDerivAt_diagSquareExactSol {d : ℕ} (b : Fin d → ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hden : ∀ i : Fin d, (y₀.ofLp i)⁻¹ - b i * h ≠ 0) :
    HasDerivAt (diagSquareExactSol b y₀) (diagSquareField b (diagSquareExactSol b y₀ h)) h := by
  rw [diagSquareExactSol_def]
  have hpi : HasFDerivAt (fun s : ℝ ↦ fun i : Fin d ↦ ((y₀.ofLp i)⁻¹ - b i * s)⁻¹)
      (ContinuousLinearMap.pi fun i : Fin d ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (b i * (((y₀.ofLp i)⁻¹ - b i * h)⁻¹) ^ 2)) h := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hinner : HasDerivAt (fun s : ℝ ↦ (y₀.ofLp i)⁻¹ - b i * s) (-b i) h := by
      simpa using (hasDerivAt_const h (y₀.ofLp i)⁻¹).fun_sub ((hasDerivAt_id h).const_mul (b i))
    have hinv : HasDerivAt (fun s : ℝ ↦ ((y₀.ofLp i)⁻¹ - b i * s)⁻¹)
        (b i * (((y₀.ofLp i)⁻¹ - b i * h)⁻¹) ^ 2) h :=
      (hinner.inv (hden i)).congr_deriv (by field_simp [hden i])
    exact hinv.hasFDerivAt
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp h
    hpi).hasDerivAt.congr_deriv (by ext i; simp)

/-- Dimension-free 2-stage, 3-parameter `RKNNWeights 2` (`stageCoeff 1 0 = 2`,
`logits = ![log 3, 0]`, giving weights `(3 / 4, 1 / 4)`) achieving 3rd-order (`O(h ^ 4)`) local
accuracy on `diagSquareField b` across every dimension `d : ℕ`. -/
noncomputable def diagSquareOrder3RKNN : RKNNWeights 2 where
  stageCoeff _ _ := 2
  logits := ![Real.log 3, 0]

lemma diagSquareOrder3RKNN_def :
    diagSquareOrder3RKNN = ⟨fun _ _ ↦ 2, ![Real.log 3, 0]⟩ := by rfl
/-- First softmax readout weight of `diagSquareOrder3RKNN` equals `3 / 4`. -/
@[grind =] lemma diagSquareOrder3RKNN_readoutWeights_zero :
    diagSquareOrder3RKNN.readoutWeights 0 = 3 / 4 := by
  rw [RKNNWeights.readoutWeights_eq_exp_div, Fin.sum_univ_two]
  simp only [diagSquareOrder3RKNN_def, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  rw [Real.exp_log (by positivity)]; norm_num
/-- Second softmax readout weight of `diagSquareOrder3RKNN` equals `1 / 4`. -/
@[grind =] lemma diagSquareOrder3RKNN_readoutWeights_one :
    diagSquareOrder3RKNN.readoutWeights 1 = 1 / 4 := by
  rw [RKNNWeights.readoutWeights_eq_exp_div, Fin.sum_univ_two]
  simp only [diagSquareOrder3RKNN_def, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  rw [Real.exp_log (by positivity)]; norm_num

/-- As a 2-stage explicit tableau, `diagSquareOrder3RKNN.toButcherTableau` violates the classical
general-ODE order-3 condition `IsOrderThree` (by the 2-stage classical barrier). -/
theorem not_isOrderThree_diagSquareOrder3RKNN :
    ¬ diagSquareOrder3RKNN.toButcherTableau.IsOrderThree :=
  ButcherTableau.not_isOrderThree_of_two_stage diagSquareOrder3RKNN.toButcherTableau_isExplicit
    diagSquareOrder3RKNN.toButcherTableau_isNodeConsistent

/-- Exact cubic geometric-series expansion of `diagSquareOrder3RKNN.step` on any scalar quadratic
ODE `u' = c * u ^ 2`: `step = u₀ * (1 + r + r ^ 2 + r ^ 3)` with `r = c * u₀ * h`. -/
theorem diagSquareOrder3RKNN_step_scalar (c h u₀ : ℝ) :
    diagSquareOrder3RKNN.step (fun u : ℝ ↦ c * u ^ 2) h u₀ =
      u₀ * (1 + c * u₀ * h + (c * u₀ * h) ^ 2 + (c * u₀ * h) ^ 3) := by
  let T := diagSquareOrder3RKNN.toButcherTableau
  have hst0 : T.explicitStages (fun u : ℝ ↦ c * u ^ 2) h u₀ 0 = u₀ :=
    T.explicitStages_zero _ h u₀
  have hst1 : T.explicitStages (fun u : ℝ ↦ c * u ^ 2) h u₀ 1 = u₀ + 2 * c * u₀ ^ 2 * h := by
    rw [T.explicitStages_apply, Fin.sum_univ_two, hst0]
    have hm10 : T.matrix 1 0 = 2 := by simp [T, diagSquareOrder3RKNN_def]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_lt_one, ↓reduceIte, lt_self_iff_false,
      smul_eq_mul, add_zero, hm10]; ring
  rw [RKNNWeights.step_apply, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two]
  change u₀ + h * (T.weights 0 * (c * (T.explicitStages (fun u : ℝ ↦ c * u ^ 2) h u₀ 0) ^ 2) +
      T.weights 1 * (c * (T.explicitStages (fun u : ℝ ↦ c * u ^ 2) h u₀ 1) ^ 2)) = _
  have hw0 : T.weights 0 = 3 / 4 := by
    dsimp only [T]; rw [RKNNWeights.toButcherTableau_weights]
    exact diagSquareOrder3RKNN_readoutWeights_zero
  have hw1 : T.weights 1 = 1 / 4 := by
    dsimp only [T]; rw [RKNNWeights.toButcherTableau_weights]
    exact diagSquareOrder3RKNN_readoutWeights_one
  rw [hw0, hw1, hst0, hst1]; ring

private lemma cubic_geom_sub_inv {c u₀ h : ℝ} (hu : u₀ ≠ 0) (hd : 1 - c * u₀ * h ≠ 0) :
    u₀ * (1 + c * u₀ * h + (c * u₀ * h) ^ 2 + (c * u₀ * h) ^ 3) - (u₀⁻¹ - c * h)⁻¹ =
      -(c ^ 4 * u₀ ^ 5 / (1 - c * u₀ * h)) * h ^ 4 := by
  let r : ℝ := c * u₀ * h
  have hinv_eq : (u₀⁻¹ - c * h)⁻¹ = u₀ / (1 - r) := by
    have hsub : u₀⁻¹ - c * h = (1 - r) / u₀ := by dsimp only [r]; field_simp [hu]
    rw [hsub, inv_div]
  rw [hinv_eq]
  change u₀ * (1 + r + r ^ 2 + r ^ 3) - u₀ / (1 - r) = -(c ^ 4 * u₀ ^ 5 / (1 - r)) * h ^ 4
  calc u₀ * (1 + r + r ^ 2 + r ^ 3) - u₀ / (1 - r)
      = (u₀ * (1 + r + r ^ 2 + r ^ 3) * (1 - r) - u₀) / (1 - r) := by
        rw [sub_div, mul_div_cancel_right₀ _ hd]
    _ = -(c ^ 4 * u₀ ^ 5 * h ^ 4) / (1 - r) := by dsimp only [r]; congr 1; ring
    _ = -(c ^ 4 * u₀ ^ 5 / (1 - r)) * h ^ 4 := by ring

/-- Dimension-free 3rd-order (`O(h ^ 4)`) local truncation accuracy of the 2-stage
`diagSquareOrder3RKNN` (`Module.finrank ℝ (RKNNWeights 2) = 3`) on `diagSquareField b` in EVERY
dimension `d : ℕ` for any initial condition `y₀` with `∀ i, y₀.ofLp i ≠ 0`. -/
theorem isBigO_diagSquareOrder3RKNN_step_sub {d : ℕ} (b : Fin d → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : ∀ i : Fin d, y₀.ofLp i ≠ 0) :
    Module.finrank ℝ (RKNNWeights 2) = 3 ∧
      ((fun h : ℝ ↦ diagSquareOrder3RKNN.step (diagSquareField b) h y₀ -
          diagSquareExactSol b y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 4) := by
  refine ⟨by rw [finrank_rknnWeights], ?_⟩
  let M : ℝ := (∑ i : Fin d, |b i * y₀.ofLp i|) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    zero_lt_one
  let r₀ : ℝ := 1 / (2 * M)
  have hr₀_pos : 0 < r₀ := by positivity
  let S : ℝ := ∑ i : Fin d, (2 * |b i| ^ 4 * |y₀.ofLp i| ^ 5) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt S, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have hcoord : ∀ i : Fin d,
      |((diagSquareOrder3RKNN.step (diagSquareField b) h y₀ - diagSquareExactSol b y₀ h).ofLp i)| ≤
        (2 * |b i| ^ 4 * |y₀.ofLp i| ^ 5) * |h ^ 4| := fun i ↦ by
    have hbi_le : |b i * y₀.ofLp i| ≤ M := by
      have hsingle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j * y₀.ofLp j))
        (Finset.mem_univ i)
      dsimp only [M]; linarith
    have hr_le : |b i * y₀.ofLp i * h| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |b i * y₀.ofLp i| * |h| ≤ M * r₀ :=
            mul_le_mul hbi_le hh.le (abs_nonneg _) hM_pos.le
        _ = 1 / 2 := by dsimp only [r₀]; field_simp [hM_pos.ne']
    have hden_ge : 1 / 2 ≤ 1 - b i * y₀.ofLp i * h := by linarith [(abs_le.mp hr_le).2]
    have hden_pos : 0 < 1 - b i * y₀.ofLp i * h := by linarith
    have hdiff_eq :
        (diagSquareOrder3RKNN.step (diagSquareField b) h y₀ - diagSquareExactSol b y₀ h).ofLp i =
          -(b i ^ 4 * (y₀.ofLp i) ^ 5 / (1 - b i * y₀.ofLp i * h)) * h ^ 4 := by
      rw [PiLp.sub_apply, step_diagSquareField_ofLp, diagSquareOrder3RKNN_step_scalar,
        diagSquareExactSol_ofLp_apply]
      exact cubic_geom_sub_inv (hy₀ i) hden_pos.ne'
    rw [hdiff_eq, abs_mul, abs_neg, abs_div, abs_of_pos hden_pos, abs_mul, abs_pow, abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ hden_pos]
    have hnum_nn : 0 ≤ |b i| ^ 4 * |y₀.ofLp i| ^ 5 := by positivity
    nlinarith
  have hnorm_sq : ‖diagSquareOrder3RKNN.step (diagSquareField b) h y₀ -
      diagSquareExactSol b y₀ h‖ ^ 2 ≤ (Real.sqrt S * ‖h ^ 4‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hS_nn, Real.norm_eq_abs,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord i)
    rwa [sq_abs, mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-- `diagSquareOrder3RKNN.step (diagSquareField b)` identically annihilates
`taylorOrderRegularizer 3` along `diagSquareExactSol b y₀` in every dimension `d : ℕ` whenever
`∀ i, y₀.ofLp i ≠ 0`. -/
theorem taylorOrderRegularizer_diagSquareOrder3RKNN_eq_zero {d : ℕ} (b : Fin d → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : ∀ i : Fin d, y₀.ofLp i ≠ 0) :
    taylorOrderRegularizer 3 (diagSquareExactSol b y₀)
      (diagSquareOrder3RKNN.step (diagSquareField b)) y₀ = 0 := by
  have hsol_cd : ContDiffAt ℝ 4 (diagSquareExactSol b y₀) 0 := by
    rw [diagSquareExactSol_def]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.contDiffAt.comp 0
      (contDiffAt_pi.mpr fun i ↦ ?_)
    have hinner : ContDiffAt ℝ 4 (fun h : ℝ ↦ (y₀.ofLp i)⁻¹ - b i * h) 0 :=
      (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
    exact hinner.inv (by simp [hy₀ i])
  have hstep_cd : ContDiffAt ℝ 4
      (fun h : ℝ ↦ diagSquareOrder3RKNN.step (diagSquareField b) h y₀) 0 := by
    have heq : (fun h : ℝ ↦ diagSquareOrder3RKNN.step (diagSquareField b) h y₀) =
        fun h : ℝ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
          y₀.ofLp i * (1 + b i * y₀.ofLp i * h + (b i * y₀.ofLp i * h) ^ 2 +
            (b i * y₀.ofLp i * h) ^ 3) := by
      ext h i; rw [step_diagSquareField_ofLp, diagSquareOrder3RKNN_step_scalar]; rfl
    rw [heq]
    refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)).contDiffAt
    have hr : ContDiff ℝ 4 (fun h : ℝ ↦ b i * y₀.ofLp i * h) := contDiff_const.mul contDiff_id
    exact contDiff_const.mul (((contDiff_const.add hr).add (hr.pow 2)).add (hr.pow 3))
  exact (taylorOrderRegularizer_eq_zero_iff_isBigO (diagSquareExactSol_zero b y₀)
    (diagSquareOrder3RKNN.step_zero_step _ y₀) (hsol_cd.sub hstep_cd)).mpr
    (isBigO_diagSquareOrder3RKNN_step_sub b hy₀).2

end HighDimensionalComplexity

/-! ### Joint Intended-Domain Benchmark Verification -/

section JointBenchmarkWitness

/-- Joint intended-domain witness instantiating concrete parameters across all three benchmark
families:
1. **Van der Pol**: `a = 3 / 2 ∈ (1, 2)` and `y₀ = (-7 / 2, 1) ∈ vanDerPolTrainingBox` with
   `vanDerPolField (3 / 2) y₀ ≠ 0`, `ContDiff ℝ ⊤`, and 6-parameter `RKNNWeights 3` realization of
   `kuttaRK3Tableau` satisfying `IsOrderThree`;
2. **Brusselator**: `a = 1`, `b = 1 ∈ (1 / 2, 2)`, and `z₀ = (2, 5 / 2) ∈ brusselatorTrainingBox`
   with `brusselatorField 1 1 z₀ ≠ 0`, unique equilibrium `(1, 1) ≠ z₀`, and `ContDiff ℝ ⊤`;
3. **High-dimensional linear systems (`d ∈ {1, 2, 4, 8, 16, 32}`)**: constant parameter-space
   dimension `Module.finrank ℝ (RKNNWeights 3) = 6` together with unconditional consistency and
   horizon convergence across every `matrixLinearField A`. -/
theorem joint_benchmark_intended_domain_witness :
    let y₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-7 / 2, 1]
    let z₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 5 / 2]
    ((3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 ∧ y₀ ∈ vanDerPolTrainingBox ∧
      vanDerPolField (3 / 2) y₀ ≠ 0 ∧ ContDiff ℝ ⊤ (vanDerPolField (3 / 2)) ∧
      (∃ θ : RKNNWeights 3, θ.toButcherTableau = kuttaRK3Tableau) ∧
      (∀ θ : RKNNWeights 3, θ.toButcherTableau = kuttaRK3Tableau →
        θ.toButcherTableau.IsOrderThree ∧ Module.finrank ℝ (RKNNWeights 3) = 6)) ∧
    ((1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 ∧ z₀ ∈ brusselatorTrainingBox ∧
      brusselatorField 1 1 z₀ ≠ 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        brusselatorField 1 1 z = 0 ↔ z = brusselatorEquilibrium 1 1) ∧
      brusselatorEquilibrium 1 1 ≠ z₀ ∧ ContDiff ℝ ⊤ (brusselatorField 1 1)) ∧
    (∀ d ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ),
      Module.finrank ℝ (RKNNWeights 3) = 6 ∧
        ∀ (θ : RKNNWeights 3) (A : Matrix (Fin d) (Fin d) ℝ) (T : ℝ)
          (w₀ : EuclideanSpace ℝ (Fin d)),
          IsConsistentIntegrator (θ.step (matrixLinearField A))
            (TauCeti.flowOfLipschitz (matrixLinearField A) (lipschitzWith_matrixLinearField A)) ∧
          IsConvergentOnHorizon (θ.step (matrixLinearField A))
            (fun t ↦ TauCeti.flowOfLipschitz (matrixLinearField A)
              (lipschitzWith_matrixLinearField A) t w₀) T w₀) := by
  intro y₀ z₀
  have hy₀_mem : y₀ ∈ vanDerPolTrainingBox := by
    rw [mem_vanDerPolTrainingBox_iff]
    have h0 : y₀.ofLp 0 = -7 / 2 := rfl
    have h1 : y₀.ofLp 1 = 1 := rfl
    rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩
  have hz₀_mem : z₀ ∈ brusselatorTrainingBox := by
    rw [mem_brusselatorTrainingBox_iff]
    have h0 : z₀.ofLp 0 = 2 := rfl
    have h1 : z₀.ofLp 1 = 5 / 2 := rfl
    rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩
  have hfin3 : Module.finrank ℝ (RKNNWeights 3) = 6 := by rw [finrank_rknnWeights]
  refine ⟨⟨by norm_num, hy₀_mem, vanDerPolField_ne_zero_of_mem_trainingBox (3 / 2) hy₀_mem,
      contDiff_vanDerPolField (3 / 2), exists_rknnWeights_kuttaRK3Tableau,
      fun θ hθ ↦ ⟨hθ ▸ kuttaRK3Tableau_isOrderThree, hfin3⟩⟩,
    ⟨by norm_num, hz₀_mem, brusselatorField_ne_zero_of_mem_trainingBox 1 hz₀_mem,
      brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium one_ne_zero 1, fun heq ↦ ?_,
      contDiff_brusselatorField 1 1⟩,
    fun d _ ↦ ⟨hfin3, fun θ A T w₀ ↦ ⟨isConsistentIntegrator_step_matrixLinearField θ A,
      isConvergentOnHorizon_step_matrixLinearField θ A T w₀⟩⟩⟩
  have h0 : (brusselatorEquilibrium 1 1).ofLp 0 = z₀.ofLp 0 := congrArg (fun w ↦ w.ofLp 0) heq
  have hz0_val : z₀.ofLp 0 = 2 := rfl
  rw [brusselatorEquilibrium_ofLp_zero, hz0_val] at h0; norm_num at h0
end JointBenchmarkWitness

end Papers.arxiv_2105_01303
