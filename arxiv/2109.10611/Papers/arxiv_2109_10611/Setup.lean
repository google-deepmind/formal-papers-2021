module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic

/-!
# Notation, Hilbert Projection, Plant, Reference Model, and Predictor-Form Setup

This module formalizes the foundational notation from Section I and the discrete-time linear
time-invariant plant, reference model, minimum-phase parameter assumptions, polynomial long
division, and predictor-form representation from Section II of Shahab and Miller
(`arXiv:2109.10611v2`).

## Main declarations

- `Papers.arxiv_2109_10611.stdBasisVec`: standard basis vector $\boldsymbol{\mathsf{e}}_j \in
  \mathbb{R}^p$.
- `Papers.arxiv_2109_10611.matMulVec`, `Papers.arxiv_2109_10611.matOpNorm`: Euclidean
  matrix-vector multiplication and induced Euclidean operator norm $\|A\|$.
- `Papers.arxiv_2109_10611.setNorm`: compact set supremum norm $\|\Omega\| = \sup_{x \in \Omega}
  \|x\|$.
- `Papers.arxiv_2109_10611.IsBoundedSeq`, `Papers.arxiv_2109_10611.linftyNorm`: bounded
  discrete-time sequences $\boldsymbol{\ell}_\infty$ and supremum norm
  $\|f\|_\infty = \sup_{t \in \mathbb{Z}} |f(t)|$.
- `Papers.arxiv_2109_10611.nearestPointProj_mem_of_isClosed_convex`,
  `Papers.arxiv_2109_10611.inner_sub_nearestPointProj_le_zero`,
  `Papers.arxiv_2109_10611.norm_nearestPointProj_sub_sq_add_le`,
  `Papers.arxiv_2109_10611.norm_nearestPointProj_sub_le`: Hilbert-space nearest-point projection
  $\mathrm{Proj}_\Omega$ onto nonempty closed convex subsets of $\mathbb{R}^p$.
- `Papers.arxiv_2109_10611.PlantParams`, `Papers.arxiv_2109_10611.SatisfiesPlant`,
  `Papers.arxiv_2109_10611.plantPolyA`, `Papers.arxiv_2109_10611.plantPolyB`: discrete-time
  plant parameters, difference equation, and reciprocal polynomials.
- `Papers.arxiv_2109_10611.RefModelParams`, `Papers.arxiv_2109_10611.weightedOutput`,
  `Papers.arxiv_2109_10611.SatisfiesRefModel`, `Papers.arxiv_2109_10611.refPolyL`,
  `Papers.arxiv_2109_10611.trackingError`, `Papers.arxiv_2109_10611.auxTrackingError`,
  `Papers.arxiv_2109_10611.dStepAheadRefModel`: reference model parameters, weighted output
  $\overline{y}$, tracking errors $\varepsilon$ and $\overline{\varepsilon}$, and $d$-step-ahead
  specialization.
- `Papers.arxiv_2109_10611.HasRootsInOpenUnitDisk`,
  `Papers.arxiv_2109_10611.IsAdmissiblePlantSet`: open-unit-disk root condition and admissible
  compact plant parameter set $\mathcal{S}_{ab}$.
- `Papers.arxiv_2109_10611.divCoeffF`, `Papers.arxiv_2109_10611.alphaCoeff`,
  `Papers.arxiv_2109_10611.betaCoeff`: polynomial long-division quotient and remainder
  coefficients $f_k$, $\alpha_i$, and $\beta_r$.
- `Papers.arxiv_2109_10611.regressorVec`, `Papers.arxiv_2109_10611.predictorParam`,
  `Papers.arxiv_2109_10611.filteredDisturbance`,
  `Papers.arxiv_2109_10611.weightedOutput_add_delay_eq_inner_regressorVec`: regressor $\phi(t)$,
  predictor parameter $\theta^*$, filtered disturbance $\overline{w}(t)$, and predictor-form plant
  identity $\overline{y}(t + d) = \phi(t)^\top \theta^* + \overline{w}(t)$.
- `Papers.arxiv_2109_10611.predictorParamSet`, `Papers.arxiv_2109_10611.beta0Coord`,
  `Papers.arxiv_2109_10611.IsAdmissiblePredictorSet`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_zero_of_known_param`: image set
  $\mathcal{S}_{\alpha\beta}$, convex predictor domain $\mathcal{S}$, uniform lower bound on
  $|\beta_0|$, and known-parameter noise-free exact auxiliary tracking.

## Source correspondence

- Section I (Notation): `Papers.arxiv_2109_10611.stdBasisVec`,
  `Papers.arxiv_2109_10611.matMulVec`, `Papers.arxiv_2109_10611.matOpNorm`,
  `Papers.arxiv_2109_10611.setNorm`, `Papers.arxiv_2109_10611.IsBoundedSeq`,
  `Papers.arxiv_2109_10611.linftyNorm`,
  `Papers.arxiv_2109_10611.nearestPointProj_mem_of_isClosed_convex`,
  `Papers.arxiv_2109_10611.inner_sub_nearestPointProj_le_zero`,
  `Papers.arxiv_2109_10611.norm_nearestPointProj_sub_sq_add_le`,
  `Papers.arxiv_2109_10611.norm_nearestPointProj_sub_le`.
- Section II, Eq. (2):
  `Papers.arxiv_2109_10611.PlantParams`, `Papers.arxiv_2109_10611.SatisfiesPlant`,
  `Papers.arxiv_2109_10611.satisfiesPlant_iff_solve_y`,
  `Papers.arxiv_2109_10611.satisfiesPlant_solve_u`,
  `Papers.arxiv_2109_10611.plantPolyA`, `Papers.arxiv_2109_10611.plantPolyB`.
- Eq. (3), Remark 1:
  `Papers.arxiv_2109_10611.RefModelParams`, `Papers.arxiv_2109_10611.weightedOutput`,
  `Papers.arxiv_2109_10611.weightedOutput_eq`, `Papers.arxiv_2109_10611.SatisfiesRefModel`,
  `Papers.arxiv_2109_10611.refPolyL`, `Papers.arxiv_2109_10611.trackingError`,
  `Papers.arxiv_2109_10611.auxTrackingError`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_weightedOutput_trackingError`,
  `Papers.arxiv_2109_10611.dStepAheadRefModel`,
  `Papers.arxiv_2109_10611.satisfiesRefModel_dStepAhead_iff`.
- Assumption 1: `Papers.arxiv_2109_10611.HasRootsInOpenUnitDisk`,
  `Papers.arxiv_2109_10611.IsAdmissiblePlantSet`,
  `Papers.arxiv_2109_10611.exists_pos_le_abs_b0_of_isAdmissiblePlantSet`.
- Eq. (5), Eq. (8):
  `Papers.arxiv_2109_10611.divCoeffF`,
  `Papers.arxiv_2109_10611.sum_aCoeff_mul_divCoeffF_eq_lCoeff`,
  `Papers.arxiv_2109_10611.alphaCoeff`, `Papers.arxiv_2109_10611.betaCoeff`,
  `Papers.arxiv_2109_10611.sum_divCoeffF_mul_aCoeff_y_eq`,
  `Papers.arxiv_2109_10611.sum_divCoeffF_mul_bCoeff_u_eq`,
  `Papers.arxiv_2109_10611.polyBetaInv_eq_polyFInv_mul_polyBInv`,
  `Papers.arxiv_2109_10611.polyLInv_eq_polyFInv_mul_polyAInv_add`,
  `Papers.arxiv_2109_10611.polyBInv_mul_polyLInv_sub_eq`,
  `Papers.arxiv_2109_10611.regressorVec`, `Papers.arxiv_2109_10611.predictorParam`,
  `Papers.arxiv_2109_10611.filteredDisturbance`,
  `Papers.arxiv_2109_10611.weightedOutput_add_delay_eq_inner_regressorVec`,
  `Papers.arxiv_2109_10611.continuous_predictorParam`,
  `Papers.arxiv_2109_10611.predictorParamSet`,
  `Papers.arxiv_2109_10611.isCompact_predictorParamSet`, `Papers.arxiv_2109_10611.beta0Coord`,
  `Papers.arxiv_2109_10611.IsAdmissiblePredictorSet`,
  `Papers.arxiv_2109_10611.exists_pos_le_abs_beta0Coord`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_zero_of_known_param`.

## Formalization notes

None.
-/

public section

open Filter Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private lemma sum_range_eq_add_Ico (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.Ico m n, f i := by
  rcases Nat.exists_eq_add_of_le h with ⟨k, rfl⟩
  rw [Finset.sum_range_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

lemma continuous_finset_sum_vec {X : Type*} [TopologicalSpace X]
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {ι : Type*} (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : X ↦ (0 : E))
  | @insert a s ha ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact ha_cont.add hs_cont

/-! ### Part 1: Section I Notation and Hilbert Projection onto Closed Convex Sets -/

/-- The standard basis vector $\boldsymbol{\mathsf{e}}_j \in \mathbb{R}^p$ with $1$ at coordinate
$j$ and $0$ elsewhere. -/
noncomputable def stdBasisVec (p : ℕ) (j : Fin p) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (Pi.single j (1 : ℝ))

@[simp]
theorem stdBasisVec_apply (p : ℕ) (j i : Fin p) :
    (stdBasisVec p j).ofLp i = if i = j then 1 else 0 := by
  simp [stdBasisVec]

/-- Left inner product with the $j$-th standard basis vector extracts the $j$-th coordinate. -/
@[simp]
theorem inner_stdBasisVec_left (p : ℕ) (j : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪stdBasisVec p j, x⟫ = x.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [stdBasisVec, dotProduct, Pi.single_apply]

/-- Right inner product with the $j$-th standard basis vector extracts the $j$-th coordinate. -/
@[simp]
theorem inner_stdBasisVec_right (p : ℕ) (j : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪x, stdBasisVec p j⟫ = x.ofLp j := by
  rw [real_inner_comm, inner_stdBasisVec_left]

/-- Every standard basis vector in $\mathbb{R}^p$ has Euclidean norm $1$. -/
@[simp]
theorem norm_stdBasisVec (p : ℕ) (j : Fin p) : ‖stdBasisVec p j‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_stdBasisVec_left, stdBasisVec_apply]
  simp

/-- Basis expansion of any Euclidean vector $x \in \mathbb{R}^p$ in terms of `stdBasisVec`. -/
theorem sum_ofLp_smul_stdBasisVec {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    ∑ j : Fin p, x.ofLp j • stdBasisVec p j = x := by
  ext i
  simp [stdBasisVec_apply]

/-- Characterization of continuity into `EuclideanSpace ℝ (Fin p)` via coordinate functions. -/
theorem continuous_euclideanSpace_iff {X : Type*} [TopologicalSpace X] {p : ℕ}
    (f : X → EuclideanSpace ℝ (Fin p)) :
    Continuous f ↔ ∀ j : Fin p, Continuous (fun x ↦ (f x).ofLp j) := by
  refine ⟨fun hf j ↦ ?_, fun hcoord ↦ ?_⟩
  · have hinner : (fun x ↦ (f x).ofLp j) = fun x ↦ ⟪stdBasisVec p j, f x⟫ := by
      ext x
      exact (inner_stdBasisVec_left p j (f x)).symm
    rw [hinner]
    exact continuous_const.inner hf
  · have hsum : f = fun x ↦ ∑ j : Fin p, (f x).ofLp j • stdBasisVec p j := by
      ext x i
      exact (congr_fun (congr_arg WithLp.ofLp (sum_ofLp_smul_stdBasisVec (f x))) i).symm
    rw [hsum]
    exact continuous_finset_sum_vec Finset.univ fun j _ ↦ (hcoord j).smul continuous_const

/-- Action of a real $p \times q$ matrix $A$ on a Euclidean vector $x \in \mathbb{R}^q$. -/
@[expose] noncomputable def matMulVec {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin A x

@[simp]
theorem matMulVec_ofLp {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    (matMulVec A x).ofLp = A *ᵥ x.ofLp := by
  rfl

@[simp]
theorem matMulVec_zero_right {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    matMulVec A 0 = 0 :=
  map_zero (Matrix.toEuclideanLin A)

@[simp]
theorem matMulVec_add {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matMulVec A (x + y) = matMulVec A x + matMulVec A y :=
  map_add (Matrix.toEuclideanLin A) x y

@[simp]
theorem matMulVec_sub {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matMulVec A (x - y) = matMulVec A x - matMulVec A y :=
  map_sub (Matrix.toEuclideanLin A) x y

@[simp]
theorem matMulVec_smul {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVec A (c • x) = c • matMulVec A x :=
  map_smul (Matrix.toEuclideanLin A) c x

/-- Associativity of matrix multiplication with `matMulVec`. -/
theorem matMulVec_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    matMulVec (A * B) x = matMulVec A (matMulVec B x) := by
  ext i
  simp [Matrix.mulVec_mulVec]

/-- The induced Euclidean operator norm $\|A\| = \sup_{\|x\| \le 1} \|A x\|$ of a real $p \times q$
matrix $A$. -/
@[expose] noncomputable def matOpNorm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- The induced Euclidean operator norm of any matrix is nonnegative. -/
theorem matOpNorm_nonneg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg _

@[simp]
theorem matOpNorm_zero (p q : ℕ) : matOpNorm (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  simp [matOpNorm]

/-- Fundamental operator-norm inequality $\|A x\| \le \|A\| \|x\|$ on Euclidean space. -/
theorem norm_matMulVec_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    ‖matMulVec A x‖ ≤ matOpNorm A * ‖x‖ :=
  ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap x

/-- Submultiplicativity $\|A B\| \le \|A\| \|B\|$ of the induced Euclidean operator norm. -/
theorem matOpNorm_mul_le {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B)) fun x ↦ ?_
  change ‖matMulVec (A * B) x‖ ≤ matOpNorm A * matOpNorm B * ‖x‖
  rw [matMulVec_mul, mul_assoc]
  exact (norm_matMulVec_le A (matMulVec B x)).trans
    (mul_le_mul_of_nonneg_left (norm_matMulVec_le B x) (matOpNorm_nonneg A))

/-- Triangle inequality $\|A + B\| \le \|A\| + \|B\|$ for the induced Euclidean operator norm. -/
theorem matOpNorm_add_le {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  simp only [matOpNorm, map_add]
  exact norm_add_le _ _

/-- Continuity of the induced Euclidean operator norm $A \mapsto \|A\|$. -/
theorem continuous_matOpNorm {p q : ℕ} :
    Continuous (fun A : Matrix (Fin p) (Fin q) ℝ ↦ matOpNorm A) := by
  let L : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  exact continuous_norm.comp hL

/-! ### Compact set norm -/

section SetNorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The supremum norm $\|\Omega\| = \sup_{x \in \Omega} \|x\|$ of a subset $\Omega \subseteq E$. -/
noncomputable def setNorm (Ω : Set E) : ℝ :=
  sSup ((fun x : E ↦ ‖x‖) '' Ω)

/-- Explicit formula for `setNorm`. -/
theorem setNorm_def (Ω : Set E) : setNorm Ω = sSup ((fun x : E ↦ ‖x‖) '' Ω) := by
  rfl

private lemma bddAbove_image_norm_of_isBounded {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    BddAbove ((fun x : E ↦ ‖x‖) '' Ω) := by
  obtain ⟨C, hC⟩ := hΩ.subset_closedBall 0
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : x ∈ Metric.closedBall (0 : E) C := hC hx
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem

/-- Every element $x$ of a bounded set $\Omega$ satisfies $\|x\| \le \|\Omega\|$. -/
theorem norm_le_setNorm_of_mem {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) :
    ‖x‖ ≤ setNorm Ω :=
  le_csSup (bddAbove_image_norm_of_isBounded hΩ) ⟨x, hx, rfl⟩

/-- The set norm $\|\Omega\|$ of a nonempty bounded set $\Omega$ is nonnegative. -/
theorem setNorm_nonneg {Ω : Set E} (hne : Ω.Nonempty) (hΩ : Bornology.IsBounded Ω) :
    0 ≤ setNorm Ω := by
  obtain ⟨x, hx⟩ := hne
  exact (norm_nonneg x).trans (norm_le_setNorm_of_mem hΩ hx)

/-- Any two points $x, y$ in a bounded set $\Omega$ satisfy $\|x - y\| \le 2 \|\Omega\|$. -/
theorem norm_sub_le_two_mul_setNorm {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) : ‖x - y‖ ≤ 2 * setNorm Ω := by
  have hx_le := norm_le_setNorm_of_mem hΩ hx
  have hy_le := norm_le_setNorm_of_mem hΩ hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ setNorm Ω + setNorm Ω := add_le_add hx_le hy_le
    _ = 2 * setNorm Ω := by ring

end SetNorm

/-- On a nonempty compact set $\Omega$, the set norm $\|\Omega\|$ is attained by some
$x \in \Omega$. -/
theorem exists_mem_norm_eq_setNorm {E : Type*} [NormedAddCommGroup E] {Ω : Set E}
    (hK : IsCompact Ω) (hne : Ω.Nonempty) : ∃ x ∈ Ω, ‖x‖ = setNorm Ω := by
  have himg_compact : IsCompact ((fun x : E ↦ ‖x‖) '' Ω) := hK.image continuous_norm
  have himg_ne : ((fun x : E ↦ ‖x‖) '' Ω).Nonempty := hne.image _
  exact himg_compact.sSup_mem himg_ne

/-! ### Bounded sequences ($\boldsymbol{\ell}_\infty$) and supremum norm -/

/-- Predicate asserting that a discrete-time signal $f \colon \mathbb{Z} \to \mathbb{R}$ belongs to
$\boldsymbol{\ell}_\infty$, i.e., $\{|f(t)| \mid t \in \mathbb{Z}\}$ is bounded above. -/
def IsBoundedSeq (f : ℤ → ℝ) : Prop :=
  BddAbove (Set.range (fun t : ℤ ↦ |f t|))

/-- The $\boldsymbol{\ell}_\infty$ supremum norm $\|f\|_\infty = \sup_{t \in \mathbb{Z}} |f(t)|$ of
a discrete-time signal $f \colon \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def linftyNorm (f : ℤ → ℝ) : ℝ :=
  ⨆ t : ℤ, |f t|

/-- Pointwise bound $|f(t)| \le \|f\|_\infty$ for any bounded sequence
$f \in \boldsymbol{\ell}_\infty$. -/
theorem abs_le_linftyNorm {f : ℤ → ℝ} (hf : IsBoundedSeq f) (t : ℤ) :
    |f t| ≤ linftyNorm f :=
  le_ciSup hf t

/-- The $\boldsymbol{\ell}_\infty$ norm of any discrete-time signal is nonnegative. -/
theorem linftyNorm_nonneg (f : ℤ → ℝ) : 0 ≤ linftyNorm f := by
  rw [linftyNorm]
  exact Real.iSup_nonneg fun t ↦ abs_nonneg (f t)

/-- If $|f(t)| \le M$ for all $t \in \mathbb{Z}$ with $M \ge 0$, then $\|f\|_\infty \le M$. -/
theorem linftyNorm_le_of_forall_le {f : ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : ℤ, |f t| ≤ M) :
    linftyNorm f ≤ M :=
  Real.iSup_le h hM

/-- A uniform pointwise bound $|f(t)| \le M$ witnesses that $f \in \boldsymbol{\ell}_\infty$. -/
theorem isBoundedSeq_of_forall_le {f : ℤ → ℝ} (M : ℝ) (h : ∀ t : ℤ, |f t| ≤ M) :
    IsBoundedSeq f := by
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact h t

@[simp]
theorem isBoundedSeq_zero : IsBoundedSeq (fun _ : ℤ ↦ (0 : ℝ)) :=
  isBoundedSeq_of_forall_le 0 fun _ ↦ by simp

@[simp]
theorem linftyNorm_zero : linftyNorm (fun _ : ℤ ↦ (0 : ℝ)) = 0 := by
  simp [linftyNorm]

/-- Closure of $\boldsymbol{\ell}_\infty$ under pointwise addition. -/
theorem IsBoundedSeq.add {f g : ℤ → ℝ} (hf : IsBoundedSeq f) (hg : IsBoundedSeq g) :
    IsBoundedSeq (fun t ↦ f t + g t) :=
  isBoundedSeq_of_forall_le (linftyNorm f + linftyNorm g) fun t ↦
    (abs_add_le (f t) (g t)).trans (add_le_add (abs_le_linftyNorm hf t) (abs_le_linftyNorm hg t))

/-- Closure of $\boldsymbol{\ell}_\infty$ under pointwise subtraction. -/
theorem IsBoundedSeq.sub {f g : ℤ → ℝ} (hf : IsBoundedSeq f) (hg : IsBoundedSeq g) :
    IsBoundedSeq (fun t ↦ f t - g t) :=
  isBoundedSeq_of_forall_le (linftyNorm f + linftyNorm g) fun t ↦
    (abs_sub (f t) (g t)).trans (add_le_add (abs_le_linftyNorm hf t) (abs_le_linftyNorm hg t))

/-- Closure of $\boldsymbol{\ell}_\infty$ under scalar multiplication. -/
theorem IsBoundedSeq.const_mul {f : ℤ → ℝ} (hf : IsBoundedSeq f) (c : ℝ) :
    IsBoundedSeq (fun t ↦ c * f t) :=
  isBoundedSeq_of_forall_le (|c| * linftyNorm f) fun t ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_linftyNorm hf t) (abs_nonneg c)

/-- Closure of $\boldsymbol{\ell}_\infty$ under integer time shifts $t \mapsto f(t - k)$. -/
theorem IsBoundedSeq.comp_sub_int {f : ℤ → ℝ} (hf : IsBoundedSeq f) (k : ℤ) :
    IsBoundedSeq (fun t ↦ f (t - k)) :=
  isBoundedSeq_of_forall_le (linftyNorm f) fun t ↦ abs_le_linftyNorm hf (t - k)

/-- Closure of $\boldsymbol{\ell}_\infty$ under finite sums. -/
theorem IsBoundedSeq.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ → ℝ}
    (hf : ∀ i ∈ s, IsBoundedSeq (f i)) :
    IsBoundedSeq (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_bdd : IsBoundedSeq (f a) := hf a (Finset.mem_insert_self a s)
    have hs_bdd : IsBoundedSeq (fun t ↦ ∑ i ∈ s, f i t) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum := ha_bdd.add hs_bdd
    simpa [Finset.sum_insert ha] using hsum

/-! ### Hilbert projection onto closed convex sets -/

section HilbertProjection

variable {p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin p))}

/-- For any nonempty closed convex subset $\Omega \subseteq \mathbb{R}^p$, the nearest-point
projection $\mathrm{Proj}_\Omega(x) = \pi_\Omega(x)$ belongs to $\Omega$. -/
theorem nearestPointProj_mem_of_isClosed_convex (hKne : Ω.Nonempty) (hKcl : IsClosed Ω)
    (hKcv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin p)) :
    Metric.nearestPointProj Ω x ∈ Ω := by
  have hunp : x ∈ Metric.unpSet Ω := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hKne hKcl hKcv]
    exact mem_univ x
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- Variational inequality for the Hilbert projection $\mathrm{Proj}_\Omega(x)$ onto a nonempty
closed convex set $\Omega \subseteq \mathbb{R}^p$:
$\langle x - \mathrm{Proj}_\Omega(x),\, y - \mathrm{Proj}_\Omega(x) \rangle \le 0$ for all
$y \in \Omega$. -/
theorem inner_sub_nearestPointProj_le_zero (hKne : Ω.Nonempty) (hKcl : IsClosed Ω)
    (hKcv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin p)) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ Ω) :
    ⟪x - Metric.nearestPointProj Ω x, y - Metric.nearestPointProj Ω x⟫ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet Ω := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hKne hKcl hKcv]
    exact mem_univ x
  have hmem : Metric.nearestPointProj Ω x ∈ Metric.metricProjSet Ω x :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hKcv).mp hmem).2 y hy

/-- Obtuse-angle Pythagorean inequality for the Hilbert projection onto a nonempty closed convex
set $\Omega \subseteq \mathbb{R}^p$:
$\|\mathrm{Proj}_\Omega(x) - y\|^2 + \|x - \mathrm{Proj}_\Omega(x)\|^2 \le \|x - y\|^2$
for all $y \in \Omega$. -/
theorem norm_nearestPointProj_sub_sq_add_le (hKne : Ω.Nonempty) (hKcl : IsClosed Ω)
    (hKcv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin p)) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ Ω) :
    ‖Metric.nearestPointProj Ω x - y‖ ^ 2 + ‖x - Metric.nearestPointProj Ω x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  set π := Metric.nearestPointProj Ω x
  have hinner : ⟪x - π, y - π⟫ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero hKne hKcl hKcv x hy
  have hdecomp : x - y = (x - π) - (y - π) := by abel
  have hsq : ‖x - y‖ ^ 2 = ‖x - π‖ ^ 2 - 2 * ⟪x - π, y - π⟫ + ‖y - π‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real]
  have hsymm : ‖π - y‖ = ‖y - π‖ := norm_sub_rev π y
  rw [hsymm]
  linarith

/-- Nonexpansiveness toward any point $y \in \Omega$ of the Hilbert projection onto a nonempty
closed convex set $\Omega \subseteq \mathbb{R}^p$:
$\|\mathrm{Proj}_\Omega(x) - y\| \le \|x - y\|$. -/
theorem norm_nearestPointProj_sub_le (hKne : Ω.Nonempty) (hKcl : IsClosed Ω)
    (hKcv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin p)) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ Ω) :
    ‖Metric.nearestPointProj Ω x - y‖ ≤ ‖x - y‖ := by
  have hsq_add := norm_nearestPointProj_sub_sq_add_le hKne hKcl hKcv x hy
  have hnonneg : 0 ≤ ‖x - Metric.nearestPointProj Ω x‖ ^ 2 := sq_nonneg _
  have hsq : ‖Metric.nearestPointProj Ω x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (Metric.nearestPointProj Ω x - y), norm_nonneg (x - y)]

end HilbertProjection

/-! ### Part 2: Section II Plant, Reference Model, Assumption 1, and Predictor Form -/

/-- Plant parameter structure $\theta = (a_1, \dots, a_n, b_0, \dots, b_m)$ for a discrete-time
LTI plant of output order $n$ and input order $m$. -/
@[ext]
structure PlantParams (n m : ℕ) where
  /-- Output autoregressive coefficients $a_1, \dots, a_n$. -/
  a : Fin n → ℝ
  /-- Input moving-average coefficients $b_0, \dots, b_m$. -/
  b : Fin (m + 1) → ℝ

/-- Extended output coefficient sequence $a_i$ ($i \in \mathbb{N}$), with $a_0 = 1$,
$a_{i+1} = a(i)$ for $i < n$, and $a_i = 0$ for $i > n$. -/
@[expose] def PlantParams.aCoeff {n m : ℕ} (θ : PlantParams n m) : ℕ → ℝ
  | 0 => 1
  | i + 1 => if h : i < n then θ.a ⟨i, h⟩ else 0

/-- Extended input coefficient sequence $b_i$ ($i \in \mathbb{N}$), with $b_i = b(i)$ for
$i \le m$ and $b_i = 0$ for $i > m$. -/
@[expose] def PlantParams.bCoeff {n m : ℕ} (θ : PlantParams n m) (i : ℕ) : ℝ :=
  if h : i < m + 1 then θ.b ⟨i, h⟩ else 0

/-- The high-frequency gain $b_0$ of the plant. -/
@[expose] def PlantParams.b0 {n m : ℕ} (θ : PlantParams n m) : ℝ :=
  θ.b 0

export PlantParams (aCoeff bCoeff b0)

@[simp]
theorem PlantParams.aCoeff_zero {n m : ℕ} (θ : PlantParams n m) : θ.aCoeff 0 = 1 := by
  rfl

@[simp]
theorem PlantParams.aCoeff_succ {n m : ℕ} (θ : PlantParams n m) (i : ℕ) :
    θ.aCoeff (i + 1) = if h : i < n then θ.a ⟨i, h⟩ else 0 := by
  rfl

theorem PlantParams.aCoeff_succ_of_lt {n m : ℕ} (θ : PlantParams n m) {i : ℕ} (h : i < n) :
    θ.aCoeff (i + 1) = θ.a ⟨i, h⟩ := by
  simp [h]

theorem PlantParams.aCoeff_of_gt {n m : ℕ} (θ : PlantParams n m) {i : ℕ} (h : n < i) :
    θ.aCoeff i = 0 := by
  rcases i with _ | i
  · omega
  · have hnot : ¬i < n := by omega
    simp [hnot]

theorem PlantParams.bCoeff_of_lt {n m : ℕ} (θ : PlantParams n m) {i : ℕ} (h : i < m + 1) :
    θ.bCoeff i = θ.b ⟨i, h⟩ := by
  simp [PlantParams.bCoeff, h]

theorem PlantParams.bCoeff_of_ge {n m : ℕ} (θ : PlantParams n m) {i : ℕ} (h : m + 1 ≤ i) :
    θ.bCoeff i = 0 := by
  have hnot : ¬i < m + 1 := by omega
  simp [PlantParams.bCoeff, hnot]

@[simp]
theorem PlantParams.bCoeff_zero {n m : ℕ} (θ : PlantParams n m) : θ.bCoeff 0 = θ.b0 := by
  simp [PlantParams.bCoeff, PlantParams.b0]

/-- Coordinate embedding of `PlantParams n m` into $\mathbb{R}^{n+m+1}$. -/
noncomputable def PlantParams.toVec {n m : ℕ} (θ : PlantParams n m) :
    EuclideanSpace ℝ (Fin (n + m + 1)) :=
  WithLp.toLp 2 fun i : Fin (n + m + 1) ↦
    if h : i.1 < n then θ.a ⟨i.1, h⟩ else θ.b ⟨i.1 - n, by omega⟩

/-- Inverse coordinate map from $\mathbb{R}^{n+m+1}$ to `PlantParams n m`. -/
@[expose] def PlantParams.ofVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + 1))) :
    PlantParams n m where
  a := fun i ↦ v.ofLp ⟨i.1, by omega⟩
  b := fun i ↦ v.ofLp ⟨n + i.1, by omega⟩

@[simp]
theorem PlantParams.toVec_apply {n m : ℕ} (θ : PlantParams n m) (i : Fin (n + m + 1)) :
    (θ.toVec).ofLp i = if h : i.1 < n then θ.a ⟨i.1, h⟩ else θ.b ⟨i.1 - n, by omega⟩ := by
  rfl

@[simp]
theorem PlantParams.ofVec_toVec {n m : ℕ} (θ : PlantParams n m) :
    PlantParams.ofVec θ.toVec = θ := by
  ext i
  · simp [PlantParams.ofVec]
  · simp [PlantParams.ofVec]

@[simp]
theorem PlantParams.toVec_ofVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + 1))) :
    (PlantParams.ofVec v).toVec = v := by
  ext i
  by_cases h : i.1 < n
  · simp [PlantParams.ofVec, h]
  · have heq : n + (i.1 - n) = i.1 := by omega
    simp [PlantParams.ofVec, h, heq]

/-- Topological space structure on `PlantParams n m` induced by `PlantParams.toVec`. -/
noncomputable instance {n m : ℕ} : TopologicalSpace (PlantParams n m) :=
  TopologicalSpace.induced PlantParams.toVec inferInstance

/-- `PlantParams.toVec` is a topological inducing map. -/
theorem PlantParams.isInducing_toVec {n m : ℕ} :
    Topology.IsInducing (@PlantParams.toVec n m) :=
  ⟨rfl⟩

/-- Continuity of `PlantParams.toVec`. -/
theorem PlantParams.continuous_toVec {n m : ℕ} :
    Continuous (@PlantParams.toVec n m) :=
  continuous_induced_dom

/-- Continuity of `PlantParams.ofVec`. -/
theorem PlantParams.continuous_ofVec {n m : ℕ} :
    Continuous (@PlantParams.ofVec n m) := by
  rw [continuous_induced_rng]
  have hcomp : (@PlantParams.toVec n m) ∘ (@PlantParams.ofVec n m) = id := by
    ext v i
    simp
  rw [hcomp]
  exact continuous_id

/-- Homeomorphism between `PlantParams n m` and $\mathbb{R}^{n+m+1}$. -/
noncomputable def PlantParams.homeomorphVec (n m : ℕ) :
    PlantParams n m ≃ₜ EuclideanSpace ℝ (Fin (n + m + 1)) where
  toFun := PlantParams.toVec
  invFun := PlantParams.ofVec
  left_inv := PlantParams.ofVec_toVec
  right_inv := PlantParams.toVec_ofVec
  continuous_toFun := PlantParams.continuous_toVec
  continuous_invFun := PlantParams.continuous_ofVec

/-- Continuity of the $i$-th output parameter coordinate $\theta \mapsto a_i$. -/
theorem PlantParams.continuous_a {n m : ℕ} (i : Fin n) :
    Continuous (fun θ : PlantParams n m ↦ θ.a i) := by
  have hcoord := (continuous_euclideanSpace_iff (@PlantParams.toVec n m)).mp
    PlantParams.continuous_toVec ⟨i.1, by omega⟩
  simpa [i.2] using hcoord

/-- Continuity of the $i$-th input parameter coordinate $\theta \mapsto b_i$. -/
theorem PlantParams.continuous_b {n m : ℕ} (i : Fin (m + 1)) :
    Continuous (fun θ : PlantParams n m ↦ θ.b i) := by
  have hcoord := (continuous_euclideanSpace_iff (@PlantParams.toVec n m)).mp
    PlantParams.continuous_toVec ⟨n + i.1, by omega⟩
  have hnot : ¬(n + i.1 < n) := by omega
  simpa [hnot] using hcoord

/-- Continuity of the extended output coefficient $\theta \mapsto a_i$. -/
theorem PlantParams.continuous_aCoeff {n m : ℕ} (i : ℕ) :
    Continuous (fun θ : PlantParams n m ↦ θ.aCoeff i) := by
  rcases i with _ | i
  · exact continuous_const
  · by_cases h : i < n
    · simpa [h] using PlantParams.continuous_a ⟨i, h⟩
    · simpa [h] using (continuous_const : Continuous fun _ : PlantParams n m ↦ (0 : ℝ))

/-- Continuity of the extended input coefficient $\theta \mapsto b_i$. -/
theorem PlantParams.continuous_bCoeff {n m : ℕ} (i : ℕ) :
    Continuous (fun θ : PlantParams n m ↦ θ.bCoeff i) := by
  by_cases h : i < m + 1
  · simpa [PlantParams.bCoeff, h] using PlantParams.continuous_b ⟨i, h⟩
  · simpa [PlantParams.bCoeff, h] using
      (continuous_const : Continuous fun _ : PlantParams n m ↦ (0 : ℝ))

/-- Continuity of the high-frequency gain $\theta \mapsto b_0$. -/
theorem PlantParams.continuous_b0 {n m : ℕ} :
    Continuous (fun θ : PlantParams n m ↦ θ.b0) :=
  PlantParams.continuous_b 0

/-- Discrete-time LTI plant difference equation at time $t \in \mathbb{Z}$ with delay $d$:
$\sum_{i=0}^n a_i y(t - i) = \sum_{i=0}^m b_i u(t - d - i) + w(t)$. -/
@[expose] def SatisfiesPlant {n m : ℕ} (d : ℕ) (θ : PlantParams n m) (y u w : ℤ → ℝ)
    (t : ℤ) : Prop :=
  ∑ i ∈ Finset.range (n + 1), θ.aCoeff i * y (t - i) =
    (∑ i ∈ Finset.range (m + 1), θ.bCoeff i * u (t - d - i)) + w t

/-- Equivalence between `SatisfiesPlant` and the explicit recursion solving for $y(t)$. -/
theorem satisfiesPlant_iff_solve_y {n m : ℕ} (d : ℕ) (θ : PlantParams n m)
    (y u w : ℤ → ℝ) (t : ℤ) :
    SatisfiesPlant d θ y u w t ↔
      y t = -(∑ i : Fin n, θ.a i * y (t - (i.1 + 1))) +
        (∑ i : Fin (m + 1), θ.b i * u (t - d - i.1)) + w t := by
  rw [SatisfiesPlant, Finset.sum_range_succ']
  have ha : ∑ k ∈ Finset.range n, θ.aCoeff (k + 1) * y (t - ↑(k + 1)) =
      ∑ i : Fin n, θ.a i * y (t - (i.1 + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.2, Nat.cast_add]
  have hb : ∑ i ∈ Finset.range (m + 1), θ.bCoeff i * u (t - d - i) =
      ∑ i : Fin (m + 1), θ.b i * u (t - d - i.1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PlantParams.bCoeff, i.2]
  rw [ha, hb]
  simp only [PlantParams.aCoeff_zero, Nat.cast_zero, sub_zero, one_mul]
  constructor <;> intro h <;> linarith

/-- Explicit formula solving the plant equation for the delayed control input $u(t - d)$ when
$b_0 \ne 0$. -/
theorem satisfiesPlant_solve_u {n m d : ℕ} {θ : PlantParams n m} {y u w : ℤ → ℝ} {t : ℤ}
    (hb0 : θ.b0 ≠ 0) (hplant : SatisfiesPlant d θ y u w t) :
    u (t - d) = (1 / θ.b0) *
      ((∑ i ∈ Finset.range (n + 1), θ.aCoeff i * y (t - i)) -
        (∑ i ∈ Finset.Ico 1 (m + 1), θ.bCoeff i * u (t - d - i)) - w t) := by
  have hsplit : ∑ i ∈ Finset.range (m + 1), θ.bCoeff i * u (t - d - i) =
      θ.b0 * u (t - d) + ∑ i ∈ Finset.Ico 1 (m + 1), θ.bCoeff i * u (t - d - i) := by
    rw [sum_range_eq_add_Ico _ (Nat.le_add_left 1 m)]
    simp
  have hrel : θ.b0 * u (t - d) =
      (∑ i ∈ Finset.range (n + 1), θ.aCoeff i * y (t - i)) -
        (∑ i ∈ Finset.Ico 1 (m + 1), θ.bCoeff i * u (t - d - i)) - w t := by
    have hp := hplant
    rw [SatisfiesPlant, hsplit] at hp
    linarith
  rw [← hrel, one_div, inv_mul_cancel_left₀ hb0]

/-- Reciprocal output polynomial $z^n \mathbf{A}(z^{-1}) = \sum_{i=0}^n a_i z^{n - i}$. -/
noncomputable def plantPolyA {n m : ℕ} (θ : PlantParams n m) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), C (θ.aCoeff i) * X ^ (n - i)

/-- Reciprocal input polynomial $z^m \mathbf{B}(z^{-1}) = \sum_{i=0}^m b_i z^{m - i}$. -/
@[expose] noncomputable def plantPolyB {n m : ℕ} (θ : PlantParams n m) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1), C (θ.bCoeff i) * X ^ (m - i)

/-! ### Reference model and tracking errors -/

/-- Reference model parameter structure $(l_1, \dots, l_{n'}, h_0, \dots, h_{n' - d})$. -/
@[ext]
structure RefModelParams (n' d : ℕ) where
  /-- Denominator coefficients $l_1, \dots, l_{n'}$ of $\mathbf{L}(z^{-1})$. -/
  l : Fin n' → ℝ
  /-- Numerator coefficients $h_0, \dots, h_{n'-d}$ of $\mathbf{H}(z^{-1})$. -/
  h : Fin (n' - d + 1) → ℝ

/-- Extended denominator coefficient sequence $l_i$ ($i \in \mathbb{N}$), with $l_0 = 1$,
$l_{i+1} = l(i)$ for $i < n'$, and $l_i = 0$ for $i > n'$. -/
@[expose] def RefModelParams.lCoeff {n' d : ℕ} (ref : RefModelParams n' d) : ℕ → ℝ
  | 0 => 1
  | i + 1 => if h : i < n' then ref.l ⟨i, h⟩ else 0

/-- Extended numerator coefficient sequence $h_i$ ($i \in \mathbb{N}$), with $h_i = h(i)$ for
$i \le n' - d$ and $h_i = 0$ for $i > n' - d$. -/
@[expose] def RefModelParams.hCoeff {n' d : ℕ} (ref : RefModelParams n' d) (i : ℕ) : ℝ :=
  if h : i < n' - d + 1 then ref.h ⟨i, h⟩ else 0

export RefModelParams (lCoeff hCoeff)

@[simp]
theorem RefModelParams.lCoeff_zero {n' d : ℕ} (ref : RefModelParams n' d) :
    ref.lCoeff 0 = 1 := by
  rfl

@[simp]
theorem RefModelParams.lCoeff_succ {n' d : ℕ} (ref : RefModelParams n' d) (i : ℕ) :
    ref.lCoeff (i + 1) = if h : i < n' then ref.l ⟨i, h⟩ else 0 := by
  rfl

theorem RefModelParams.lCoeff_of_gt {n' d : ℕ} (ref : RefModelParams n' d) {i : ℕ}
    (h : n' < i) : ref.lCoeff i = 0 := by
  rcases i with _ | i
  · omega
  · have hnot : ¬i < n' := by omega
    simp [hnot]

/-- Weighted system output $\overline{y}(t) = \sum_{j=0}^{n'} l_j y(t - j)$. -/
@[expose] def weightedOutput {n' d : ℕ} (ref : RefModelParams n' d) (y : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (n' + 1), ref.lCoeff j * y (t - j)

/-- Expansion $\overline{y}(t) = y(t) + \sum_{j=1}^{n'} l_j y(t - j)$ splitting off the leading
$j = 0$ term. -/
theorem weightedOutput_eq {n' d : ℕ} (ref : RefModelParams n' d) (y : ℤ → ℝ) (t : ℤ) :
    weightedOutput ref y t = y t + ∑ j : Fin n', ref.l j * y (t - (j.1 + 1)) := by
  rw [weightedOutput, Finset.sum_range_succ']
  have hl : ∑ k ∈ Finset.range n', ref.lCoeff (k + 1) * y (t - ↑(k + 1)) =
      ∑ j : Fin n', ref.l j * y (t - (j.1 + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2, Nat.cast_add]
  rw [hl]
  simp [add_comm]

/-- Discrete-time reference model difference equation at time $t \in \mathbb{Z}$:
$\overline{y}^*(t) = \sum_{i=0}^{n'-d} h_i r(t - d - i)$. -/
@[expose] def SatisfiesRefModel {n' d : ℕ} (ref : RefModelParams n' d) (yStar r : ℤ → ℝ)
    (t : ℤ) : Prop :=
  weightedOutput ref yStar t =
    ∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t - d - i)

/-- Reciprocal reference denominator polynomial
$z^{n'} \mathbf{L}(z^{-1}) = \sum_{i=0}^{n'} l_i z^{n' - i}$. -/
@[expose] noncomputable def refPolyL {n' d : ℕ} (ref : RefModelParams n' d) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n' + 1), C (ref.lCoeff i) * X ^ (n' - i)

/-- The output tracking error $\varepsilon(t) = y(t) - y^*(t)$. -/
@[expose] def trackingError (y yStar : ℤ → ℝ) (t : ℤ) : ℝ :=
  y t - yStar t

/-- The auxiliary (filtered) tracking error
$\overline{\varepsilon}(t) = \overline{y}(t) - \overline{y}^*(t)$. -/
@[expose] def auxTrackingError {n' d : ℕ} (ref : RefModelParams n' d) (y yStar : ℤ → ℝ)
    (t : ℤ) : ℝ :=
  weightedOutput ref y t - weightedOutput ref yStar t

/-- Linearity of `weightedOutput` expressing the auxiliary tracking error as the weighted output
of the tracking error:
$\overline{\varepsilon}(t) = \sum_{j=0}^{n'} l_j \varepsilon(t - j)$. -/
theorem auxTrackingError_eq_weightedOutput_trackingError {n' d : ℕ} (ref : RefModelParams n' d)
    (y yStar : ℤ → ℝ) (t : ℤ) :
    auxTrackingError ref y yStar t = weightedOutput ref (trackingError y yStar) t := by
  simp only [auxTrackingError, weightedOutput, trackingError, ← Finset.sum_sub_distrib, mul_sub]

/-- The $d$-step-ahead reference model specialization with $\mathbf{L}(z^{-1}) = 1$ ($l_j = 0$)
and $\mathbf{H}(z^{-1}) = 1$ ($h_0 = 1$, $h_i = 0$ for $i \ge 1$). -/
@[expose] def dStepAheadRefModel (n' d : ℕ) : RefModelParams n' d where
  l := fun _ ↦ 0
  h := fun i ↦ if i.1 = 0 then 1 else 0

@[simp]
theorem weightedOutput_dStepAheadRefModel (n' d : ℕ) (y : ℤ → ℝ) (t : ℤ) :
    weightedOutput (dStepAheadRefModel n' d) y t = y t := by
  rw [weightedOutput_eq]
  simp [dStepAheadRefModel]

/-- For the $d$-step-ahead reference model (with $d \le n'$), the reference model equation reduces
to the pure delay $y^*(t) = r(t - d)$. -/
theorem satisfiesRefModel_dStepAhead_iff {n' d : ℕ} (hd : d ≤ n') (yStar r : ℤ → ℝ) (t : ℤ) :
    SatisfiesRefModel (dStepAheadRefModel n' d) yStar r t ↔ yStar t = r (t - d) := by
  have hpos : 1 ≤ n' - d + 1 :=
    le_trans (by simp : 1 ≤ n' - n' + 1) (Nat.add_le_add_right (Nat.sub_le_sub_left hd n') 1)
  rw [SatisfiesRefModel, weightedOutput_dStepAheadRefModel, sum_range_eq_add_Ico _ hpos]
  have htail : ∑ i ∈ Finset.Ico 1 (n' - d + 1),
      (dStepAheadRefModel n' d).hCoeff i * r (t - d - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_mem := Finset.mem_Ico.mp hi
    have hi_ne : i ≠ 0 := by omega
    simp [RefModelParams.hCoeff, dStepAheadRefModel, hi_mem.2, hi_ne]
  rw [htail, add_zero, Finset.sum_range_one]
  simp [RefModelParams.hCoeff, dStepAheadRefModel]

/-! ### Assumption 1: Admissible Plant Parameter Set -/

/-- Predicate asserting that every complex root of a real polynomial $P$ lies strictly inside the
open unit disk $\{z \in \mathbb{C} \mid |z| < 1\}$. -/
@[expose] def HasRootsInOpenUnitDisk (P : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ < 1

/-- Admissibility predicate for the plant parameter set $\mathcal{S}_{ab}$:
$\mathcal{S}_{ab}$ is nonempty and compact, every $\theta \in \mathcal{S}_{ab}$ has $b_0 \ne 0$
and minimum-phase numerator polynomial $z^m \mathbf{B}(z^{-1})$, and $b_0$ has constant sign across
$\mathcal{S}_{ab}$. -/
@[expose] def IsAdmissiblePlantSet {n m : ℕ} (S_ab : Set (PlantParams n m)) : Prop :=
  IsCompact S_ab ∧ S_ab.Nonempty ∧
    (∀ θ ∈ S_ab, θ.b0 ≠ 0 ∧ HasRootsInOpenUnitDisk (plantPolyB θ)) ∧
    (∀ θ₁ ∈ S_ab, ∀ θ₂ ∈ S_ab, 0 < θ₁.b0 * θ₂.b0)

/-- On any admissible plant parameter set $\mathcal{S}_{ab}$, the high-frequency gain magnitude
$|b_0|$ is uniformly bounded below by a positive constant $b_{\min} > 0$. -/
theorem exists_pos_le_abs_b0_of_isAdmissiblePlantSet {n m : ℕ} {S_ab : Set (PlantParams n m)}
    (hS : IsAdmissiblePlantSet S_ab) :
    ∃ b_min > 0, ∀ θ ∈ S_ab, b_min ≤ |θ.b0| := by
  rcases hS with ⟨hK, hne, hmin, _⟩
  have hcont : ContinuousOn (fun θ : PlantParams n m ↦ |θ.b0|) S_ab :=
    (continuous_abs.comp PlantParams.continuous_b0).continuousOn
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := hK.exists_isMinOn hne hcont
  refine ⟨|θ₀.b0|, abs_pos.mpr (hmin θ₀ hθ₀_mem).1, fun θ hθ ↦ hθ₀_min hθ⟩

/-! ### Polynomial Long Division and Predictor Form -/

/-- Recursive polynomial long-division quotient coefficients $f_k$ ($k \in \mathbb{N}$) satisfying
$\sum_{j=0}^k a_j f_{k-j} = l_k$ with $a_0 = 1$ and $f_0 = 1$. -/
def divCoeffF {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    ref.lCoeff (k + 1) -
      ∑ j ∈ (Finset.Ico 1 (k + 2)).attach,
        θ.aCoeff j.1 * divCoeffF θ ref (k + 1 - j.1)
  termination_by k => k
  decreasing_by
    have hj := Finset.mem_Ico.mp j.2
    omega

@[simp]
theorem divCoeffF_zero {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) :
    divCoeffF θ ref 0 = 1 :=
  divCoeffF.eq_1 θ ref

/-- Unfolding recurrence for `divCoeffF` at $k + 1$. -/
theorem divCoeffF_succ {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) (k : ℕ) :
    divCoeffF θ ref (k + 1) =
      ref.lCoeff (k + 1) -
        ∑ j ∈ Finset.Ico 1 (k + 2), θ.aCoeff j * divCoeffF θ ref (k + 1 - j) := by
  rw [divCoeffF, Finset.sum_attach (Finset.Ico 1 (k + 2))
    (fun j ↦ θ.aCoeff j * divCoeffF θ ref (k + 1 - j))]

/-- Unfolding recurrence for `divCoeffF` for any $k \ge 1$. -/
theorem divCoeffF_of_pos {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    {k : ℕ} (hk : 1 ≤ k) :
    divCoeffF θ ref k =
      ref.lCoeff k -
        ∑ j ∈ Finset.Ico 1 (k + 1), θ.aCoeff j * divCoeffF θ ref (k - j) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  rw [Nat.add_comm 1 m, divCoeffF_succ]

/-- Fundamental convolution identity $\sum_{j=0}^k a_j f_{k-j} = l_k$ for the long-division
quotient coefficients. -/
theorem sum_aCoeff_mul_divCoeffF_eq_lCoeff {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), θ.aCoeff j * divCoeffF θ ref (k - j) = ref.lCoeff k := by
  rcases k with _ | k
  · simp
  · rw [sum_range_eq_add_Ico _ (Nat.le_add_left 1 (k + 1))]
    simp only [Finset.sum_range_one, PlantParams.aCoeff_zero, Nat.sub_zero, one_mul,
      divCoeffF_succ]
    ring

/-- Commuted convolution identity $\sum_{j=0}^k f_j a_{k-j} = l_k$. -/
theorem sum_divCoeffF_mul_aCoeff_eq_lCoeff {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), divCoeffF θ ref j * θ.aCoeff (k - j) = ref.lCoeff k := by
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hcongr : ∑ j ∈ Finset.range (k + 1),
      divCoeffF θ ref (k - j) * θ.aCoeff (k - (k - j)) =
      ∑ j ∈ Finset.range (k + 1), θ.aCoeff j * divCoeffF θ ref (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.sub_sub_self hj_le, mul_comm]
  rw [hcongr, sum_aCoeff_mul_divCoeffF_eq_lCoeff]

/-- Remainder coefficients $\alpha_i = l_{d+i} - \sum_{k=0}^{d-1} f_k a_{d+i-k}$ from the
$d$-step polynomial division of $\mathbf{L}(z^{-1})$ by $\mathbf{A}(z^{-1})$. -/
@[expose] def alphaCoeff {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (i : ℕ) : ℝ :=
  ref.lCoeff (d + i) - ∑ k ∈ Finset.range d, divCoeffF θ ref k * θ.aCoeff (d + i - k)

/-- For $1 \le d$, $n' \le n$, and $i \ge n$, the remainder coefficient $\alpha_i$ vanishes. -/
theorem alphaCoeff_eq_zero_of_ge {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (hd : 1 ≤ d) (hn' : n' ≤ n) {i : ℕ} (hi : n ≤ i) :
    alphaCoeff θ ref i = 0 := by
  rw [alphaCoeff, ref.lCoeff_of_gt (by omega)]
  have hsum : ∑ k ∈ Finset.range d, divCoeffF θ ref k * θ.aCoeff (d + i - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < d := Finset.mem_range.mp hk
    rw [θ.aCoeff_of_gt (by omega), mul_zero]
  rw [hsum, sub_zero]

/-- Product coefficients $\beta_r = \sum_{k=0}^{\min(d-1, r)} f_k b_{r-k}$ of
$\boldsymbol{\beta}(z^{-1}) = \mathbf{F}(z^{-1}) \mathbf{B}(z^{-1})$. -/
@[expose] def betaCoeff {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range d, if k ≤ r then divCoeffF θ ref k * θ.bCoeff (r - k) else 0

/-- The leading predictor input coefficient satisfies $\beta_0 = b_0$ whenever $d \ge 1$. -/
@[simp]
theorem betaCoeff_zero {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (hd : 1 ≤ d) : betaCoeff θ ref 0 = θ.b0 := by
  rw [betaCoeff, sum_range_eq_add_Ico _ hd]
  have htail : ∑ k ∈ Finset.Ico 1 d,
      (if k ≤ 0 then divCoeffF θ ref k * θ.bCoeff (0 - k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_pos : ¬k ≤ 0 := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    simp [hk_pos]
  rw [htail, add_zero, Finset.sum_range_one]
  simp

/-- For $r \ge m + d$, the product coefficient $\beta_r$ vanishes. -/
theorem betaCoeff_eq_zero_of_ge {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    {r : ℕ} (hr : m + d ≤ r) : betaCoeff θ ref r = 0 := by
  rw [betaCoeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k < d := Finset.mem_range.mp hk
  have hb : θ.bCoeff (r - k) = 0 := θ.bCoeff_of_ge (by omega)
  simp [hb]

/-- Reciprocal polynomial $\mathbf{A}(X) = \sum_{i=0}^n a_i X^i$ in $X = z^{-1}$. -/
noncomputable def polyAInv {n m : ℕ} (θ : PlantParams n m) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), C (θ.aCoeff i) * X ^ i

/-- Reciprocal polynomial $\mathbf{B}(X) = \sum_{i=0}^m b_i X^i$ in $X = z^{-1}$. -/
noncomputable def polyBInv {n m : ℕ} (θ : PlantParams n m) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1), C (θ.bCoeff i) * X ^ i

/-- Reciprocal polynomial $\mathbf{L}(X) = \sum_{i=0}^{n'} l_i X^i$ in $X = z^{-1}$. -/
noncomputable def polyLInv {n' d : ℕ} (ref : RefModelParams n' d) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n' + 1), C (ref.lCoeff i) * X ^ i

/-- Quotient polynomial $\mathbf{F}(X) = \sum_{k=0}^{d-1} f_k X^k$ in $X = z^{-1}$. -/
noncomputable def polyFInv {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) :
    Polynomial ℝ :=
  ∑ k ∈ Finset.range d, C (divCoeffF θ ref k) * X ^ k

/-- Remainder polynomial $\boldsymbol{\alpha}(X) = \sum_{i=0}^{n-1} \alpha_i X^i$ in
$X = z^{-1}$. -/
noncomputable def polyAlphaInv {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) :
    Polynomial ℝ :=
  ∑ i ∈ Finset.range n, C (alphaCoeff θ ref i) * X ^ i

/-- Product polynomial $\boldsymbol{\beta}(X) = \sum_{r=0}^{m+d-1} \beta_r X^r$ in $X = z^{-1}$. -/
noncomputable def polyBetaInv {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) :
    Polynomial ℝ :=
  ∑ r ∈ Finset.range (m + d), C (betaCoeff θ ref r) * X ^ r

/-- Time-domain operator identity for the polynomial long division
$\mathbf{L}(z^{-1}) = \mathbf{F}(z^{-1})\mathbf{A}(z^{-1}) + z^{-d}\boldsymbol{\alpha}(z^{-1})$:
for any output sequence $y \colon \mathbb{Z} \to \mathbb{R}$, $1 \le d$, and $n' \le n$,
$\sum_{k=0}^{d-1} f_k \sum_{j=0}^n a_j y(t + d - k - j)
= \overline{y}(t + d) - \sum_{i=0}^{n-1} \alpha_i y(t - i)$. -/
theorem sum_divCoeffF_mul_aCoeff_y_eq {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) (y : ℤ → ℝ) (t : ℤ) :
    ∑ k ∈ Finset.range d,
      divCoeffF θ ref k * (∑ j ∈ Finset.range (n + 1), θ.aCoeff j * y (t + d - k - j)) =
      weightedOutput ref y (t + d) - ∑ i ∈ Finset.range n, alphaCoeff θ ref i * y (t - i) := by
  have hinner (k : ℕ) (hk : k < d) :
      ∑ j ∈ Finset.range (n + 1), θ.aCoeff j * y (t + d - k - j) =
        ∑ s ∈ Finset.range (d + n),
          (if k ≤ s then θ.aCoeff (s - k) else 0) * y (t + d - s) := by
    have hsplit1 : k + (n + 1) ≤ d + n := by omega
    rw [sum_range_eq_add_Ico _ hsplit1]
    have htail : ∑ s ∈ Finset.Ico (k + (n + 1)) (d + n),
        (if k ≤ s then θ.aCoeff (s - k) else 0) * y (t + d - s) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_ge : k + (n + 1) ≤ s := (Finset.mem_Ico.mp hs).1
      have ha : θ.aCoeff (s - k) = 0 := θ.aCoeff_of_gt (by omega)
      simp [ha]
    rw [htail, add_zero, sum_range_eq_add_Ico _ (Nat.le_add_right k (n + 1))]
    have hhead : ∑ s ∈ Finset.range k,
        (if k ≤ s then θ.aCoeff (s - k) else 0) * y (t + d - s) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_lt : s < k := Finset.mem_range.mp hs
      have hnot : ¬k ≤ s := by omega
      simp [hnot]
    rw [hhead, zero_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkj : k ≤ k + j := Nat.le_add_right k j
    simp only [hkj, ↓reduceIte, Nat.add_sub_cancel_left]
    push_cast
    ring_nf
  have hrew : ∑ k ∈ Finset.range d,
      divCoeffF θ ref k * (∑ j ∈ Finset.range (n + 1), θ.aCoeff j * y (t + d - k - j)) =
      ∑ s ∈ Finset.range (d + n),
        (∑ k ∈ Finset.range d,
          if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) * y (t + d - s) := by
    calc ∑ k ∈ Finset.range d,
          divCoeffF θ ref k * (∑ j ∈ Finset.range (n + 1), θ.aCoeff j * y (t + d - k - j))
      _ = ∑ k ∈ Finset.range d, ∑ s ∈ Finset.range (d + n),
            (if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) * y (t + d - s) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hinner k (Finset.mem_range.mp hk), Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ s ∈ Finset.range (d + n), ∑ k ∈ Finset.range d,
            (if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) * y (t + d - s) :=
          Finset.sum_comm
      _ = ∑ s ∈ Finset.range (d + n),
            (∑ k ∈ Finset.range d,
              if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) * y (t + d - s) := by
          refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hrew, Finset.sum_range_add]
  have hfirst : ∑ s ∈ Finset.range d,
      (∑ k ∈ Finset.range d,
        if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) * y (t + d - s) =
      ∑ s ∈ Finset.range d, ref.lCoeff s * y (t + d - s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s + 1 ≤ d := Finset.mem_range.mp hs
    rw [sum_range_eq_add_Ico _ hs_lt]
    have htail : ∑ k ∈ Finset.Ico (s + 1) d,
        (if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_gt : s + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hnot : ¬k ≤ s := by omega
      simp [hnot]
    rw [htail, add_zero]
    have hhead : ∑ k ∈ Finset.range (s + 1),
        (if k ≤ s then divCoeffF θ ref k * θ.aCoeff (s - k) else 0) =
        ∑ k ∈ Finset.range (s + 1), divCoeffF θ ref k * θ.aCoeff (s - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hk_le]
    rw [hhead, sum_divCoeffF_mul_aCoeff_eq_lCoeff]
  have hsecond : ∑ i ∈ Finset.range n,
      (∑ k ∈ Finset.range d,
        if k ≤ d + i then divCoeffF θ ref k * θ.aCoeff (d + i - k) else 0) *
        y (t + d - ↑(d + i)) =
      (∑ i ∈ Finset.range n, ref.lCoeff (d + i) * y (t + d - ↑(d + i))) -
        (∑ i ∈ Finset.range n, alphaCoeff θ ref i * y (t - i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hall : ∑ k ∈ Finset.range d,
        (if k ≤ d + i then divCoeffF θ ref k * θ.aCoeff (d + i - k) else 0) =
        ∑ k ∈ Finset.range d, divCoeffF θ ref k * θ.aCoeff (d + i - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < d := Finset.mem_range.mp hk
      have hk_le : k ≤ d + i := by omega
      simp [hk_le]
    rw [hall]
    have harg : y (t + d - ↑(d + i)) = y (t - i) := by
      congr 1
      push_cast
      ring
    rw [harg, alphaCoeff]
    ring
  rw [hfirst, hsecond, ← add_sub_assoc,
    ← Finset.sum_range_add (fun s ↦ ref.lCoeff s * y (t + d - s)) d n]
  congr 1
  rw [weightedOutput]
  have hle : n' + 1 ≤ d + n := by omega
  rw [sum_range_eq_add_Ico _ hle]
  have hzero : ∑ s ∈ Finset.Ico (n' + 1) (d + n), ref.lCoeff s * y (t + d - s) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_gt : n' < s := (Finset.mem_Ico.mp hs).1
    rw [ref.lCoeff_of_gt hs_gt, zero_mul]
  rw [hzero, add_zero]

/-- Time-domain operator identity for $\boldsymbol{\beta}(z^{-1}) =
\mathbf{F}(z^{-1})\mathbf{B}(z^{-1})$:
for any input sequence $u \colon \mathbb{Z} \to \mathbb{R}$,
$\sum_{k=0}^{d-1} f_k \sum_{j=0}^m b_j u(t - k - j)
= \sum_{r=0}^{m+d-1} \beta_r u(t - r)$. -/
theorem sum_divCoeffF_mul_bCoeff_u_eq {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (u : ℤ → ℝ) (t : ℤ) :
    ∑ k ∈ Finset.range d,
      divCoeffF θ ref k * (∑ j ∈ Finset.range (m + 1), θ.bCoeff j * u (t - k - j)) =
      ∑ r ∈ Finset.range (m + d), betaCoeff θ ref r * u (t - r) := by
  have hinner (k : ℕ) (hk : k < d) :
      ∑ j ∈ Finset.range (m + 1), θ.bCoeff j * u (t - k - j) =
        ∑ r ∈ Finset.range (m + d),
          (if k ≤ r then θ.bCoeff (r - k) else 0) * u (t - r) := by
    have hsplit1 : k + (m + 1) ≤ m + d := by omega
    rw [sum_range_eq_add_Ico _ hsplit1]
    have htail : ∑ r ∈ Finset.Ico (k + (m + 1)) (m + d),
        (if k ≤ r then θ.bCoeff (r - k) else 0) * u (t - r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_ge : k + (m + 1) ≤ r := (Finset.mem_Ico.mp hr).1
      have hb : θ.bCoeff (r - k) = 0 := θ.bCoeff_of_ge (by omega)
      simp [hb]
    rw [htail, add_zero, sum_range_eq_add_Ico _ (Nat.le_add_right k (m + 1))]
    have hhead : ∑ r ∈ Finset.range k,
        (if k ≤ r then θ.bCoeff (r - k) else 0) * u (t - r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < k := Finset.mem_range.mp hr
      have hnot : ¬k ≤ r := by omega
      simp [hnot]
    rw [hhead, zero_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkj : k ≤ k + j := Nat.le_add_right k j
    simp only [hkj, ↓reduceIte, Nat.add_sub_cancel_left]
    push_cast
    ring_nf
  calc ∑ k ∈ Finset.range d,
        divCoeffF θ ref k * (∑ j ∈ Finset.range (m + 1), θ.bCoeff j * u (t - k - j))
    _ = ∑ k ∈ Finset.range d, ∑ r ∈ Finset.range (m + d),
          (if k ≤ r then divCoeffF θ ref k * θ.bCoeff (r - k) else 0) * u (t - r) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hinner k (Finset.mem_range.mp hk), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ r ∈ Finset.range (m + d), ∑ k ∈ Finset.range d,
          (if k ≤ r then divCoeffF θ ref k * θ.bCoeff (r - k) else 0) * u (t - r) :=
        Finset.sum_comm
    _ = ∑ r ∈ Finset.range (m + d), betaCoeff θ ref r * u (t - r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [betaCoeff, Finset.sum_mul]

private lemma coeff_finset_sum {ι : Type*} (S : Finset ι) (P : ι → Polynomial ℝ) (s : ℕ) :
    (∑ i ∈ S, P i).coeff s = ∑ i ∈ S, (P i).coeff s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_C_mul_X_pow (c : ℕ → ℝ) (N s : ℕ) :
    (∑ i ∈ Finset.range N, C (c i) * X ^ i).coeff s =
      ∑ i ∈ Finset.range N, c i * (if s = i then 1 else 0) := by
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow]

private lemma coeff_X_pow_mul_sum_C_mul_X_pow (c : ℕ → ℝ) (d N s : ℕ) :
    (X ^ d * ∑ i ∈ Finset.range N, C (c i) * X ^ i).coeff s =
      ∑ i ∈ Finset.range N, c i * (if s = d + i then 1 else 0) := by
  rw [Finset.mul_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : X ^ d * (C (c i) * X ^ i) = C (c i) * X ^ (d + i) := by
    rw [pow_add]
    ring
  rw [hmul, coeff_C_mul, coeff_X_pow]

private lemma coeff_mul_sum_C_mul_X_pow (f a : ℕ → ℝ) (d M s : ℕ) :
    ((∑ k ∈ Finset.range d, C (f k) * X ^ k) *
      (∑ j ∈ Finset.range M, C (a j) * X ^ j)).coeff s =
      ∑ k ∈ Finset.range d, f k *
        (∑ j ∈ Finset.range M, a j * (if s = k + j then 1 else 0)) := by
  rw [Finset.sum_mul, coeff_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, coeff_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : C (f k) * X ^ k * (C (a j) * X ^ j) = C (f k * a j) * X ^ (k + j) := by
    rw [map_mul, pow_add]
    ring
  rw [hmul, coeff_C_mul, coeff_X_pow, mul_assoc]

/-- Polynomial product identity $\boldsymbol{\beta}(X) = \mathbf{F}(X)\mathbf{B}(X)$ in
$X = z^{-1}$. -/
theorem polyBetaInv_eq_polyFInv_mul_polyBInv {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) :
    polyBetaInv θ ref = polyFInv θ ref * polyBInv θ := by
  ext s
  rw [polyBetaInv, polyFInv, polyBInv, coeff_sum_C_mul_X_pow, coeff_mul_sum_C_mul_X_pow]
  have hu := sum_divCoeffF_mul_bCoeff_u_eq θ ref (fun τ : ℤ ↦ if -τ = (s : ℤ) then 1 else 0) 0
  have hlhs : ∑ k ∈ Finset.range d, divCoeffF θ ref k *
      (∑ j ∈ Finset.range (m + 1),
        θ.bCoeff j * (if -(0 - (k : ℤ) - (j : ℤ)) = (s : ℤ) then 1 else 0)) =
      ∑ k ∈ Finset.range d, divCoeffF θ ref k *
        (∑ j ∈ Finset.range (m + 1), θ.bCoeff j * (if s = k + j then 1 else 0)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hiff : (-(0 - (k : ℤ) - (j : ℤ)) = (s : ℤ)) ↔ s = k + j := by omega
    exact if_congr hiff rfl rfl
  have hrhs : ∑ r ∈ Finset.range (m + d),
      betaCoeff θ ref r * (if -(0 - (r : ℤ)) = (s : ℤ) then 1 else 0) =
      ∑ r ∈ Finset.range (m + d), betaCoeff θ ref r * (if s = r then 1 else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hiff : (-(0 - (r : ℤ)) = (s : ℤ)) ↔ s = r := by omega
    exact if_congr hiff rfl rfl
  linarith

/-- Polynomial long-division identity
$\mathbf{L}(X) = \mathbf{F}(X)\mathbf{A}(X) + X^d \boldsymbol{\alpha}(X)$ in $X = z^{-1}$ for
$1 \le d$ and $n' \le n$. -/
theorem polyLInv_eq_polyFInv_mul_polyAInv_add {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) :
    polyLInv ref = polyFInv θ ref * polyAInv θ + X ^ d * polyAlphaInv θ ref := by
  ext s
  rw [coeff_add, polyLInv, polyFInv, polyAInv, polyAlphaInv, coeff_sum_C_mul_X_pow,
    coeff_mul_sum_C_mul_X_pow, coeff_X_pow_mul_sum_C_mul_X_pow]
  have hy := sum_divCoeffF_mul_aCoeff_y_eq θ ref hd hn'
    (fun τ : ℤ ↦ if (d : ℤ) - τ = (s : ℤ) then 1 else 0) 0
  have hlhs : ∑ k ∈ Finset.range d, divCoeffF θ ref k *
      (∑ j ∈ Finset.range (n + 1),
        θ.aCoeff j *
          (if (d : ℤ) - (0 + (d : ℤ) - (k : ℤ) - (j : ℤ)) = (s : ℤ) then 1 else 0)) =
      ∑ k ∈ Finset.range d, divCoeffF θ ref k *
        (∑ j ∈ Finset.range (n + 1), θ.aCoeff j * (if s = k + j then 1 else 0)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hiff :
        ((d : ℤ) - (0 + (d : ℤ) - (k : ℤ) - (j : ℤ)) = (s : ℤ)) ↔ s = k + j := by
      omega
    exact if_congr hiff rfl rfl
  have hwo : weightedOutput ref (fun τ : ℤ ↦ if (d : ℤ) - τ = (s : ℤ) then 1 else 0) (0 + d) =
      ∑ i ∈ Finset.range (n' + 1), ref.lCoeff i * (if s = i then 1 else 0) := by
    rw [weightedOutput]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hiff : ((d : ℤ) - (0 + (d : ℤ) - (i : ℤ)) = (s : ℤ)) ↔ s = i := by omega
    exact if_congr hiff rfl rfl
  have hal : ∑ i ∈ Finset.range n,
      alphaCoeff θ ref i * (if (d : ℤ) - (0 - (i : ℤ)) = (s : ℤ) then 1 else 0) =
      ∑ i ∈ Finset.range n, alphaCoeff θ ref i * (if s = d + i then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hiff : ((d : ℤ) - (0 - (i : ℤ)) = (s : ℤ)) ↔ s = d + i := by omega
    exact if_congr hiff rfl rfl
  linarith

/-- Cross-multiplied polynomial long-division identity
$\mathbf{B}(X)(\mathbf{L}(X) - X^d \boldsymbol{\alpha}(X)) = \boldsymbol{\beta}(X)\mathbf{A}(X)$
in $X = z^{-1}$ for $1 \le d$ and $n' \le n$. -/
theorem polyBInv_mul_polyLInv_sub_eq {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) :
    polyBInv θ * (polyLInv ref - X ^ d * polyAlphaInv θ ref) =
      polyBetaInv θ ref * polyAInv θ := by
  rw [polyLInv_eq_polyFInv_mul_polyAInv_add θ ref hd hn',
    polyBetaInv_eq_polyFInv_mul_polyBInv θ ref]
  ring

/-- The regressor vector
$\phi(t) = [y(t), \dots, y(t - n + 1), u(t), \dots, u(t - m - d + 1)]^\top
\in \mathbb{R}^{n+m+d}$. -/
noncomputable def regressorVec (n m d : ℕ) (y u : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  WithLp.toLp 2 fun idx : Fin (n + m + d) ↦
    if idx.1 < n then y (t - idx.1) else u (t - (idx.1 - n : ℕ))

@[simp]
theorem regressorVec_apply (n m d : ℕ) (y u : ℤ → ℝ) (t : ℤ) (idx : Fin (n + m + d)) :
    (regressorVec n m d y u t).ofLp idx =
      if idx.1 < n then y (t - idx.1) else u (t - (idx.1 - n : ℕ)) := by
  rfl

/-- The predictor parameter vector
$\theta^* = [\alpha_0, \dots, \alpha_{n-1}, \beta_0, \dots, \beta_{m+d-1}]^\top
\in \mathbb{R}^{n+m+d}$. -/
noncomputable def predictorParam {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  WithLp.toLp 2 fun idx : Fin (n + m + d) ↦
    if idx.1 < n then alphaCoeff θ ref idx.1 else betaCoeff θ ref (idx.1 - n)

@[simp]
theorem predictorParam_apply {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (idx : Fin (n + m + d)) :
    (predictorParam θ ref).ofLp idx =
      if idx.1 < n then alphaCoeff θ ref idx.1 else betaCoeff θ ref (idx.1 - n) := by
  rfl

/-- Expansion of the inner product $\langle \phi(t), \theta^* \rangle = \phi(t)^\top \theta^*$ into
output and input regression sums. -/
theorem inner_regressorVec_predictorParam {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ) (t : ℤ) :
    ⟪regressorVec n m d y u t, predictorParam θ ref⟫ =
      (∑ i ∈ Finset.range n, alphaCoeff θ ref i * y (t - i)) +
        (∑ r ∈ Finset.range (m + d), betaCoeff θ ref r * u (t - r)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, predictorParam_apply, regressorVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (if k < n then alphaCoeff θ ref k else betaCoeff θ ref (k - n)) *
      (if k < n then y (t - k) else u (t - (k - n : ℕ))))]
  rw [show n + m + d = n + (m + d) by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    simp [hi_lt]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnot : ¬(n + r < n) := by omega
    simp [hnot]

/-- The filtered disturbance signal $\overline{w}(t) = \sum_{k=0}^{d-1} f_k w(t + d - k)$ in the
predictor-form plant model. -/
@[expose] def filteredDisturbance {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (w : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ k ∈ Finset.range d, divCoeffF θ ref k * w (t + d - k)

@[simp]
theorem filteredDisturbance_zero {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (t : ℤ) : filteredDisturbance θ ref (fun _ ↦ 0) t = 0 := by
  simp [filteredDisturbance]

/-- If the plant disturbance $w \in \boldsymbol{\ell}_\infty$ is bounded, then the filtered
disturbance $\overline{w} \in \boldsymbol{\ell}_\infty$ is also bounded. -/
theorem IsBoundedSeq.filteredDisturbance {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) {w : ℤ → ℝ} (hw : IsBoundedSeq w) :
    IsBoundedSeq (Papers.arxiv_2109_10611.filteredDisturbance θ ref w) := by
  unfold Papers.arxiv_2109_10611.filteredDisturbance
  refine IsBoundedSeq.finset_sum (Finset.range d) fun k _ ↦ ?_
  have hshift : IsBoundedSeq (fun t : ℤ ↦ w (t - (k - d : ℤ))) :=
    hw.comp_sub_int (k - d : ℤ)
  have heq : (fun t : ℤ ↦ divCoeffF θ ref k * w (t + d - k)) =
      (fun t : ℤ ↦ divCoeffF θ ref k * w (t - (k - d : ℤ))) := by
    ext t
    congr 2
    ring
  rw [heq]
  exact hshift.const_mul (divCoeffF θ ref k)

/-- **Predictor-Form Plant Representation**: if $1 \le d$, $n' \le n$, and the plant difference
equation holds at times $t + d - k$ for $0 \le k < d$, then
$\overline{y}(t + d) = \phi(t)^\top \theta^* + \overline{w}(t)$. -/
theorem weightedOutput_add_delay_eq_inner_regressorVec {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) {y u w : ℤ → ℝ} {t : ℤ}
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (t + d - k)) :
    weightedOutput ref y (t + d) =
      ⟪regressorVec n m d y u t, predictorParam θ ref⟫ + filteredDisturbance θ ref w t := by
  have hcomb : ∑ k ∈ Finset.range d,
      divCoeffF θ ref k * (∑ j ∈ Finset.range (n + 1), θ.aCoeff j * y (t + d - k - j)) =
      (∑ k ∈ Finset.range d,
        divCoeffF θ ref k * (∑ j ∈ Finset.range (m + 1), θ.bCoeff j * u (t - k - j))) +
        filteredDisturbance θ ref w t := by
    rw [filteredDisturbance, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < d := Finset.mem_range.mp hk
    have hp := hplant k hk_lt
    rw [SatisfiesPlant] at hp
    have hu_shift : ∑ i ∈ Finset.range (m + 1), θ.bCoeff i * u (t + d - k - d - i) =
        ∑ i ∈ Finset.range (m + 1), θ.bCoeff i * u (t - k - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      ring
    rw [hp, hu_shift, mul_add]
  have hy := sum_divCoeffF_mul_aCoeff_y_eq θ ref hd hn' y t
  have hu := sum_divCoeffF_mul_bCoeff_u_eq θ ref u t
  have hinner := inner_regressorVec_predictorParam θ ref y u t
  linarith

/-! ### Continuity of Predictor Parameter Map and Admissible Predictor Set -/

/-- Continuity of the polynomial division quotient coefficient $\theta \mapsto f_k(\theta)$. -/
theorem continuous_divCoeffF {n m n' d : ℕ} (ref : RefModelParams n' d) (k : ℕ) :
    Continuous (fun θ : PlantParams n m ↦ divCoeffF θ ref k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simpa using (continuous_const : Continuous fun _ : PlantParams n m ↦ (1 : ℝ))
    · have hfun : (fun θ : PlantParams n m ↦ divCoeffF θ ref (k + 1)) =
          fun θ ↦ ref.lCoeff (k + 1) -
            ∑ j ∈ (Finset.Ico 1 (k + 2)).attach,
              θ.aCoeff j.1 * divCoeffF θ ref (k + 1 - j.1) := by
        ext θ
        rw [divCoeffF]
      rw [hfun]
      refine continuous_const.sub (continuous_finset_sum_vec _ fun j _ ↦ ?_)
      have hj := Finset.mem_Ico.mp j.2
      exact (PlantParams.continuous_aCoeff j.1).mul (ih (k + 1 - j.1) (by omega))

/-- Continuity of the polynomial division remainder coefficient
$\theta \mapsto \alpha_i(\theta)$. -/
theorem continuous_alphaCoeff {n m n' d : ℕ} (ref : RefModelParams n' d) (i : ℕ) :
    Continuous (fun θ : PlantParams n m ↦ alphaCoeff θ ref i) := by
  unfold alphaCoeff
  refine continuous_const.sub (continuous_finset_sum_vec _ fun k _ ↦ ?_)
  exact (continuous_divCoeffF ref k).mul (PlantParams.continuous_aCoeff (d + i - k))

/-- Continuity of the product coefficient $\theta \mapsto \beta_r(\theta)$. -/
theorem continuous_betaCoeff {n m n' d : ℕ} (ref : RefModelParams n' d) (r : ℕ) :
    Continuous (fun θ : PlantParams n m ↦ betaCoeff θ ref r) := by
  unfold betaCoeff
  refine continuous_finset_sum_vec _ fun k _ ↦ ?_
  by_cases hkr : k ≤ r
  · have heq : (fun θ : PlantParams n m ↦
        if k ≤ r then divCoeffF θ ref k * θ.bCoeff (r - k) else 0) =
        fun θ ↦ divCoeffF θ ref k * θ.bCoeff (r - k) := by
      ext θ
      simp [hkr]
    rw [heq]
    exact (continuous_divCoeffF ref k).mul (PlantParams.continuous_bCoeff (r - k))
  · have heq : (fun θ : PlantParams n m ↦
        if k ≤ r then divCoeffF θ ref k * θ.bCoeff (r - k) else 0) =
        fun _ ↦ 0 := by
      ext θ
      simp [hkr]
    rw [heq]
    exact continuous_const

/-- Continuity of the predictor parameter mapping $\theta \mapsto \theta^*(\theta)$. -/
theorem continuous_predictorParam {n m n' d : ℕ} (ref : RefModelParams n' d) :
    Continuous (fun θ : PlantParams n m ↦ predictorParam θ ref) := by
  rw [continuous_euclideanSpace_iff]
  intro idx
  by_cases h : idx.1 < n
  · simpa [h] using continuous_alphaCoeff ref idx.1
  · simpa [h] using continuous_betaCoeff ref (idx.1 - n)

/-- The image set $\mathcal{S}_{\alpha\beta} = \{\theta^*(\theta) \mid \theta \in \mathcal{S}_{ab}\}
\subseteq \mathbb{R}^{n+m+d}$ of admissible predictor parameters. -/
@[expose] noncomputable def predictorParamSet {n m n' d : ℕ} (S_ab : Set (PlantParams n m))
    (ref : RefModelParams n' d) :
    Set (EuclideanSpace ℝ (Fin (n + m + d))) :=
  (fun θ ↦ predictorParam θ ref) '' S_ab

/-- Compactness of $\mathcal{S}_{\alpha\beta}$ whenever the plant parameter set
$\mathcal{S}_{ab}$ is compact. -/
theorem isCompact_predictorParamSet {n m n' d : ℕ} {S_ab : Set (PlantParams n m)}
    (hK : IsCompact S_ab) (ref : RefModelParams n' d) :
    IsCompact (predictorParamSet S_ab ref) :=
  hK.image (continuous_predictorParam ref)

/-- The $(n + 1)$-th coordinate (0-indexed coordinate $n$, corresponding to $\beta_0$) of a
predictor vector $v \in \mathbb{R}^{n+m+d}$ when $d \ge 1$. -/
@[expose] def beta0Coord {n m d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (n + m + d))) : ℝ :=
  v.ofLp ⟨n, by omega⟩

/-- Continuity of the $\beta_0$-coordinate projection $v \mapsto \mathrm{beta0Coord}(v)$. -/
theorem continuous_beta0Coord {n m d : ℕ} (hd : 1 ≤ d) :
    Continuous (beta0Coord (n := n) (m := m) hd) :=
  (continuous_euclideanSpace_iff id).mp continuous_id ⟨n, by omega⟩

/-- For any plant parameter $\theta$ and reference model, the $\beta_0$-coordinate of
$\theta^*(\theta)$ equals the high-frequency gain $b_0$. -/
@[simp]
theorem beta0Coord_predictorParam {n m n' d : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) :
    beta0Coord hd (predictorParam θ ref) = θ.b0 := by
  simp [beta0Coord, hd]

/-- Admissibility predicate for a convex compact predictor parameter domain
$\mathcal{S} \subseteq \mathbb{R}^{n+m+d}$ containing $\mathcal{S}_{\alpha\beta}$ on which the
$\beta_0$-coordinate never vanishes. -/
@[expose] def IsAdmissiblePredictorSet {n m d : ℕ} (hd : 1 ≤ d)
    (S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) : Prop :=
  IsCompact S ∧ Convex ℝ S ∧ S_αβ ⊆ S ∧ ∀ v ∈ S, beta0Coord hd v ≠ 0

/-- On any nonempty admissible predictor parameter set $\mathcal{S}$, the magnitude of the
$\beta_0$-coordinate is uniformly bounded below by a positive constant $\beta_{\min} > 0$. -/
theorem exists_pos_le_abs_beta0Coord {n m d : ℕ} {hd : 1 ≤ d}
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd S_αβ S) (hne : S.Nonempty) :
    ∃ β_min > 0, ∀ v ∈ S, β_min ≤ |beta0Coord hd v| := by
  rcases hS with ⟨hK, _, _, hnz⟩
  have hcont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin (n + m + d)) ↦ |beta0Coord hd v|) S :=
    (continuous_abs.comp (continuous_beta0Coord hd)).continuousOn
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK.exists_isMinOn hne hcont
  refine ⟨|beta0Coord hd v₀|, abs_pos.mpr (hnz v₀ hv₀_mem), fun v hv ↦ hv₀_min hv⟩

/-- In the noise-free ($w = 0$) known-parameter case, applying the certainty-equivalence control law
$\overline{y}^*(t + d) = \phi(t)^\top \theta^*$ yields exact auxiliary tracking
$\overline{\varepsilon}(t + d) = 0$. -/
theorem auxTrackingError_eq_zero_of_known_param {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) {y yStar u : ℤ → ℝ} {t : ℤ}
    (hplant : ∀ k < d, SatisfiesPlant d θ y u (fun _ ↦ 0) (t + d - k))
    (hctrl : weightedOutput ref yStar (t + d) = ⟪regressorVec n m d y u t, predictorParam θ ref⟫) :
    auxTrackingError ref y yStar (t + d) = 0 := by
  have hy := weightedOutput_add_delay_eq_inner_regressorVec θ ref hd hn' hplant
  rw [filteredDisturbance_zero, add_zero] at hy
  rw [auxTrackingError, hy, hctrl, sub_self]

end Papers.arxiv_2109_10611
