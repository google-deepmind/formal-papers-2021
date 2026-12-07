module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# System Model, Hardware Impairments, and Core DE Scalar Definitions

This module formalizes the system model, spatially correlated Gaussian channel distributions,
intelligent reflecting surface (IRS) phase-noise model (IRS-HIs) and Remark 1, additive
transceiver hardware impairments (AT-HIs), weighted SINR definitions, and core deterministic
equivalent (DE) scalar definitions from Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir,
Van Nguyen, Pandelis Kourtessis, and Symeon Chatzinotas, *Asymptotic Analysis of Max-Min
Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments* (`arXiv:2107.02626v1`).

All definitions and proofs are carried out under standard Lean axioms on canonical complex
matrix and vector spaces (`Matrix m n ℂ`, `m → ℂ`, `k → ℝ`), Mathlib's `Matrix.hadamard`, and
`TauCeti.Probability.properComplexGaussianMeasure`.

## Main declarations

- `outerSelf`, `quadFormReal`, `hadamard_one_outerSelf`, `trace_mul_hadamard_one`,
  `trace_hadamard_one`: Rank-one Hermitian outer product $\mathbf{h}\mathbf{h}^{\mathsf{H}}$,
  real quadratic form $\mathrm{Re}(\mathbf{v}^{\mathsf{H}}\mathbf{A}\mathbf{v})$, and
  diagonal-projection lemmas for `Matrix.hadamard 1`.
- `directChannel`, `irsUserChannel`, `losChannelMatrix`: Spatially correlated BS-UE and IRS-UE
  channels, their proper complex Gaussian laws (`properComplexGaussianMeasure`), and the BS-IRS
  line-of-sight (LoS) geometric array response matrix.
- `irsReflectionMatrix`, `irsReflectionFromAngles`, `IsUnitModulusPhase`: Diagonal IRS reflection
  beamforming matrices and the unit-modulus phase constraint $|\phi_i| = 1$.
- `irsPhaseErrorMatrix`, `compositeChannel`, `tildeRIRS`, `effectiveCovariance`: IRS phase-error
  matrix $\widetilde{\boldsymbol{\Phi}}$, composite channel $\mathbf{h}_k$, phase-noise-modulated
  IRS correlation $\widetilde{\mathbf{R}}_{\mathrm{IRS},k}$, and effective covariance
  $\mathbf{R}_k$.
- `remark1_phase_invariance`, `remark1_phase_dependence_of_offDiag_ne_zero`,
  `remark1_effectiveCovariance_phase_dependence`: Remark 1 phase invariance under $m = 0$ or
  $\mathbf{R}_{\mathrm{IRS},k} = \mathbf{I}_N$, and phase dependence whenever $m \neq 0$,
  $\mathbf{R}_{\mathrm{IRS},k}$ has a nonzero off-diagonal entry, and $\mathbf{H}_1$ is
  left-invertible.
- `txDistortionVar`, `rxDistortionCov`, `txDistortionMatrix`, `rxDistortionMatrix`: Uplink
  transmit and receive hardware impairment variances and covariance matrices.
- `weightedSINR`, `minWeightedSINR`, `deDeltaParam`, `deSINR`, `deWeightedSINR`: Weighted SINR
  epigraph characterization and core deterministic equivalent scalar definitions.

## Source correspondence

- Section II, unnumbered displays (1)–(3): `directChannel`, `irsUserChannel`,
  `map_directChannel_properComplexGaussianMeasure`,
  `directChannel_hasLaw_properComplexGaussianMeasure`,
  `map_irsUserChannel_properComplexGaussianMeasure`,
  `irsUserChannel_hasLaw_properComplexGaussianMeasure`, `losChannelMatrix`, `irsReflectionMatrix`.
- Section II-1 and Remark 1: `irsPhaseErrorMatrix`, `compositeChannel`,
  `tildeRIRS`, `effectiveCovariance`, `remark1_effectiveCovariance_of_mCF_eq_zero`,
  `remark1_effectiveCovariance_of_uncorrelated_irs`, `remark1_phase_invariance`,
  `remark1_phase_dependence_of_offDiag_ne_zero`, `remark1_effectiveCovariance_phase_dependence`.
- Section II-2, Eqs. (5)–(6): `txDistortionVar`, `rxDistortionCov`,
  `txDistortionMatrix`, `rxDistortionMatrix`.
- Section III-A and Section IV: `weightedSINR`, `minWeightedSINR`,
  `sinr_constraint_iff_le_minWeightedSINR`, `equalized_weightedSINR_characterization`,
  `deDeltaParam`, `deSINR`, `deWeightedSINR`.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix Complex BigOperators MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder

/-! ## Section 1: Matrix and Vector Operations -/

/-- Rank-one Hermitian outer product $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ of $\mathbf{h}$. -/
def outerSelf {m : Type*} (h : m → ℂ) : Matrix m m ℂ :=
  Matrix.vecMulVec h (star h)

/-- Definitional unfolding of `outerSelf`. -/
theorem outerSelf_def {m : Type*} (h : m → ℂ) :
    outerSelf h = Matrix.vecMulVec h (star h) := by
  rfl

/-- Matrix entry evaluation of the rank-one outer product $\mathbf{h}\mathbf{h}^{\mathsf{H}}$. -/
@[simp, grind =]
theorem outerSelf_apply {m : Type*} (h : m → ℂ) (a b : m) :
    outerSelf h a b = h a * star (h b) := by
  rfl

/-- Diagonal entry of $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ equals $|h_a|^2$ cast to $\mathbb{C}$. -/
theorem outerSelf_apply_same {m : Type*} (h : m → ℂ) (a : m) :
    outerSelf h a a = ((‖h a‖ ^ 2 : ℝ) : ℂ) := by
  simp [outerSelf_apply, Complex.mul_conj']

/-- The rank-one outer product $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ is Hermitian. -/
theorem outerSelf_isHermitian {m : Type*} (h : m → ℂ) :
    (outerSelf h).IsHermitian := by
  ext a b; simp [outerSelf_apply, mul_comm]

/-- The rank-one outer product $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ is positive semidefinite. -/
theorem outerSelf_posSemidef {m : Type*} (h : m → ℂ) :
    (outerSelf h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star h

/-- Complex quadratic form of $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ equals
$|\mathbf{v}^{\mathsf{H}}\mathbf{h}|^2$. -/
theorem dotProduct_outerSelf_mulVec {m : Type*} [Fintype m] (h v : m → ℂ) :
    star v ⬝ᵥ (outerSelf h *ᵥ v) = ((‖star v ⬝ᵥ h‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : star v ⬝ᵥ (outerSelf h *ᵥ v) = (star v ⬝ᵥ h) * (star h ⬝ᵥ v) := by
    change (∑ a : m, star (v a) * ∑ b : m, (h a * star (h b)) * v b) =
      (∑ a : m, star (v a) * h a) * (∑ b : m, star (h b) * v b)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hconj : star h ⬝ᵥ v = (starRingEnd ℂ) (star v ⬝ᵥ h) := by
    change (∑ b : m, star (h b) * v b) = (starRingEnd ℂ) (∑ b : m, star (v b) * h b)
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [mul_comm]
  rw [hmul, hconj, Complex.mul_conj']
  norm_cast

/-- Hadamard product of $\mathbf{I}_M$ with $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ equals
$\mathrm{diag}(|h_1|^2, \ldots, |h_M|^2)$. -/
theorem hadamard_one_outerSelf {m : Type*} [DecidableEq m] (h : m → ℂ) :
    Matrix.hadamard 1 (outerSelf h) = Matrix.diagonal fun a ↦ ((‖h a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.one_hadamard]
  congr 1; ext a; exact outerSelf_apply_same h a

/-- Trace symmetry for diagonal Hadamard projection:
$\mathrm{tr}(\mathbf{A}(\mathbf{I}_M \circ \mathbf{B})) =
\mathrm{tr}((\mathbf{I}_M \circ \mathbf{A})\mathbf{B})$. -/
theorem trace_mul_hadamard_one {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    (A * Matrix.hadamard 1 B).trace = (Matrix.hadamard 1 A * B).trace := by
  rw [Matrix.one_hadamard, Matrix.one_hadamard]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The trace of $\mathbf{I}_M \circ \mathbf{A}$ equals the trace of $\mathbf{A}$. -/
theorem trace_hadamard_one {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    (Matrix.hadamard 1 A).trace = A.trace := by
  rw [Matrix.one_hadamard]; simp [Matrix.trace, Matrix.diag]

/-- Real part of the Hermitian quadratic form
$\mathrm{Re}(\mathbf{v}^{\mathsf{H}}\mathbf{A}\mathbf{v})$. -/
def quadFormReal {m : Type*} [Fintype m] (A : Matrix m m ℂ) (v : m → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

/-- Definitional unfolding of `quadFormReal`. -/
theorem quadFormReal_def {m : Type*} [Fintype m] (A : Matrix m m ℂ) (v : m → ℂ) :
    quadFormReal A v = (star v ⬝ᵥ (A *ᵥ v)).re := by
  rfl

/-- Quadratic form of $\mathbf{h}\mathbf{h}^{\mathsf{H}}$ equals
$|\mathbf{v}^{\mathsf{H}}\mathbf{h}|^2$. -/
@[simp, grind =]
theorem quadFormReal_outerSelf {m : Type*} [Fintype m] (h v : m → ℂ) :
    quadFormReal (outerSelf h) v = ‖star v ⬝ᵥ h‖ ^ 2 := by
  rw [quadFormReal, dotProduct_outerSelf_mulVec, Complex.ofReal_re]

/-- Additivity of `quadFormReal` in the matrix argument. -/
theorem quadFormReal_add {m : Type*} [Fintype m] (A B : Matrix m m ℂ) (v : m → ℂ) :
    quadFormReal (A + B) v = quadFormReal A v + quadFormReal B v := by
  simp [quadFormReal, Matrix.add_mulVec, dotProduct_add]

/-- Linearity of `quadFormReal` under real scalar multiplication. -/
theorem quadFormReal_smul_real {m : Type*} [Fintype m] (c : ℝ) (A : Matrix m m ℂ) (v : m → ℂ) :
    quadFormReal ((c : ℂ) • A) v = c * quadFormReal A v := by
  simp [quadFormReal, Matrix.smul_mulVec, dotProduct_smul]

/-- Linearity of `quadFormReal` over finite sums of matrices. -/
theorem quadFormReal_sum {m ι : Type*} [Fintype m] (s : Finset ι) (f : ι → Matrix m m ℂ)
    (v : m → ℂ) :
    quadFormReal (∑ i ∈ s, f i) v = ∑ i ∈ s, quadFormReal (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadFormReal]
  | @insert i s hi ih => rw [Finset.sum_insert hi, quadFormReal_add, ih, Finset.sum_insert hi]

/-- Quadratic form of the identity matrix $\mathbf{I}_M$ equals $\sum_{a} |v_a|^2$. -/
theorem quadFormReal_one {m : Type*} [Fintype m] [DecidableEq m] (v : m → ℂ) :
    quadFormReal (1 : Matrix m m ℂ) v = ∑ a : m, ‖v a‖ ^ 2 := by
  rw [quadFormReal, Matrix.one_mulVec]
  change (∑ a : m, (starRingEnd ℂ) (v a) * v a).re = ∑ a : m, ‖v a‖ ^ 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, Complex.mul_conj']; norm_cast

/-- Quadratic form of a real diagonal matrix $\mathrm{diag}(d_1, \ldots, d_M)$ equals
$\sum_a d_a |v_a|^2$. -/
theorem quadFormReal_diagonal_real {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (v : m → ℂ) :
    quadFormReal (Matrix.diagonal fun a ↦ (d a : ℂ)) v = ∑ a : m, d a * ‖v a‖ ^ 2 := by
  rw [quadFormReal]
  change (∑ a : m, (starRingEnd ℂ) (v a) * ((Matrix.diagonal fun b ↦ (d b : ℂ)) *ᵥ v) a).re =
    ∑ a : m, d a * ‖v a‖ ^ 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  have hmul : (starRingEnd ℂ) (v a) * ((d a : ℂ) * v a) =
      (d a : ℂ) * (v a * (starRingEnd ℂ) (v a)) := by ring
  rw [hmul, Complex.mul_conj']; norm_cast

/-- Quadratic form of $\mathbf{I}_M \circ (\mathbf{h}\mathbf{h}^{\mathsf{H}})$ equals
$\sum_a |h_a|^2 |v_a|^2$. -/
theorem quadFormReal_hadamard_one_outerSelf {m : Type*} [Fintype m] [DecidableEq m]
    (h v : m → ℂ) :
    quadFormReal (Matrix.hadamard 1 (outerSelf h)) v = ∑ a : m, ‖h a‖ ^ 2 * ‖v a‖ ^ 2 := by
  rw [hadamard_one_outerSelf, quadFormReal_diagonal_real]

/-- For a positive semidefinite matrix $\mathbf{A}$, $\mathrm{quadFormReal}(\mathbf{A}, \mathbf{v})$
is nonnegative. -/
theorem quadFormReal_nonneg_of_posSemidef {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.PosSemidef) (v : m → ℂ) : 0 ≤ quadFormReal A v :=
  (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

/-- For a positive definite matrix $\mathbf{A}$ and nonzero vector $\mathbf{v} \neq \mathbf{0}$,
$\mathrm{quadFormReal}(\mathbf{A}, \mathbf{v}) > 0$. -/
theorem quadFormReal_pos_of_posDef {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.PosDef) {v : m → ℂ} (hv : v ≠ 0) : 0 < quadFormReal A v :=
  (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hv)).1

/-! ## Section 2: System Model, Gaussian Channel Laws, and Channel Matrices -/

/-- Direct BS-UE spatially correlated channel vector
$\mathbf{h}_{\mathrm{d},k} =
\sqrt{\beta_{\mathrm{d},k}}\mathbf{R}_{\mathrm{BS},k}^{1/2}\mathbf{z}_{\mathrm{d},k}$. -/
noncomputable def directChannel {m : Type*} [Fintype m] (βd : ℝ) (RBS_sqrt : Matrix m m ℂ)
    (zd : m → ℂ) : m → ℂ :=
  (Real.sqrt βd : ℂ) • (RBS_sqrt *ᵥ zd)

/-- Definitional unfolding of `directChannel`. -/
theorem directChannel_def {m : Type*} [Fintype m] (βd : ℝ) (RBS_sqrt : Matrix m m ℂ)
    (zd : m → ℂ) :
    directChannel βd RBS_sqrt zd = (Real.sqrt βd : ℂ) • (RBS_sqrt *ᵥ zd) := by
  rfl

/-- Covariance square-root identity:
$(\sqrt{\beta_{\mathrm{d},k}}\mathbf{R}_{\mathrm{BS},k}^{1/2})
(\sqrt{\beta_{\mathrm{d},k}}\mathbf{R}_{\mathrm{BS},k}^{1/2})^{\mathsf{H}}
= \beta_{\mathrm{d},k}\mathbf{R}_{\mathrm{BS},k}$. -/
theorem directChannel_cov_factor {m : Type*} [Fintype m] {βd : ℝ} (hβd : 0 ≤ βd)
    (RBS_sqrt RBS : Matrix m m ℂ) (hR : RBS_sqrt * RBS_sqrtᴴ = RBS) :
    ((Real.sqrt βd : ℂ) • RBS_sqrt) * ((Real.sqrt βd : ℂ) • RBS_sqrt)ᴴ =
      (βd : ℂ) • RBS := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hβd, hR]

/-- Pushforward Gaussian law of `directChannel`: mapping $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$
yields $\mathcal{CN}(\mathbf{0}, \beta_{\mathrm{d},k}\mathbf{R}_{\mathrm{BS},k})$. -/
theorem map_directChannel_properComplexGaussianMeasure {m : Type*} [Fintype m] [DecidableEq m]
    {βd : ℝ} (hβd : 0 ≤ βd) (RBS_sqrt RBS : Matrix m m ℂ) (hR : RBS_sqrt * RBS_sqrtᴴ = RBS) :
    (properComplexGaussianMeasure (0 : m → ℂ) (1 : Matrix m m ℂ)).map
        (directChannel βd RBS_sqrt) =
      properComplexGaussianMeasure (0 : m → ℂ) ((βd : ℂ) • RBS) := by
  have hfun : directChannel βd RBS_sqrt =
      fun z ↦ ((Real.sqrt βd : ℂ) • RBS_sqrt) *ᵥ z + 0 := by
    funext z; simp [directChannel_def, Matrix.smul_mulVec]
  rw [hfun, map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one
    ((Real.sqrt βd : ℂ) • RBS_sqrt) 0, Matrix.mulVec_zero, add_zero, Matrix.mul_one,
    directChannel_cov_factor hβd RBS_sqrt RBS hR]

/-- Proper complex Gaussian law for a random direct BS-UE channel vector: if
$\mathbf{z}_{\mathrm{d},k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$, then
$\mathbf{h}_{\mathrm{d},k} \sim
\mathcal{CN}(\mathbf{0}, \beta_{\mathrm{d},k}\mathbf{R}_{\mathrm{BS},k})$. -/
theorem directChannel_hasLaw_properComplexGaussianMeasure {m Ω : Type*} [Fintype m]
    [DecidableEq m] [MeasurableSpace Ω] {P : Measure Ω} {zd : Ω → m → ℂ}
    (hzd : HasLaw zd (properComplexGaussianMeasure (0 : m → ℂ) (1 : Matrix m m ℂ)) P)
    {βd : ℝ} (hβd : 0 ≤ βd) (RBS_sqrt RBS : Matrix m m ℂ) (hR : RBS_sqrt * RBS_sqrtᴴ = RBS) :
    HasLaw (fun ω ↦ directChannel βd RBS_sqrt (zd ω))
      (properComplexGaussianMeasure (0 : m → ℂ) ((βd : ℂ) • RBS)) P := by
  have hlaw := hzd.affine_properComplexGaussianMeasure Matrix.PosSemidef.one
    ((Real.sqrt βd : ℂ) • RBS_sqrt) 0
  have hfun : (fun ω ↦ directChannel βd RBS_sqrt (zd ω)) =
      fun ω ↦ ((Real.sqrt βd : ℂ) • RBS_sqrt) *ᵥ zd ω + 0 := by
    funext ω; simp [directChannel_def, Matrix.smul_mulVec]
  rw [hfun]
  simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one,
    directChannel_cov_factor hβd RBS_sqrt RBS hR] using hlaw

/-- IRS-UE spatially correlated channel vector
$\mathbf{h}_{2,k} = \sqrt{\beta_{2,k}}\mathbf{R}_{\mathrm{IRS},k}^{1/2}\mathbf{z}_{2,k}$. -/
noncomputable def irsUserChannel {n : Type*} [Fintype n] (β2 : ℝ) (RIRS_sqrt : Matrix n n ℂ)
    (z2 : n → ℂ) : n → ℂ :=
  (Real.sqrt β2 : ℂ) • (RIRS_sqrt *ᵥ z2)

/-- Definitional unfolding of `irsUserChannel`. -/
theorem irsUserChannel_def {n : Type*} [Fintype n] (β2 : ℝ) (RIRS_sqrt : Matrix n n ℂ)
    (z2 : n → ℂ) :
    irsUserChannel β2 RIRS_sqrt z2 = (Real.sqrt β2 : ℂ) • (RIRS_sqrt *ᵥ z2) := by
  rfl

/-- Covariance square-root identity for `irsUserChannel`. -/
theorem irsUserChannel_cov_factor {n : Type*} [Fintype n] {β2 : ℝ} (hβ2 : 0 ≤ β2)
    (RIRS_sqrt RIRS : Matrix n n ℂ) (hR : RIRS_sqrt * RIRS_sqrtᴴ = RIRS) :
    ((Real.sqrt β2 : ℂ) • RIRS_sqrt) * ((Real.sqrt β2 : ℂ) • RIRS_sqrt)ᴴ =
      (β2 : ℂ) • RIRS :=
  directChannel_cov_factor hβ2 RIRS_sqrt RIRS hR

/-- Pushforward Gaussian law of `irsUserChannel`: mapping $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$
yields $\mathcal{CN}(\mathbf{0}, \beta_{2,k}\mathbf{R}_{\mathrm{IRS},k})$. -/
theorem map_irsUserChannel_properComplexGaussianMeasure {n : Type*} [Fintype n] [DecidableEq n]
    {β2 : ℝ} (hβ2 : 0 ≤ β2) (RIRS_sqrt RIRS : Matrix n n ℂ) (hR : RIRS_sqrt * RIRS_sqrtᴴ = RIRS) :
    (properComplexGaussianMeasure (0 : n → ℂ) (1 : Matrix n n ℂ)).map
        (irsUserChannel β2 RIRS_sqrt) =
      properComplexGaussianMeasure (0 : n → ℂ) ((β2 : ℂ) • RIRS) :=
  map_directChannel_properComplexGaussianMeasure hβ2 RIRS_sqrt RIRS hR

/-- Proper complex Gaussian law for a random IRS-UE channel vector: if
$\mathbf{z}_{2,k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$, then
$\mathbf{h}_{2,k} \sim
\mathcal{CN}(\mathbf{0}, \beta_{2,k}\mathbf{R}_{\mathrm{IRS},k})$. -/
theorem irsUserChannel_hasLaw_properComplexGaussianMeasure {n Ω : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {z2 : Ω → n → ℂ}
    (hz2 : HasLaw z2 (properComplexGaussianMeasure (0 : n → ℂ) (1 : Matrix n n ℂ)) P)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) (RIRS_sqrt RIRS : Matrix n n ℂ) (hR : RIRS_sqrt * RIRS_sqrtᴴ = RIRS) :
    HasLaw (fun ω ↦ irsUserChannel β2 RIRS_sqrt (z2 ω))
      (properComplexGaussianMeasure (0 : n → ℂ) ((β2 : ℂ) • RIRS)) P :=
  directChannel_hasLaw_properComplexGaussianMeasure hz2 hβ2 RIRS_sqrt RIRS hR

/-- Geometric phase argument of the $(a, b)$ entry of the BS-IRS LoS channel matrix $\mathbf{H}_1$,
with 0-based `Fin M` and `Fin N` corresponding to $(m - 1)$ and $(n - 1)$ and common factor
$\frac{2\pi}{\lambda}$ distributed over both array terms (as standard in ULA steering). -/
noncomputable def losPhase (M N : ℕ) (wavelength dBS dIRS : ℝ)
    (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ) (a : Fin M) (b : Fin N) : ℝ :=
  (2 * Real.pi / wavelength) *
    ((a.val : ℝ) * dBS * Real.sin (θ1 b) * Real.sin (ψ1 b) +
      (b.val : ℝ) * dIRS * Real.sin (θ2 a) * Real.sin (ψ2 a))

/-- Definitional unfolding of `losPhase`. -/
theorem losPhase_def (M N : ℕ) (wavelength dBS dIRS : ℝ)
    (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ) (a : Fin M) (b : Fin N) :
    losPhase M N wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b =
      (2 * Real.pi / wavelength) *
        ((a.val : ℝ) * dBS * Real.sin (θ1 b) * Real.sin (ψ1 b) +
          (b.val : ℝ) * dIRS * Real.sin (θ2 a) * Real.sin (ψ2 a)) := by
  rfl

/-- BS-IRS LoS channel matrix $\mathbf{H}_1 \in \mathbb{C}^{M \times N}$ with entries
$[\mathbf{H}_1]_{m,n} = \sqrt{\beta_1}\exp(j\,\mathrm{losPhase}(m, n))$. -/
noncomputable def losChannelMatrix (M N : ℕ) (β1 wavelength dBS dIRS : ℝ)
    (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun a b ↦
    (Real.sqrt β1 : ℂ) *
      Complex.exp (Complex.I * (losPhase M N wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b : ℂ))

/-- Definitional unfolding of `losChannelMatrix`. -/
theorem losChannelMatrix_def (M N : ℕ) (β1 wavelength dBS dIRS : ℝ)
    (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ) :
    losChannelMatrix M N β1 wavelength dBS dIRS θ1 ψ1 θ2 ψ2 =
      Matrix.of fun a b ↦
        (Real.sqrt β1 : ℂ) *
          Complex.exp (Complex.I * (losPhase M N wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b : ℂ)) := by
  rfl

/-- Entry evaluation of `losChannelMatrix`. -/
@[simp, grind =]
theorem losChannelMatrix_apply (M N : ℕ) (β1 wavelength dBS dIRS : ℝ)
    (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ) (a : Fin M) (b : Fin N) :
    losChannelMatrix M N β1 wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b =
      (Real.sqrt β1 : ℂ) *
        Complex.exp (Complex.I * (losPhase M N wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b : ℂ)) := by
  rfl

/-- Every entry of the LoS channel matrix $\mathbf{H}_1$ has modulus $\sqrt{\beta_1}$. -/
theorem norm_losChannelMatrix_apply (M N : ℕ) (β1 wavelength dBS dIRS : ℝ)
    (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ) (a : Fin M) (b : Fin N) :
    ‖losChannelMatrix M N β1 wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b‖ = Real.sqrt β1 := by
  rw [losChannelMatrix_apply, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg β1),
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Squared modulus of every entry of $\mathbf{H}_1$ equals $\beta_1$ when $\beta_1 \ge 0$. -/
theorem norm_sq_losChannelMatrix_apply {M N : ℕ} {β1 : ℝ} (hβ1 : 0 ≤ β1)
    (wavelength dBS dIRS : ℝ) (θ1 ψ1 : Fin N → ℝ) (θ2 ψ2 : Fin M → ℝ)
    (a : Fin M) (b : Fin N) :
    ‖losChannelMatrix M N β1 wavelength dBS dIRS θ1 ψ1 θ2 ψ2 a b‖ ^ 2 = β1 := by
  rw [norm_losChannelMatrix_apply, Real.sq_sqrt hβ1]

/-- Diagonal IRS reflection matrix
$\boldsymbol{\Phi} = \mathrm{diag}(\alpha\phi_1, \ldots, \alpha\phi_N)$. -/
def irsReflectionMatrix {n : Type*} [DecidableEq n] (α : ℝ) (ϕ : n → ℂ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ (α : ℂ) * ϕ i

/-- Definitional unfolding of `irsReflectionMatrix`. -/
theorem irsReflectionMatrix_def {n : Type*} [DecidableEq n] (α : ℝ) (ϕ : n → ℂ) :
    irsReflectionMatrix α ϕ = Matrix.diagonal fun i ↦ (α : ℂ) * ϕ i := by
  rfl

/-- Diagonal entry of `irsReflectionMatrix`. -/
@[simp, grind =]
theorem irsReflectionMatrix_apply_same {n : Type*} [DecidableEq n] (α : ℝ) (ϕ : n → ℂ) (i : n) :
    irsReflectionMatrix α ϕ i i = (α : ℂ) * ϕ i := by
  simp [irsReflectionMatrix]

/-- Diagonal IRS reflection matrix
$\boldsymbol{\Phi} = \mathrm{diag}(\alpha e^{j\theta_1}, \ldots, \alpha e^{j\theta_N})$
parameterized by real phase angles $\theta_i \in \mathbb{R}$. -/
noncomputable def irsReflectionFromAngles {n : Type*} [DecidableEq n] (α : ℝ) (θ : n → ℝ) :
    Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ (α : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))

/-- Definitional unfolding of `irsReflectionFromAngles`. -/
theorem irsReflectionFromAngles_def {n : Type*} [DecidableEq n] (α : ℝ) (θ : n → ℝ) :
    irsReflectionFromAngles α θ =
      Matrix.diagonal fun i ↦ (α : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) := by
  rfl

/-- `irsReflectionFromAngles` agrees with `irsReflectionMatrix` on $i \mapsto e^{j\theta_i}$. -/
theorem irsReflectionFromAngles_eq_irsReflectionMatrix {n : Type*} [DecidableEq n]
    (α : ℝ) (θ : n → ℝ) :
    irsReflectionFromAngles α θ =
      irsReflectionMatrix α (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) := by
  rfl

/-- Unit-modulus constraint $|\phi_i| = 1$ for all IRS reflecting elements $i$. -/
def IsUnitModulusPhase {n : Type*} (ϕ : n → ℂ) : Prop :=
  ∀ i : n, ‖ϕ i‖ = 1

/-- Definitional unfolding of `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_def {n : Type*} (ϕ : n → ℂ) :
    IsUnitModulusPhase ϕ = (∀ i : n, ‖ϕ i‖ = 1) := by
  rfl

/-- Equivalential characterization of `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_iff {n : Type*} (ϕ : n → ℂ) :
    IsUnitModulusPhase ϕ ↔ ∀ i : n, ‖ϕ i‖ = 1 := by
  rfl

/-- Any phase vector $i \mapsto e^{j\theta_i}$ with real angles satisfies `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_exp_I_mul {n : Type*} (θ : n → ℝ) :
    IsUnitModulusPhase (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) := by
  intro i
  change ‖Complex.exp (Complex.I * (θ i : ℂ))‖ = 1
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Under $|\phi_i| = 1$, each phase entry satisfies $\phi_i \phi_i^* = 1$. -/
theorem mul_star_self_of_isUnitModulusPhase {n : Type*} {ϕ : n → ℂ}
    (hϕ : IsUnitModulusPhase ϕ) (i : n) :
    ϕ i * star (ϕ i) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hϕ i]; norm_num

/-- Under $|\phi_i| = 1$,
$\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{H}} = \alpha^2 \mathbf{I}_N$. -/
theorem irsReflectionMatrix_mul_conjTranspose_of_isUnitModulusPhase
    {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) {ϕ : n → ℂ}
    (hϕ : IsUnitModulusPhase ϕ) :
    irsReflectionMatrix α ϕ * (irsReflectionMatrix α ϕ)ᴴ =
      ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [irsReflectionMatrix, Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    have hmul : ((α : ℂ) * ϕ i) * star ((α : ℂ) * ϕ i) = ((α ^ 2 : ℝ) : ℂ) := by
      calc
        ((α : ℂ) * ϕ i) * star ((α : ℂ) * ϕ i) =
            ((α : ℂ) * star (α : ℂ)) * (ϕ i * star (ϕ i)) := by rw [star_mul']; ring
        _ = ((α ^ 2 : ℝ) : ℂ) * 1 := by
          rw [mul_star_self_of_isUnitModulusPhase hϕ i, Complex.star_def, Complex.conj_ofReal,
            sq, Complex.ofReal_mul]
        _ = ((α ^ 2 : ℝ) : ℂ) := mul_one _
    rw [Matrix.diagonal_apply_eq, hmul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-! ## Section 3: IRS Hardware Impairments (IRS-HIs) and Remark 1 -/

/-- Random diagonal IRS phase-error matrix
$\widetilde{\boldsymbol{\Phi}} =
\mathrm{diag}(e^{j\tilde{\phi}_1}, \ldots, e^{j\tilde{\phi}_N})$. -/
noncomputable def irsPhaseErrorMatrix {n : Type*} [DecidableEq n] (ϕtilde : n → ℝ) :
    Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (ϕtilde i : ℂ))

/-- Definitional unfolding of `irsPhaseErrorMatrix`. -/
theorem irsPhaseErrorMatrix_def {n : Type*} [DecidableEq n] (ϕtilde : n → ℝ) :
    irsPhaseErrorMatrix ϕtilde =
      Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (ϕtilde i : ℂ)) := by
  rfl

/-- $\widetilde{\boldsymbol{\Phi}}$ is unitary:
$\widetilde{\boldsymbol{\Phi}}\widetilde{\boldsymbol{\Phi}}^{\mathsf{H}} = \mathbf{I}_N$. -/
theorem irsPhaseErrorMatrix_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (ϕtilde : n → ℝ) :
    irsPhaseErrorMatrix ϕtilde * (irsPhaseErrorMatrix ϕtilde)ᴴ = (1 : Matrix n n ℂ) := by
  have hEq : irsPhaseErrorMatrix ϕtilde =
      irsReflectionMatrix 1 (fun i ↦ Complex.exp (Complex.I * (ϕtilde i : ℂ))) := by
    ext i j; simp [irsPhaseErrorMatrix, irsReflectionMatrix]
  rw [hEq, irsReflectionMatrix_mul_conjTranspose_of_isUnitModulusPhase 1
    (isUnitModulusPhase_exp_I_mul ϕtilde)]
  simp

/-- Composite BS-UE channel vector
$\mathbf{h}_k = \mathbf{h}_{\mathrm{d},k} +
\mathbf{H}_1\boldsymbol{\Phi}\widetilde{\boldsymbol{\Phi}}\mathbf{h}_{2,k}$. -/
def compositeChannel {m n : Type*} [Fintype n] (hd : m → ℂ) (H1 : Matrix m n ℂ)
    (Φ Φtilde : Matrix n n ℂ) (h2 : n → ℂ) : m → ℂ :=
  hd + (H1 * Φ * Φtilde) *ᵥ h2

/-- Definitional unfolding of `compositeChannel`. -/
theorem compositeChannel_def {m n : Type*} [Fintype n] (hd : m → ℂ) (H1 : Matrix m n ℂ)
    (Φ Φtilde : Matrix n n ℂ) (h2 : n → ℂ) :
    compositeChannel hd H1 Φ Φtilde h2 = hd + (H1 * Φ * Φtilde) *ᵥ h2 := by
  rfl

/-- Phase-noise-modulated IRS spatial correlation matrix
$\widetilde{\mathbf{R}}_{\mathrm{IRS},k} =
m^2\mathbf{R}_{\mathrm{IRS},k} + (1 - m^2)\mathbf{I}_N$. -/
def tildeRIRS {n : Type*} [DecidableEq n] (mCF : ℝ) (RIRS : Matrix n n ℂ) : Matrix n n ℂ :=
  ((mCF ^ 2 : ℝ) : ℂ) • RIRS + ((1 - mCF ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)

/-- Definitional unfolding of `tildeRIRS`. -/
theorem tildeRIRS_def {n : Type*} [DecidableEq n] (mCF : ℝ) (RIRS : Matrix n n ℂ) :
    tildeRIRS mCF RIRS =
      ((mCF ^ 2 : ℝ) : ℂ) • RIRS + ((1 - mCF ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rfl

/-- Real scalar multiplication preserves Hermitian matrices over $\mathbb{C}$. -/
private theorem isHermitian_smul_real {n : Type*} (c : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : (((c : ℝ) : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- If $\mathbf{R}_{\mathrm{IRS},k}$ is Hermitian, then $\widetilde{\mathbf{R}}_{\mathrm{IRS},k}$
is Hermitian. -/
theorem tildeRIRS_isHermitian {n : Type*} [DecidableEq n] (mCF : ℝ) {RIRS : Matrix n n ℂ}
    (hR : RIRS.IsHermitian) : (tildeRIRS mCF RIRS).IsHermitian :=
  (isHermitian_smul_real (mCF ^ 2) hR).add
    (isHermitian_smul_real (1 - mCF ^ 2) Matrix.isHermitian_one)

/-- If $\mathbf{R}_{\mathrm{IRS},k}$ is positive semidefinite and $m^2 \le 1$, then
$\widetilde{\mathbf{R}}_{\mathrm{IRS},k}$ is positive semidefinite. -/
theorem tildeRIRS_posSemidef {n : Type*} [DecidableEq n] {mCF : ℝ}
    (hm : mCF ^ 2 ≤ 1) {RIRS : Matrix n n ℂ} (hR : RIRS.PosSemidef) :
    (tildeRIRS mCF RIRS).PosSemidef :=
  (hR.smul (RCLike.ofReal_nonneg.mpr (sq_nonneg mCF))).add
    (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hm)))

/-- Trace preservation: if $\mathrm{tr}(\mathbf{R}_{\mathrm{IRS},k}) = N$, then
$\mathrm{tr}(\widetilde{\mathbf{R}}_{\mathrm{IRS},k}) = N$. -/
theorem tildeRIRS_trace {n : Type*} [Fintype n] [DecidableEq n] (mCF : ℝ)
    {RIRS : Matrix n n ℂ} (htr : RIRS.trace = (Fintype.card n : ℂ)) :
    (tildeRIRS mCF RIRS).trace = (Fintype.card n : ℂ) := by
  unfold tildeRIRS
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, Matrix.trace_one,
    smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- For uniform IRS phase errors ($m = 0$),
$\widetilde{\mathbf{R}}_{\mathrm{IRS},k} = \mathbf{I}_N$. -/
@[simp, grind =]
theorem tildeRIRS_zero {n : Type*} [DecidableEq n] (RIRS : Matrix n n ℂ) :
    tildeRIRS 0 RIRS = 1 := by
  simp [tildeRIRS]

/-- For uncorrelated IRS fading ($\mathbf{R}_{\mathrm{IRS},k} = \mathbf{I}_N$),
$\widetilde{\mathbf{R}}_{\mathrm{IRS},k} = \mathbf{I}_N$. -/
@[simp, grind =]
theorem tildeRIRS_one {n : Type*} [DecidableEq n] (mCF : ℝ) :
    tildeRIRS mCF (1 : Matrix n n ℂ) = 1 := by
  unfold tildeRIRS; rw [← add_smul]; norm_num

/-- In the absence of IRS phase errors ($m = 1$),
$\widetilde{\mathbf{R}}_{\mathrm{IRS},k} = \mathbf{R}_{\mathrm{IRS},k}$. -/
@[simp, grind =]
theorem tildeRIRS_one_mCF {n : Type*} [DecidableEq n] (RIRS : Matrix n n ℂ) :
    tildeRIRS 1 RIRS = RIRS := by
  simp [tildeRIRS]

/-- Effective BS-UE channel covariance matrix
$\mathbf{R}_k = \beta_{\mathrm{d},k}\mathbf{R}_{\mathrm{BS},k} +
\beta_{2,k}\mathbf{H}_1\boldsymbol{\Phi}\widetilde{\mathbf{R}}_{\mathrm{IRS},k}
\boldsymbol{\Phi}^{\mathsf{H}}\mathbf{H}_1^{\mathsf{H}}$. -/
def effectiveCovariance {m n : Type*} [Fintype n] [DecidableEq n] (βd β2 : ℝ)
    (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ)
    (mCF : ℝ) (RIRS : Matrix n n ℂ) : Matrix m m ℂ :=
  (βd : ℂ) • RBS + (β2 : ℂ) • (H1 * Φ * tildeRIRS mCF RIRS * Φᴴ * H1ᴴ)

/-- Definitional unfolding of `effectiveCovariance`. -/
theorem effectiveCovariance_def {m n : Type*} [Fintype n] [DecidableEq n] (βd β2 : ℝ)
    (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ)
    (mCF : ℝ) (RIRS : Matrix n n ℂ) :
    effectiveCovariance βd β2 RBS H1 Φ mCF RIRS =
      (βd : ℂ) • RBS + (β2 : ℂ) • (H1 * Φ * tildeRIRS mCF RIRS * Φᴴ * H1ᴴ) := by
  rfl

/-- Rewrite the IRS-assisted term in `effectiveCovariance` as a single congruence
$(H_1\Phi)\widetilde{R}_{\mathrm{IRS}}(H_1\Phi)^{\mathsf{H}}$. -/
theorem effectiveCovariance_irs_term_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (mCF : ℝ) (RIRS : Matrix n n ℂ) :
    H1 * Φ * tildeRIRS mCF RIRS * Φᴴ * H1ᴴ =
      (H1 * Φ) * tildeRIRS mCF RIRS * (H1 * Φ)ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- If $\mathbf{R}_{\mathrm{BS},k}$ and $\mathbf{R}_{\mathrm{IRS},k}$ are Hermitian, then
$\mathbf{R}_k$ is Hermitian. -/
theorem effectiveCovariance_isHermitian {m n : Type*} [Fintype n] [DecidableEq n]
    (βd β2 : ℝ) {RBS : Matrix m m ℂ} (hRBS : RBS.IsHermitian)
    (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (mCF : ℝ)
    {RIRS : Matrix n n ℂ} (hRIRS : RIRS.IsHermitian) :
    (effectiveCovariance βd β2 RBS H1 Φ mCF RIRS).IsHermitian := by
  unfold effectiveCovariance
  rw [effectiveCovariance_irs_term_eq]
  have hCongr : ((H1 * Φ) * tildeRIRS mCF RIRS * (H1 * Φ)ᴴ).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_mul (H1 * Φ)ᴴ (tildeRIRS_isHermitian mCF hRIRS)
  exact (isHermitian_smul_real βd hRBS).add (isHermitian_smul_real β2 hCongr)

/-- If $\beta_{\mathrm{d},k}, \beta_{2,k} \ge 0$, $m^2 \le 1$, and
$\mathbf{R}_{\mathrm{BS},k}, \mathbf{R}_{\mathrm{IRS},k}$ are PSD, then $\mathbf{R}_k$ is PSD. -/
theorem effectiveCovariance_posSemidef {m n : Type*} [Fintype n] [DecidableEq n]
    {βd β2 : ℝ} (hβd : 0 ≤ βd) (hβ2 : 0 ≤ β2) {RBS : Matrix m m ℂ} (hRBS : RBS.PosSemidef)
    (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) {mCF : ℝ} (hm : mCF ^ 2 ≤ 1)
    {RIRS : Matrix n n ℂ} (hRIRS : RIRS.PosSemidef) :
    (effectiveCovariance βd β2 RBS H1 Φ mCF RIRS).PosSemidef := by
  unfold effectiveCovariance
  rw [effectiveCovariance_irs_term_eq]
  have hCongr := (tildeRIRS_posSemidef hm hRIRS).mul_mul_conjTranspose_same (H1 * Φ)
  exact (hRBS.smul (RCLike.ofReal_nonneg.mpr hβd)).add
    (hCongr.smul (RCLike.ofReal_nonneg.mpr hβ2))

/-- Helper collapsing
$H_1 \Phi \Phi^{\mathsf{H}} H_1^{\mathsf{H}} = \alpha^2 H_1 H_1^{\mathsf{H}}$. -/
private theorem irs_congruence_unit_modulus {m n : Type*} [Fintype n] [DecidableEq n]
    (H1 : Matrix m n ℂ) (α : ℝ) {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) :
    H1 * irsReflectionMatrix α ϕ * (irsReflectionMatrix α ϕ)ᴴ * H1ᴴ =
      ((α ^ 2 : ℝ) : ℂ) • (H1 * H1ᴴ) := by
  rw [Matrix.mul_assoc H1, irsReflectionMatrix_mul_conjTranspose_of_isUnitModulusPhase α hϕ,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Under uniform IRS phase errors ($m = 0$) and $|\phi_i| = 1$,
$\mathbf{R}_k = \beta_{\mathrm{d},k}\mathbf{R}_{\mathrm{BS},k} +
\alpha^2\beta_{2,k}\mathbf{H}_1\mathbf{H}_1^{\mathsf{H}}$. -/
theorem remark1_effectiveCovariance_of_mCF_eq_zero {m n : Type*} [Fintype n] [DecidableEq n]
    (βd β2 : ℝ) (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ) (α : ℝ)
    {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) (RIRS : Matrix n n ℂ) :
    effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ) 0 RIRS =
      (βd : ℂ) • RBS + ((α ^ 2 * β2 : ℝ) : ℂ) • (H1 * H1ᴴ) := by
  unfold effectiveCovariance
  rw [tildeRIRS_zero, Matrix.mul_one, irs_congruence_unit_modulus H1 α hϕ, smul_smul,
    ← Complex.ofReal_mul, mul_comm β2]

/-- Unit-amplitude ($\alpha = 1$) specialization of `remark1_effectiveCovariance_of_mCF_eq_zero`. -/
theorem remark1_effectiveCovariance_of_mCF_eq_zero_unit_alpha
    {m n : Type*} [Fintype n] [DecidableEq n] (βd β2 : ℝ) (RBS : Matrix m m ℂ)
    (H1 : Matrix m n ℂ) {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) (RIRS : Matrix n n ℂ) :
    effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix 1 ϕ) 0 RIRS =
      (βd : ℂ) • RBS + (β2 : ℂ) • (H1 * H1ᴴ) := by
  rw [remark1_effectiveCovariance_of_mCF_eq_zero βd β2 RBS H1 1 hϕ RIRS]; norm_num

/-- Under uncorrelated IRS fading ($\mathbf{R}_{\mathrm{IRS},k} = \mathbf{I}_N$) and
$|\phi_i| = 1$, $\mathbf{R}_k = \beta_{\mathrm{d},k}\mathbf{R}_{\mathrm{BS},k} +
\alpha^2\beta_{2,k}\mathbf{H}_1\mathbf{H}_1^{\mathsf{H}}$ for any $m$. -/
theorem remark1_effectiveCovariance_of_uncorrelated_irs {m n : Type*} [Fintype n] [DecidableEq n]
    (βd β2 : ℝ) (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ) (α : ℝ)
    {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) (mCF : ℝ) :
    effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ) mCF 1 =
      (βd : ℂ) • RBS + ((α ^ 2 * β2 : ℝ) : ℂ) • (H1 * H1ᴴ) := by
  unfold effectiveCovariance
  rw [tildeRIRS_one, Matrix.mul_one, irs_congruence_unit_modulus H1 α hϕ, smul_smul,
    ← Complex.ofReal_mul, mul_comm β2]

/-- Unit-amplitude ($\alpha = 1$) specialization of
`remark1_effectiveCovariance_of_uncorrelated_irs`. -/
theorem remark1_effectiveCovariance_of_uncorrelated_irs_unit_alpha
    {m n : Type*} [Fintype n] [DecidableEq n] (βd β2 : ℝ) (RBS : Matrix m m ℂ)
    (H1 : Matrix m n ℂ) {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) (mCF : ℝ) :
    effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix 1 ϕ) mCF 1 =
      (βd : ℂ) • RBS + (β2 : ℂ) • (H1 * H1ᴴ) := by
  rw [remark1_effectiveCovariance_of_uncorrelated_irs βd β2 RBS H1 1 hϕ mCF]; norm_num

/-- Remark 1 phase invariance: whenever $m = 0$ or $\mathbf{R}_{\mathrm{IRS},k} = \mathbf{I}_N$,
any two unit-modulus phase vectors induce the exact same $\mathbf{R}_k$. -/
theorem remark1_phase_invariance {m n : Type*} [Fintype n] [DecidableEq n]
    (βd β2 : ℝ) (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ) (α : ℝ)
    {ϕ₁ ϕ₂ : n → ℂ} (hϕ₁ : IsUnitModulusPhase ϕ₁) (hϕ₂ : IsUnitModulusPhase ϕ₂)
    {mCF : ℝ} {RIRS : Matrix n n ℂ} (hcase : mCF = 0 ∨ RIRS = 1) :
    effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ₁) mCF RIRS =
      effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ₂) mCF RIRS := by
  rcases hcase with rfl | rfl
  · rw [remark1_effectiveCovariance_of_mCF_eq_zero βd β2 RBS H1 α hϕ₁ RIRS,
      remark1_effectiveCovariance_of_mCF_eq_zero βd β2 RBS H1 α hϕ₂ RIRS]
  · rw [remark1_effectiveCovariance_of_uncorrelated_irs βd β2 RBS H1 α hϕ₁ mCF,
      remark1_effectiveCovariance_of_uncorrelated_irs βd β2 RBS H1 α hϕ₂ mCF]

/-- Entry evaluation of
$\boldsymbol{\Phi}\widetilde{\mathbf{R}}_{\mathrm{IRS},k}\boldsymbol{\Phi}^{\mathsf{H}}$. -/
theorem irsReflectionMatrix_mul_tildeRIRS_mul_conjTranspose_apply
    {n : Type*} [Fintype n] [DecidableEq n] (α mCF : ℝ) (ϕ : n → ℂ)
    (RIRS : Matrix n n ℂ) (i j : n) :
    (irsReflectionMatrix α ϕ * tildeRIRS mCF RIRS * (irsReflectionMatrix α ϕ)ᴴ) i j =
      ((α : ℂ) * ϕ i) * tildeRIRS mCF RIRS i j * star ((α : ℂ) * ϕ j) := by
  simp [irsReflectionMatrix, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- Remark 1 converse for
$\boldsymbol{\Phi}\widetilde{\mathbf{R}}_{\mathrm{IRS},k}\boldsymbol{\Phi}^{\mathsf{H}}$:
when $m \neq 0$, $\alpha \neq 0$, and $\mathbf{R}_{\mathrm{IRS},k}$ has a nonzero off-diagonal
entry, two unit-modulus phase vectors yield distinct conjugated IRS correlation matrices. -/
theorem remark1_phase_dependence_of_offDiag_ne_zero
    {n : Type*} [Fintype n] [DecidableEq n] {α mCF : ℝ} (hα : α ≠ 0) (hm : mCF ≠ 0)
    {RIRS : Matrix n n ℂ} (hoff : ∃ i j : n, i ≠ j ∧ RIRS i j ≠ 0) :
    ∃ ϕ₁ ϕ₂ : n → ℂ, IsUnitModulusPhase ϕ₁ ∧ IsUnitModulusPhase ϕ₂ ∧
      irsReflectionMatrix α ϕ₁ * tildeRIRS mCF RIRS * (irsReflectionMatrix α ϕ₁)ᴴ ≠
        irsReflectionMatrix α ϕ₂ * tildeRIRS mCF RIRS * (irsReflectionMatrix α ϕ₂)ᴴ := by
  rcases hoff with ⟨i, j, hij, hRij⟩
  refine ⟨fun _ ↦ 1, fun k ↦ if k = i then -1 else 1, fun _ ↦ by simp,
    fun k ↦ by by_cases hk : k = i <;> simp [hk], fun hEq ↦ ?_⟩
  have hentry := congr_fun (congr_fun hEq i) j
  rw [irsReflectionMatrix_mul_tildeRIRS_mul_conjTranspose_apply,
    irsReflectionMatrix_mul_tildeRIRS_mul_conjTranspose_apply] at hentry
  have hji : j ≠ i := Ne.symm hij
  simp only [↓reduceIte, hji, mul_one, mul_neg, Complex.star_def, Complex.conj_ofReal] at hentry
  have htilde_ij : tildeRIRS mCF RIRS i j = ((mCF ^ 2 : ℝ) : ℂ) * RIRS i j := by
    simp [tildeRIRS, Matrix.one_apply_ne hij]
  rw [htilde_ij] at hentry
  have hzero : (2 : ℂ) * (α : ℂ) * (α : ℂ) * ((mCF ^ 2 : ℝ) : ℂ) * RIRS i j = 0 := by
    linear_combination hentry
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hmc : ((mCF ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hαc) hαc) hmc) hRij hzero

/-- Strengthened Remark 1 converse for $\mathbf{R}_k$: when $\alpha \neq 0$, $m \neq 0$,
$\beta_{2,k} \neq 0$, $\mathbf{R}_{\mathrm{IRS},k}$ has a nonzero off-diagonal entry, and
$\mathbf{H}_1$ is left-invertible ($\exists \mathbf{L}, \mathbf{L}\mathbf{H}_1 = \mathbf{I}_N$),
there exist unit-modulus phases producing distinct effective covariances
$\mathbf{R}_k(\boldsymbol{\phi}_1) \neq \mathbf{R}_k(\boldsymbol{\phi}_2)$. -/
theorem remark1_effectiveCovariance_phase_dependence
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (βd : ℝ) {β2 α mCF : ℝ} (hβ2 : β2 ≠ 0) (hα : α ≠ 0) (hm : mCF ≠ 0)
    (RBS : Matrix m m ℂ) {H1 : Matrix m n ℂ} (hH1 : ∃ L : Matrix n m ℂ, L * H1 = 1)
    {RIRS : Matrix n n ℂ} (hoff : ∃ i j : n, i ≠ j ∧ RIRS i j ≠ 0) :
    ∃ ϕ₁ ϕ₂ : n → ℂ, IsUnitModulusPhase ϕ₁ ∧ IsUnitModulusPhase ϕ₂ ∧
      effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ₁) mCF RIRS ≠
        effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ₂) mCF RIRS := by
  obtain ⟨L, hL⟩ := hH1
  obtain ⟨ϕ₁, ϕ₂, hϕ₁, hϕ₂, hne⟩ := remark1_phase_dependence_of_offDiag_ne_zero hα hm hoff
  refine ⟨ϕ₁, ϕ₂, hϕ₁, hϕ₂, fun hEq ↦ hne ?_⟩
  unfold effectiveCovariance at hEq
  have hcongr := smul_right_injective (Matrix m m ℂ) (Complex.ofReal_ne_zero.mpr hβ2)
    (add_left_cancel hEq)
  have hLH : H1ᴴ * Lᴴ = (1 : Matrix n n ℂ) := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  have hcancel (A : Matrix n n ℂ) : L * (H1 * A * H1ᴴ) * Lᴴ = A := by
    calc
      L * (H1 * A * H1ᴴ) * Lᴴ = (L * H1) * A * (H1ᴴ * Lᴴ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hL, hLH, Matrix.one_mul, Matrix.mul_one]
  have hcongr' :
      H1 * (irsReflectionMatrix α ϕ₁ * tildeRIRS mCF RIRS * (irsReflectionMatrix α ϕ₁)ᴴ) * H1ᴴ =
        H1 * (irsReflectionMatrix α ϕ₂ * tildeRIRS mCF RIRS * (irsReflectionMatrix α ϕ₂)ᴴ) *
          H1ᴴ := by
    simpa only [Matrix.mul_assoc] using hcongr
  simpa only [hcancel] using congrArg (fun X ↦ L * X * Lᴴ) hcongr'

/-! ## Section 4: Additive Transceiver Hardware Impairments (AT-HIs) -/

/-- Uplink UE transmit distortion variance $\Lambda_k = \kappa_{\mathrm{UE}}\frac{p_k}{M}$. -/
noncomputable def txDistortionVar {m k : Type*} [Fintype m] (κUE : ℝ) (p : k → ℝ) (i : k) : ℝ :=
  κUE * (p i / (Fintype.card m : ℝ))

/-- Definitional unfolding of `txDistortionVar`. -/
theorem txDistortionVar_def {m k : Type*} [Fintype m] (κUE : ℝ) (p : k → ℝ) (i : k) :
    txDistortionVar (m := m) κUE p i = κUE * (p i / (Fintype.card m : ℝ)) := by
  rfl

/-- Ideal UE transmitter ($\kappa_{\mathrm{UE}} = 0$): transmit distortion variance vanishes. -/
@[simp, grind =]
theorem txDistortionVar_zero {m k : Type*} [Fintype m] (p : k → ℝ) (i : k) :
    txDistortionVar (m := m) 0 p i = 0 := by
  simp [txDistortionVar]

/-- Nonnegativity of `txDistortionVar` when $\kappa_{\mathrm{UE}} \ge 0$ and $p_i \ge 0$. -/
theorem txDistortionVar_nonneg {m k : Type*} [Fintype m] {κUE : ℝ} (hκ : 0 ≤ κUE)
    {p : k → ℝ} (i : k) (hp : 0 ≤ p i) :
    0 ≤ txDistortionVar (m := m) κUE p i :=
  mul_nonneg hκ (div_nonneg hp (Nat.cast_nonneg _))

/-- Uplink BS receive distortion conditional covariance matrix
$\boldsymbol{\Upsilon} = \kappa_{\mathrm{BS}}\sum_{i=1}^K \frac{p_i}{M}
\mathrm{diag}(|h_{i,1}|^2, \ldots, |h_{i,M}|^2)$. -/
noncomputable def rxDistortionCov {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (κBS : ℝ) (p : k → ℝ) (h : k → m → ℂ) : Matrix m m ℂ :=
  ∑ i : k, ((κBS * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
    Matrix.diagonal (fun a ↦ ((‖h i a‖ ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `rxDistortionCov`. -/
theorem rxDistortionCov_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (κBS : ℝ) (p : k → ℝ) (h : k → m → ℂ) :
    rxDistortionCov κBS p h =
      ∑ i : k, ((κBS * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
        Matrix.diagonal (fun a ↦ ((‖h i a‖ ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Ideal BS receiver ($\kappa_{\mathrm{BS}} = 0$): receive distortion covariance vanishes. -/
@[simp, grind =]
theorem rxDistortionCov_zero {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (p : k → ℝ) (h : k → m → ℂ) :
    rxDistortionCov 0 p h = 0 := by
  simp [rxDistortionCov]

/-- Transmit distortion covariance matrix
$\mathbf{C}_{\delta_{\mathrm{t}}} = \kappa_{\mathrm{UE}}\sum_{i=1}^K \frac{p_i}{M}
\mathbf{h}_i\mathbf{h}_i^{\mathsf{H}}$. -/
noncomputable def txDistortionMatrix {m k : Type*} [Fintype m] [Fintype k]
    (κUE : ℝ) (p : k → ℝ) (h : k → m → ℂ) : Matrix m m ℂ :=
  ∑ i : k, ((κUE * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) • outerSelf (h i)

/-- Definitional unfolding of `txDistortionMatrix`. -/
theorem txDistortionMatrix_def {m k : Type*} [Fintype m] [Fintype k]
    (κUE : ℝ) (p : k → ℝ) (h : k → m → ℂ) :
    txDistortionMatrix κUE p h =
      ∑ i : k, ((κUE * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) • outerSelf (h i) := by
  rfl

/-- Ideal UE hardware ($\kappa_{\mathrm{UE}} = 0$) specialization of `txDistortionMatrix`. -/
@[simp, grind =]
theorem txDistortionMatrix_zero {m k : Type*} [Fintype m] [Fintype k]
    (p : k → ℝ) (h : k → m → ℂ) :
    txDistortionMatrix 0 p h = 0 := by
  simp [txDistortionMatrix]

/-- `txDistortionMatrix` is positive semidefinite when $\kappa_{\mathrm{UE}} \ge 0$ and
$p_i \ge 0$ for all $i$. -/
theorem txDistortionMatrix_posSemidef {m k : Type*} [Fintype m] [Fintype k]
    {κUE : ℝ} (hκ : 0 ≤ κUE) {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) (h : k → m → ℂ) :
    (txDistortionMatrix κUE p h).PosSemidef := by
  unfold txDistortionMatrix
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ (outerSelf_posSemidef (h i)).smul ?_
  exact RCLike.ofReal_nonneg.mpr (txDistortionVar_nonneg hκ i (hp i))

/-- Receive distortion covariance matrix expressed via Mathlib's `Matrix.hadamard`:
$\mathbf{C}_{\delta_{\mathrm{r}}} = \kappa_{\mathrm{BS}}\sum_{i=1}^K \frac{p_i}{M}
\mathbf{I}_M \circ (\mathbf{h}_i\mathbf{h}_i^{\mathsf{H}})$. -/
noncomputable def rxDistortionMatrix {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (κBS : ℝ) (p : k → ℝ) (h : k → m → ℂ) : Matrix m m ℂ :=
  ∑ i : k, ((κBS * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) • Matrix.hadamard 1 (outerSelf (h i))

/-- Definitional unfolding of `rxDistortionMatrix`. -/
theorem rxDistortionMatrix_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (κBS : ℝ) (p : k → ℝ) (h : k → m → ℂ) :
    rxDistortionMatrix κBS p h =
      ∑ i : k, ((κBS * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
        Matrix.hadamard 1 (outerSelf (h i)) := by
  rfl

/-- Equivalence of the Hadamard representation $\mathbf{C}_{\delta_{\mathrm{r}}}$ and the diagonal
representation $\boldsymbol{\Upsilon}$. -/
theorem rxDistortionMatrix_eq_rxDistortionCov {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (κBS : ℝ) (p : k → ℝ) (h : k → m → ℂ) :
    rxDistortionMatrix κBS p h = rxDistortionCov κBS p h := by
  unfold rxDistortionMatrix rxDistortionCov
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hadamard_one_outerSelf]

/-- Ideal BS hardware ($\kappa_{\mathrm{BS}} = 0$) specialization of `rxDistortionMatrix`. -/
@[simp, grind =]
theorem rxDistortionMatrix_zero {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (p : k → ℝ) (h : k → m → ℂ) :
    rxDistortionMatrix 0 p h = 0 := by
  simp [rxDistortionMatrix]

/-- `rxDistortionMatrix` is positive semidefinite when $\kappa_{\mathrm{BS}} \ge 0$ and
$p_i \ge 0$ for all $i$. -/
theorem rxDistortionMatrix_posSemidef {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    {κBS : ℝ} (hκ : 0 ≤ κBS) {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) (h : k → m → ℂ) :
    (rxDistortionMatrix κBS p h).PosSemidef := by
  unfold rxDistortionMatrix
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hc : (0 : ℂ) ≤ ((κBS * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) :=
    RCLike.ofReal_nonneg.mpr (mul_nonneg hκ (div_nonneg (hp i) (Nat.cast_nonneg _)))
  exact (Matrix.PosSemidef.one.hadamard (outerSelf_posSemidef (h i))).smul hc

/-! ## Section 5: Weighted SINR and Core Deterministic Equivalent Scalars -/

/-- Weighted SINR $\gamma_j / \eta_j$ for user $j$ with priority weight $\eta_j$. -/
noncomputable def weightedSINR {k : Type*} (η γ : k → ℝ) (j : k) : ℝ :=
  γ j / η j

/-- Definitional unfolding of `weightedSINR`. -/
theorem weightedSINR_def {k : Type*} (η γ : k → ℝ) (j : k) :
    weightedSINR η γ j = γ j / η j := by
  rfl

/-- Minimum weighted SINR $\min_{j} \frac{\gamma_j}{\eta_j}$ across all $K$ users. -/
noncomputable def minWeightedSINR {k : Type*} [Fintype k] [Nonempty k] (η γ : k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (weightedSINR η γ)

/-- Definitional unfolding of `minWeightedSINR`. -/
theorem minWeightedSINR_def {k : Type*} [Fintype k] [Nonempty k] (η γ : k → ℝ) :
    minWeightedSINR η γ = Finset.univ.inf' Finset.univ_nonempty (weightedSINR η γ) := by
  rfl

/-- Epigraph equivalence: when $\eta_i > 0$ for all $i$, $\gamma_i \ge \eta_i \tau$ for all $i$
if and only if $\tau \le \min_i \frac{\gamma_i}{\eta_i}$. -/
theorem sinr_constraint_iff_le_minWeightedSINR {k : Type*} [Fintype k] [Nonempty k]
    {η γ : k → ℝ} (hη : ∀ i : k, 0 < η i) (τ : ℝ) :
    (∀ i : k, η i * τ ≤ γ i) ↔ τ ≤ minWeightedSINR η γ := by
  rw [minWeightedSINR, Finset.le_inf'_iff]
  refine ⟨fun h i _ ↦ ?_, fun h i ↦ ?_⟩
  · rw [weightedSINR, le_div_iff₀ (hη i), mul_comm]; exact h i
  · have hi := h i (Finset.mem_univ i)
    rw [weightedSINR, le_div_iff₀ (hη i), mul_comm] at hi; exact hi

/-- Equalized weighted SINR property: if $\frac{\gamma_i}{\eta_i} = \tau^{\star}$ for all $i$
with $\eta_i > 0$, then $\min_i \frac{\gamma_i}{\eta_i} = \tau^{\star}$ and
$\gamma_i = \eta_i \tau^{\star}$ for all $i$. -/
theorem equalized_weightedSINR_characterization {k : Type*} [Fintype k] [Nonempty k]
    {η γ : k → ℝ} (hη : ∀ i : k, 0 < η i) (τstar : ℝ)
    (heq : ∀ i : k, weightedSINR η γ i = τstar) :
    minWeightedSINR η γ = τstar ∧ ∀ i : k, γ i = η i * τstar := by
  refine ⟨le_antisymm ?_ ?_, fun i ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty k›
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq (heq i₀)
  · rw [minWeightedSINR, Finset.le_inf'_iff]
    exact fun i _ ↦ (heq i).ge
  · have hi := heq i
    rw [weightedSINR, div_eq_iff (ne_of_gt (hη i)), mul_comm] at hi; exact hi

/-- Deterministic equivalent fundamental trace parameter
$\delta_j = \frac{1}{M}\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_j\mathbf{T})$. -/
noncomputable def deDeltaParam {m k : Type*} [Fintype m] (R : k → Matrix m m ℂ)
    (T : Matrix m m ℂ) (j : k) : ℝ :=
  (1 / (Fintype.card m : ℝ)) * (R j * T).trace.re

/-- Definitional unfolding of `deDeltaParam`. -/
theorem deDeltaParam_def {m k : Type*} [Fintype m] (R : k → Matrix m m ℂ)
    (T : Matrix m m ℂ) (j : k) :
    deDeltaParam R T j = (1 / (Fintype.card m : ℝ)) * (R j * T).trace.re := by
  rfl

/-- Deterministic equivalent uplink SINR
$\bar{\gamma}_j = p_j \frac{\delta_j}{1 + \kappa_{\mathrm{UE}} p_j \delta_j}$. -/
noncomputable def deSINR {k : Type*} (κUE : ℝ) (p δ : k → ℝ) (j : k) : ℝ :=
  p j * (δ j / (1 + κUE * p j * δ j))

/-- Definitional unfolding of `deSINR`. -/
theorem deSINR_def {k : Type*} (κUE : ℝ) (p δ : k → ℝ) (j : k) :
    deSINR κUE p δ j = p j * (δ j / (1 + κUE * p j * δ j)) := by
  rfl

/-- Deterministic equivalent weighted SINR $\bar{\tau}_j = \bar{\gamma}_j / \eta_j$. -/
noncomputable def deWeightedSINR {k : Type*} (κUE : ℝ) (η p δ : k → ℝ) (j : k) : ℝ :=
  deSINR κUE p δ j / η j

/-- Definitional unfolding of `deWeightedSINR`. -/
theorem deWeightedSINR_def {k : Type*} (κUE : ℝ) (η p δ : k → ℝ) (j : k) :
    deWeightedSINR κUE η p δ j = deSINR κUE p δ j / η j := by
  rfl

/-- `deWeightedSINR` coincides with `weightedSINR` applied to `deSINR`. -/
@[simp, grind =]
theorem weightedSINR_deSINR {k : Type*} (κUE : ℝ) (η p δ : k → ℝ) (j : k) :
    weightedSINR η (deSINR κUE p δ) j = deWeightedSINR κUE η p δ j := by
  rfl

end Papers.arxiv_2107_02626
