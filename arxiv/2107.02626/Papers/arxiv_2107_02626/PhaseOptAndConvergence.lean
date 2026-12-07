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

public import Papers.arxiv_2107_02626.ReceiverAndDE
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix

/-!
# IRS Phase Optimization, Projected Gradient Ascent, and Wirtinger Calculus

This module formalizes the IRS reflect beamforming matrix (RBM) phase optimization and Wirtinger
calculus results of Papazafeiropoulos, Pan, Elbir, Nguyen, Kourtessis, and Chatzinotas, *Asymptotic
Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments*
(`arXiv:2107.02626v1`):

1. **Problem $(\mathcal{P}2)$ and Projected Gradient Ascent (PGA)** (Section IV, Eqs. (21)–(23)):
   unprojected step `pgaUnprojectedStep`, unit-modulus projection `unitModulusProj`, projected step
   `pgaProjectedStep`, feasibility, and Euclidean projection optimality.
2. **Genuine Wirtinger Calculus for Lemma 3 and Appendix A**: Fréchet and conjugate Wirtinger
derivatives
   (`TauCeti.conjWirtingerDeriv`) of `effectiveCovariance`, diagonal Hadamard projection
   `Matrix.hadamard 1`, matrix inversion, `deDeltaParam`, and `deWeightedSINR` (together with its
   unit-power specialization `wirtingerDeriv_deWeightedSINR_unit_power`), yielding both the
   repaired fixed-point derivative equation (`lemma3_conjWirtingerDeriv_tauStar_eq`) and the
   scaling-invariant `[Hoydis2013, Thm. 1]` variant (`lemma3_conjWirtingerDeriv_tauStar_trueDE_eq`),
   together with concrete counterexamples (`README.md` `## Formalization Notes` items 4–5).

All declarations and proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix Complex BigOperators Filter Topology TauCeti
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ## Section 1: Problem $(\mathcal{P}2)$ and Projected Gradient Ascent (PGA) -/

/-- Unprojected gradient ascent phase update step
$\tilde{\mathbf{s}}^{i+1} = \mathbf{s}^i + \mu \mathbf{q}^i$ with step size $\mu \in \mathbb{R}$
and complex ascent direction $\mathbf{q}^i \in \mathbb{C}^N$. -/
def pgaUnprojectedStep {n : Type*} (s q : n → ℂ) (μ : ℝ) : n → ℂ :=
  fun i ↦ s i + (μ : ℂ) * q i

/-- Definitional unfolding of `pgaUnprojectedStep`. -/
theorem pgaUnprojectedStep_def {n : Type*} (s q : n → ℂ) (μ : ℝ) :
    pgaUnprojectedStep s q μ = fun i ↦ s i + (μ : ℂ) * q i := by
  rfl

/-- Component evaluation of `pgaUnprojectedStep`. -/
@[simp, grind =]
theorem pgaUnprojectedStep_apply {n : Type*} (s q : n → ℂ) (μ : ℝ) (i : n) :
    pgaUnprojectedStep s q μ i = s i + (μ : ℂ) * q i := by
  rfl

/-- Unit-modulus complex phase projection $\Pi_{|\cdot|=1}(z) = z / |z|$ (with totalized fallback
$1$ at $z = 0$ so that $|\Pi_{|\cdot|=1}(z)| = 1$ for every $z \in \mathbb{C}$). -/
noncomputable def unitModulusProj (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Definitional unfolding of `unitModulusProj`. -/
theorem unitModulusProj_def (z : ℂ) :
    unitModulusProj z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  rfl

/-- For every $z \in \mathbb{C}$, `unitModulusProj z` has unit modulus
$\|\mathrm{unitModulusProj}(z)\| = 1$. -/
@[simp, grind =]
theorem norm_unitModulusProj (z : ℂ) : ‖unitModulusProj z‖ = 1 := by
  rw [unitModulusProj_def]
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- For every $z \in \mathbb{C}$, the unit-modulus projection coincides unconditionally with the
polar phase exponential $\exp(j \arg(z))$. -/
theorem unitModulusProj_eq_exp_I_arg (z : ℂ) :
    unitModulusProj z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  rw [unitModulusProj_def]
  split_ifs with hz
  · subst hz; simp
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_eq_iff hnorm_ne, mul_comm (Complex.exp _), mul_comm Complex.I,
      Complex.norm_mul_exp_arg_mul_I]

/-- Projected gradient ascent (PGA) step for the IRS phase vector:
$\mathbf{s}^{i+1} = \exp(j \arg(\mathbf{s}^i + \mu \mathbf{q}^i))$. -/
noncomputable def pgaProjectedStep {n : Type*} (s q : n → ℂ) (μ : ℝ) : n → ℂ :=
  fun i ↦ unitModulusProj (pgaUnprojectedStep s q μ i)

/-- Definitional unfolding of `pgaProjectedStep`. -/
theorem pgaProjectedStep_def {n : Type*} (s q : n → ℂ) (μ : ℝ) :
    pgaProjectedStep s q μ = fun i ↦ unitModulusProj (pgaUnprojectedStep s q μ i) := by
  rfl

/-- Component evaluation of `pgaProjectedStep`. -/
@[simp, grind =]
theorem pgaProjectedStep_apply {n : Type*} (s q : n → ℂ) (μ : ℝ) (i : n) :
    pgaProjectedStep s q μ i = unitModulusProj (pgaUnprojectedStep s q μ i) := by
  rfl

/-- The projected gradient ascent update `pgaProjectedStep` satisfies `IsUnitModulusPhase`. -/
theorem pgaProjectedStep_isUnitModulusPhase {n : Type*} (s q : n → ℂ) (μ : ℝ) :
    IsUnitModulusPhase (pgaProjectedStep s q μ) := by
  rw [isUnitModulusPhase_iff]; intro i; simp

/-- Distance from $z \in \mathbb{C}$ to `unitModulusProj z` equals $|\|z\| - 1|$. -/
theorem norm_sub_unitModulusProj_eq (z : ℂ) : ‖unitModulusProj z - z‖ = |‖z‖ - 1| := by
  rw [unitModulusProj_def]
  split_ifs with hz
  · subst hz; simp
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hfactor : z / (‖z‖ : ℂ) - z = (((1 - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ)) * z := by
      field_simp; push_cast; ring
    rw [hfactor, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (norm_nonneg z), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz),
      abs_sub_comm]

/-- Squared Euclidean distance from $z \in \mathbb{C}$ to `unitModulusProj z` equals
$(\|z\| - 1)^2$. -/
theorem norm_sub_unitModulusProj_sq_eq (z : ℂ) :
    ‖unitModulusProj z - z‖ ^ 2 = (‖z‖ - 1) ^ 2 := by
  rw [norm_sub_unitModulusProj_eq, sq_abs]

/-- Pointwise Euclidean projection optimality of `unitModulusProj` onto the unit circle. -/
theorem norm_sub_unitModulusProj_sq_le (z : ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖unitModulusProj z - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  rw [norm_sub_unitModulusProj_sq_eq]
  have h1 : |‖z‖ - 1| ≤ ‖w - z‖ := by rw [← hw, abs_sub_comm]; exact abs_norm_sub_norm_le w z
  have h2 : |‖z‖ - 1| ^ 2 ≤ ‖w - z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs] at h2

/-- Vector Euclidean projection optimality onto the unit-modulus torus: componentwise projection via
`unitModulusProj` minimizes $\|\mathbf{s} - \tilde{\mathbf{s}}\|^2$ over unit-modulus vectors. -/
theorem pgaProjectedStep_minimizes_sq_dist {n : Type*} [Fintype n] (s_tilde : n → ℂ) {s : n → ℂ}
    (hs : IsUnitModulusPhase s) :
    (∑ i : n, ‖unitModulusProj (s_tilde i) - s_tilde i‖ ^ 2) ≤
      ∑ i : n, ‖s i - s_tilde i‖ ^ 2 := by
  rw [isUnitModulusPhase_iff] at hs
  exact Finset.sum_le_sum fun i _ ↦ norm_sub_unitModulusProj_sq_le (s_tilde i) (hs i)

/-! ## Section 2: Genuine Wirtinger Calculus for Lemma 3 and Appendix A -/

/-- Wirtinger partial derivative matrix
$\frac{\partial \mathbf{R}_k}{\partial \phi_{\mathrm{idx}}^*} =
\alpha \beta_{2,k} \mathbf{H}_1 \boldsymbol{\Phi} \widetilde{\mathbf{R}}_{\mathrm{IRS},k}
\mathbf{E}_{\mathrm{idx},\mathrm{idx}} \mathbf{H}_1^{\mathsf{H}}$. -/
def wirtingerDerivRk {m n : Type*} [Fintype n] [DecidableEq n] (α β2 : ℝ) (H1 : Matrix m n ℂ)
    (Φ : Matrix n n ℂ) (mCF : ℝ) (RIRS : Matrix n n ℂ) (idx : n) : Matrix m m ℂ :=
  ((α * β2 : ℝ) : ℂ) •
    (H1 * Φ * tildeRIRS mCF RIRS * Matrix.single idx idx (1 : ℂ) * H1ᴴ)

/-- Definitional unfolding of `wirtingerDerivRk`. -/
theorem wirtingerDerivRk_def {m n : Type*} [Fintype n] [DecidableEq n] (α β2 : ℝ)
    (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (mCF : ℝ) (RIRS : Matrix n n ℂ) (idx : n) :
    wirtingerDerivRk α β2 H1 Φ mCF RIRS idx =
      ((α * β2 : ℝ) : ℂ) •
        (H1 * Φ * tildeRIRS mCF RIRS * Matrix.single idx idx (1 : ℂ) * H1ᴴ) := by
  rfl

private theorem trace_mul_single_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (idx : n) :
    (B * Matrix.single idx idx (1 : ℂ) * C).trace = (C * B) idx idx := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  change ∑ i : n, ((Matrix.single idx idx (1 : ℂ)) * (C * B)) i i = (C * B) idx idx
  rw [Finset.sum_eq_single idx]
  · simp [Matrix.mul_apply, Matrix.single_apply]
  · intro i _ hne; simp [Matrix.mul_apply, Ne.symm hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ idx))

/-- Trace identity for the Wirtinger derivative
$\frac{\partial \mathbf{R}_k}{\partial \phi_{\mathrm{idx}}^*}$:
$\mathrm{tr}(\mathbf{A}\frac{\partial \mathbf{R}_k}{\partial \phi_{\mathrm{idx}}^*}) =
\alpha \beta_{2,k} [\mathbf{H}_1^{\mathsf{H}}\mathbf{A}\mathbf{H}_1\boldsymbol{\Phi}
\widetilde{\mathbf{R}}_{\mathrm{IRS},k}]_{\mathrm{idx},\mathrm{idx}}$. -/
theorem trace_mul_wirtingerDerivRk {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (α β2 : ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (mCF : ℝ)
    (RIRS : Matrix n n ℂ) (idx : n) :
    (A * wirtingerDerivRk α β2 H1 Φ mCF RIRS idx).trace =
      ((α * β2 : ℝ) : ℂ) * (H1ᴴ * A * H1 * Φ * tildeRIRS mCF RIRS) idx idx := by
  rw [wirtingerDerivRk_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have hassoc :
      A * (H1 * Φ * tildeRIRS mCF RIRS * Matrix.single idx idx (1 : ℂ) * H1ᴴ) =
        (A * H1 * Φ * tildeRIRS mCF RIRS) * Matrix.single idx idx (1 : ℂ) * H1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, trace_mul_single_mul]
  simp only [Matrix.mul_assoc]

/-- Diagonal Hadamard trace identity for `wirtingerDerivRk` using canonical `Matrix.hadamard`. -/
theorem trace_mul_hadamard_one_wirtingerDerivRk {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (α β2 : ℝ) (H1 : Matrix m n ℂ)
    (Φ : Matrix n n ℂ) (mCF : ℝ) (RIRS : Matrix n n ℂ) (idx : n) :
    (A * Matrix.hadamard 1 (wirtingerDerivRk α β2 H1 Φ mCF RIRS idx)).trace =
      ((α * β2 : ℝ) : ℂ) *
        (H1ᴴ * Matrix.hadamard 1 A * H1 * Φ * tildeRIRS mCF RIRS) idx idx := by
  rw [trace_mul_hadamard_one, trace_mul_wirtingerDerivRk]

/-- Complex-linear maps commute with `conjWirtingerDeriv`. -/
private theorem conjWirtingerDeriv_comp_clm {V W Z : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] (L : W →L[ℂ] Z) {F : V → W} {x : V} (hF : DifferentiableAt ℝ F x) (v : V) :
    conjWirtingerDeriv (fun y ↦ L (F y)) x v = L (conjWirtingerDeriv F x v) := by
  have hcomp : fderiv ℝ (fun y ↦ L (F y)) x = (L.restrictScalars ℝ).comp (fderiv ℝ F x) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul,
    map_add]

private noncomputable def clmDiag {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) :
    (n → ℂ) →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ irsReflectionMatrix α ψ
      map_add' := fun a b ↦ by
        ext i j; by_cases h : i = j <;> simp [irsReflectionMatrix_def, h, mul_add]
      map_smul' := fun c a ↦ by
        ext i j; by_cases h : i = j <;> simp [irsReflectionMatrix_def, h]; ring }

private noncomputable def clmMatrixMulLeft {m n l : Type*} [Fintype n] [Fintype l]
    (A : Matrix m n ℂ) : Matrix n l ℂ →L[ℂ] Matrix m l ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ A * X
      map_add' := Matrix.mul_add A
      map_smul' := fun c X ↦ Matrix.mul_smul A c X }

private noncomputable def clmMatrixMulRight {m n l : Type*} [Fintype m] [Fintype n]
    (B : Matrix n l ℂ) : Matrix m n ℂ →L[ℂ] Matrix m l ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X * B
      map_add' := fun X Y ↦ Matrix.add_mul X Y B
      map_smul' := fun c X ↦ Matrix.smul_mul c X B }

private noncomputable def clmHadamardOne {m : Type*} [Fintype m] [DecidableEq m] :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ Matrix.hadamard 1 X
      map_add' := fun X Y ↦ by ext i j; simp [Matrix.hadamard_apply, mul_add]
      map_smul' := fun c X ↦ by ext i j; simp [Matrix.hadamard_apply]; ring }

private noncomputable def clmTrace {m : Type*} [Fintype m] :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c X ↦ Matrix.trace_smul c X }

private noncomputable def clmConjDiagReal {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) :
    (n → ℂ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ (irsReflectionMatrix α ψ)ᴴ
      map_add' := fun a b ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp [irsReflectionMatrix_def, Matrix.diagonal_conjTranspose, mul_add]
        · simp [irsReflectionMatrix_def, Matrix.diagonal_conjTranspose, h, Ne.symm h]
      map_smul' := fun c a ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp [irsReflectionMatrix_def, Matrix.diagonal_conjTranspose]; ring
        · simp [irsReflectionMatrix_def, Matrix.diagonal_conjTranspose, h, Ne.symm h] }

/-- General product rule for `conjWirtingerDeriv` on rectangular matrix multiplication. -/
private theorem conjWirtingerDeriv_matrix_mul_rect {V m n l : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Fintype m] [Fintype n] [Fintype l] [DecidableEq n] [DecidableEq l]
    {F : V → Matrix m n ℂ} {G : V → Matrix n l ℂ} {x : V}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (v : V) :
    DifferentiableAt ℝ (fun y ↦ F y * G y) x ∧
      conjWirtingerDeriv (fun y ↦ F y * G y) x v =
        conjWirtingerDeriv F x v * G x + F x * conjWirtingerDeriv G x v := by
  classical
  let P : Matrix m n ℂ →L[ℝ] Matrix n l ℂ →L[ℝ] Matrix m l ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (clmMatrixMulLeft X).restrictScalars ℝ
        map_add' := fun X Y ↦ by
          ext Z a b
          change ((X + Y) * Z) a b = (X * Z + Y * Z) a b
          rw [Matrix.add_mul]
        map_smul' := fun c X ↦ by
          ext Z a b
          change (((c : ℝ) • X) * Z) a b = ((c : ℝ) • (X * Z)) a b
          rw [Matrix.smul_mul] }
  have hcomp0 :=
    (P.isBoundedBilinearMap.hasFDerivAt (F x, G x)).comp x
      (hF.hasFDerivAt.prodMk hG.hasFDerivAt)
  have hcomp : HasFDerivAt (fun y ↦ F y * G y)
      ((P.isBoundedBilinearMap.deriv (F x, G x)).comp ((fderiv ℝ F x).prod (fderiv ℝ G x))) x :=
    hcomp0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hcomp.fderiv]
  have hstep : ∀ w : V,
      ((P.isBoundedBilinearMap.deriv (F x, G x)).comp ((fderiv ℝ F x).prod (fderiv ℝ G x))) w =
        F x * fderiv ℝ G x w + fderiv ℝ F x w * G x := fun _ ↦ rfl
  rw [hstep v, hstep (Complex.I • v)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

/-- Genuine Wirtinger derivative of the effective channel covariance matrix
$\mathbf{R}_k(\boldsymbol{\phi})$ with respect to $\phi_{\mathrm{idx}}^*$:
$\boldsymbol{\phi} \mapsto \mathbf{R}_k(\boldsymbol{\phi})$ is real-differentiable everywhere and
its conjugate Wirtinger derivative along $\mathbf{e}_{\mathrm{idx}}$ equals `wirtingerDerivRk`. -/
theorem conjWirtingerDeriv_effectiveCovariance {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (α βd β2 mCF : ℝ) (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ)
    (RIRS : Matrix n n ℂ) (ϕ : n → ℂ) (idx : n) :
    DifferentiableAt ℝ
        (fun ψ : n → ℂ ↦
          effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ψ) mCF RIRS) ϕ ∧
      conjWirtingerDeriv
          (fun ψ : n → ℂ ↦
            effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ψ) mCF RIRS)
          ϕ (Pi.single idx 1) =
        wirtingerDerivRk α β2 H1 (irsReflectionMatrix α ϕ) mCF RIRS idx := by
  let A : (n → ℂ) → Matrix m n ℂ :=
    fun ψ ↦ (clmMatrixMulRight (tildeRIRS mCF RIRS)) ((clmMatrixMulLeft H1) (clmDiag α ψ))
  let B : (n → ℂ) → Matrix n m ℂ :=
    fun ψ ↦ (clmMatrixMulRight H1ᴴ) (clmConjDiagReal α ψ)
  have hA_c : DifferentiableAt ℂ A ϕ :=
    ((clmMatrixMulRight (tildeRIRS mCF RIRS)).comp
      ((clmMatrixMulLeft H1).comp (clmDiag α))).differentiableAt
  have hA_r : DifferentiableAt ℝ A ϕ := hA_c.restrictScalars ℝ
  have hB_r : DifferentiableAt ℝ B ϕ :=
    (((clmMatrixMulRight H1ᴴ).restrictScalars ℝ).comp (clmConjDiagReal α)).differentiableAt
  obtain ⟨hAB_diff, hAB_conj⟩ :=
    conjWirtingerDeriv_matrix_mul_rect hA_r hB_r (Pi.single idx 1)
  have hfun_eq :
      (fun ψ : n → ℂ ↦ effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ψ) mCF RIRS) =
        (fun _ : n → ℂ ↦ (βd : ℂ) • RBS) + ((β2 : ℂ) • fun ψ ↦ A ψ * B ψ) := by
    funext ψ
    rw [effectiveCovariance_def]
    change (βd : ℂ) • RBS +
        (β2 : ℂ) • (H1 * irsReflectionMatrix α ψ * tildeRIRS mCF RIRS *
          (irsReflectionMatrix α ψ)ᴴ * H1ᴴ) =
      (βd : ℂ) • RBS +
        (β2 : ℂ) • ((H1 * irsReflectionMatrix α ψ * tildeRIRS mCF RIRS) *
          ((irsReflectionMatrix α ψ)ᴴ * H1ᴴ))
    simp only [Matrix.mul_assoc]
  have hdiff : DifferentiableAt ℝ
      (fun ψ : n → ℂ ↦ effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ψ) mCF RIRS) ϕ := by
    rw [hfun_eq]
    exact (differentiableAt_const _).add (hAB_diff.const_smul (β2 : ℂ))
  refine ⟨hdiff, ?_⟩
  have hB_conj : conjWirtingerDeriv B ϕ (Pi.single idx 1) =
      ((α : ℂ) • Matrix.single idx idx (1 : ℂ)) * H1ᴴ := by
    have hBf : fderiv ℝ B ϕ =
        ((clmMatrixMulRight H1ᴴ).restrictScalars ℝ).comp (clmConjDiagReal α) :=
      (((clmMatrixMulRight H1ᴴ).restrictScalars ℝ).comp (clmConjDiagReal α)).hasFDerivAt.fderiv
    rw [conjWirtingerDeriv_apply, hBf]
    have hdiag : (2 : ℂ)⁻¹ • ((irsReflectionMatrix α (Pi.single idx 1))ᴴ +
        Complex.I • (irsReflectionMatrix α (Complex.I • Pi.single idx 1))ᴴ) =
        (α : ℂ) • Matrix.single idx idx (1 : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = idx
        · subst hi
          simp only [irsReflectionMatrix_def, Matrix.diagonal_conjTranspose, Matrix.smul_apply,
            Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.star_apply, Pi.smul_apply,
            Pi.single_eq_same, Matrix.single_apply_same, smul_eq_mul, star_mul',
            Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one]
          ring_nf
          rw [Complex.I_sq]
          ring
        · simp [irsReflectionMatrix_def, hi, Ne.symm hi]
      · simp only [irsReflectionMatrix_def, Matrix.diagonal_conjTranspose, Matrix.smul_apply,
          Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, add_zero,
          Matrix.single_apply]
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hij
        · simp
    change (2 : ℂ)⁻¹ • ((irsReflectionMatrix α (Pi.single idx 1))ᴴ * H1ᴴ +
        Complex.I • ((irsReflectionMatrix α (Complex.I • Pi.single idx 1))ᴴ * H1ᴴ)) =
      ((α : ℂ) • Matrix.single idx idx (1 : ℂ)) * H1ᴴ
    rw [← Matrix.smul_mul, ← Matrix.add_mul, ← Matrix.smul_mul, hdiag]
  have hA0 : conjWirtingerDeriv A ϕ (Pi.single idx 1) = 0 := by
    rw [hA_c.conjWirtingerDeriv_eq_zero]; rfl
  have hconst0 : conjWirtingerDeriv (fun _ : n → ℂ ↦ (βd : ℂ) • RBS) ϕ = 0 :=
    (differentiableAt_const (𝕜 := ℂ) _).conjWirtingerDeriv_eq_zero
  rw [hfun_eq, conjWirtingerDeriv_add (differentiableAt_const _) (hAB_diff.const_smul (β2 : ℂ)),
    hconst0, zero_add, conjWirtingerDeriv_const_smul (g := fun ψ ↦ A ψ * B ψ) (β2 : ℂ)]
  simp only [smul_apply, hAB_conj, hA0, Matrix.zero_mul, zero_add, hB_conj]
  change (β2 : ℂ) • ((H1 * irsReflectionMatrix α ϕ * tildeRIRS mCF RIRS) *
      (((α : ℂ) • Matrix.single idx idx (1 : ℂ)) * H1ᴴ)) =
    wirtingerDerivRk α β2 H1 (irsReflectionMatrix α ϕ) mCF RIRS idx
  rw [wirtingerDerivRk_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc]
  congr 1
  push_cast; ring

/-- Genuine conjugate Wirtinger derivative commutes with the diagonal Hadamard projection
$\mathbf{I}_M \circ (\cdot)$. -/
theorem conjWirtingerDeriv_hadamard_one {V m : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype m] [DecidableEq m] {F : V → Matrix m m ℂ} {ϕ : V} (hF : DifferentiableAt ℝ F ϕ)
    (v : V) :
    conjWirtingerDeriv (fun ψ ↦ Matrix.hadamard 1 (F ψ)) ϕ v =
      Matrix.hadamard 1 (conjWirtingerDeriv F ϕ v) :=
  conjWirtingerDeriv_comp_clm clmHadamardOne hF v

/-- Genuine conjugate Wirtinger derivative of the matrix inverse map $\psi \mapsto F(\psi)^{-1}$
(Appendix A): whenever $F$ is real-differentiable at $\phi$ and $F(\phi)$ is
invertible, $\psi \mapsto F(\psi)^{-1}$ is real-differentiable at $\phi$ with
$\frac{\partial F^{-1}}{\partial \phi^*} = -F(\phi)^{-1} \frac{\partial F}{\partial \phi^*}
F(\phi)^{-1}$. -/
theorem conjWirtingerDeriv_matrix_inv {V m : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype m] [DecidableEq m] {F : V → Matrix m m ℂ} {ϕ : V} (hF : DifferentiableAt ℝ F ϕ)
    (hU : IsUnit (F ϕ)) (v : V) :
    DifferentiableAt ℝ (fun ψ ↦ (F ψ)⁻¹) ϕ ∧
      conjWirtingerDeriv (fun ψ ↦ (F ψ)⁻¹) ϕ v =
        -((F ϕ)⁻¹ * conjWirtingerDeriv F ϕ v * (F ϕ)⁻¹) := by
  obtain ⟨u, hu⟩ := hU
  have hring_fderiv : HasFDerivAt (fun ψ ↦ Ring.inverse (F ψ))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix m m ℂ) (↑u⁻¹) (↑u⁻¹)).comp
        (fderiv ℝ F ϕ)) ϕ := by
    have h1 : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix m m ℂ) (↑u⁻¹) (↑u⁻¹)) (F ϕ) := by
      rw [← hu]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
    exact h1.comp ϕ hF.hasFDerivAt
  have hev : (fun ψ ↦ (F ψ)⁻¹) =ᶠ[𝓝 ϕ] (fun ψ ↦ Ring.inverse (F ψ)) := by
    have hopen : IsOpen {A : Matrix m m ℂ | IsUnit A} := by
      have heq : {A : Matrix m m ℂ | IsUnit A} =
          (fun A : Matrix m m ℂ ↦ A.det) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext A; simp [Matrix.isUnit_iff_isUnit_det]
      rw [heq]
      exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)
    have hmem : {A : Matrix m m ℂ | IsUnit A} ∈ 𝓝 (F ϕ) := hopen.mem_nhds ⟨u, hu⟩
    filter_upwards [hF.continuousAt.preimage_mem_nhds hmem] with ψ hψ
    obtain ⟨w, hw⟩ := hψ
    rw [← hw, Ring.inverse_unit w]
    exact Matrix.inv_eq_right_inv (by rw [Units.mul_inv])
  have hinv_fderiv : HasFDerivAt (fun ψ ↦ (F ψ)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix m m ℂ) (↑u⁻¹) (↑u⁻¹)).comp
        (fderiv ℝ F ϕ)) ϕ :=
    hring_fderiv.congr_of_eventuallyEq hev
  have hu_inv : (↑u⁻¹ : Matrix m m ℂ) = (F ϕ)⁻¹ := by
    rw [← hu]; exact (Matrix.inv_eq_right_inv (by rw [Units.mul_inv])).symm
  refine ⟨hinv_fderiv.differentiableAt, ?_⟩
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hinv_fderiv.fderiv, hu_inv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, smul_neg, smul_add, neg_add]

/-- The trace of a product of two Hermitian complex matrices is purely real. -/
private theorem trace_mul_eq_ofReal_re_of_isHermitian {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Genuine conjugate Wirtinger derivative of `deDeltaParam` (Appendix A, Eqs. (28)–(29)): for
real-differentiable Hermitian matrix maps $\mathbf{R}_j(\psi)$ and
$\mathbf{T}^{-1}(\psi)$ with $\mathbf{T}^{-1}(\phi)$ invertible,
$\frac{\partial \delta_j}{\partial \phi^*} =
\frac{1}{M}\mathrm{tr}(\frac{\partial \mathbf{R}_j}{\partial \phi^*}\mathbf{T}) -
\frac{1}{M}\mathrm{tr}(\mathbf{R}_j\mathbf{T}
\frac{\partial \mathbf{T}^{-1}}{\partial \phi^*}\mathbf{T})$. -/
theorem conjWirtingerDeriv_deDeltaParam {V m k : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype m] [DecidableEq m] {R : V → k → Matrix m m ℂ} {Tinv : V → Matrix m m ℂ} {ϕ : V}
    (j : k) (hRj : DifferentiableAt ℝ (fun ψ ↦ R ψ j) ϕ) (hTinv : DifferentiableAt ℝ Tinv ϕ)
    (hU : IsUnit (Tinv ϕ)) (hHerm : ∀ᶠ ψ in 𝓝 ϕ, (R ψ j).IsHermitian ∧ (Tinv ψ).IsHermitian)
    (v : V) :
    conjWirtingerDeriv (fun ψ ↦ (deDeltaParam (R ψ) (Tinv ψ)⁻¹ j : ℂ)) ϕ v =
      (1 / (Fintype.card m : ℂ)) * (conjWirtingerDeriv (fun ψ ↦ R ψ j) ϕ v * (Tinv ϕ)⁻¹).trace -
        (1 / (Fintype.card m : ℂ)) *
          (R ϕ j * (Tinv ϕ)⁻¹ * conjWirtingerDeriv Tinv ϕ v * (Tinv ϕ)⁻¹).trace := by
  obtain ⟨hT_diff, hT_conj⟩ := conjWirtingerDeriv_matrix_inv hTinv hU v
  obtain ⟨hRT_diff, hRT_conj⟩ := conjWirtingerDeriv_matrix_mul_rect hRj hT_diff v
  have hev : (fun ψ ↦ (deDeltaParam (R ψ) (Tinv ψ)⁻¹ j : ℂ)) =ᶠ[𝓝 ϕ]
      ((1 / (Fintype.card m : ℂ)) • fun ψ ↦ clmTrace (R ψ j * (Tinv ψ)⁻¹)) := by
    filter_upwards [hHerm] with ψ ⟨hRψ, hTψ⟩
    rw [deDeltaParam_def]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
    change (1 / (Fintype.card m : ℂ)) * ((R ψ j * (Tinv ψ)⁻¹).trace.re : ℂ) =
      (1 / (Fintype.card m : ℂ)) * (R ψ j * (Tinv ψ)⁻¹).trace
    exact congrArg ((1 / (Fintype.card m : ℂ)) * ·)
      (trace_mul_eq_ofReal_re_of_isHermitian hRψ hTψ.inv).symm
  rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_const_smul, smul_apply,
    conjWirtingerDeriv_comp_clm clmTrace hRT_diff v]
  change (1 / (Fintype.card m : ℂ)) *
      (conjWirtingerDeriv (fun ψ ↦ R ψ j * (Tinv ψ)⁻¹) ϕ v).trace = _
  rw [hRT_conj, hT_conj, Matrix.trace_add, Matrix.mul_neg, Matrix.trace_neg, mul_add, mul_neg,
    sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

/-- Exact real calculus derivative of the deterministic equivalent weighted SINR map
$\delta_k \mapsto \frac{p_k}{\eta_k}\frac{\delta_k}{1 + \kappa_{\mathrm{UE}} p_k \delta_k}$. -/
theorem wirtingerDeriv_deWeightedSINR (κUE pk ηk δk : ℝ) (hdenom : 1 + κUE * pk * δk ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (pk * (x / (1 + κUE * pk * x))) / ηk)
      (pk / (ηk * (1 + κUE * pk * δk) ^ 2)) δk := by
  have hx : HasDerivAt (fun x : ℝ ↦ x) 1 δk := hasDerivAt_id δk
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + κUE * pk * x) (κUE * pk) δk := by
    simpa using (hx.const_mul (κUE * pk)).const_add 1
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 + κUE * pk * x))
      ((1 * (1 + κUE * pk * δk) - δk * (κUE * pk)) / (1 + κUE * pk * δk) ^ 2) δk :=
    hx.div hlin hdenom
  have hmul := (hquot.const_mul pk).div_const ηk
  convert hmul using 1
  rw [← mul_div_assoc, div_div, mul_comm ((1 + κUE * pk * δk) ^ 2) ηk]
  congr 1; ring

/-- Chain rule for `conjWirtingerDeriv` applied to the composition of a real scalar function
$f : \mathbb{R} \to \mathbb{R}$ with a real-valued function $g : V \to \mathbb{R}$. -/
private theorem conjWirtingerDeriv_ofReal_comp_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : ℝ → ℝ} {g : V → ℝ} {ϕ : V} {c : ℝ}
    (hf : HasDerivAt f c (g ϕ)) (hg : DifferentiableAt ℝ g ϕ) (v : V) :
    DifferentiableAt ℝ (fun ψ ↦ (f (g ψ) : ℂ)) ϕ ∧
      conjWirtingerDeriv (fun ψ ↦ (f (g ψ) : ℂ)) ϕ v =
        (c : ℂ) * conjWirtingerDeriv (fun ψ ↦ (g ψ : ℂ)) ϕ v := by
  have hfg : HasFDerivAt (fun ψ ↦ f (g ψ)) (c • fderiv ℝ g ϕ) ϕ :=
    hf.comp_hasFDerivAt ϕ hg.hasFDerivAt
  have hcomp : HasFDerivAt (fun ψ ↦ (f (g ψ) : ℂ))
      (Complex.ofRealCLM.comp (c • fderiv ℝ g ϕ)) ϕ :=
    Complex.ofRealCLM.hasFDerivAt.comp ϕ hfg
  have hgC : HasFDerivAt (fun ψ ↦ (g ψ : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g ϕ)) ϕ :=
    Complex.ofRealCLM.hasFDerivAt.comp ϕ hg.hasFDerivAt
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hcomp.fderiv, hgC.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- Genuine Wirtinger chain rule for Appendix A:
$\frac{\partial \bar{\tau}_j}{\partial \phi^*} =
\frac{p_j}{\eta_j (1 + \kappa_{\mathrm{UE}} p_j \delta_j)^2}
\frac{\partial \delta_j}{\partial \phi^*}$. -/
theorem conjWirtingerDeriv_ofReal_deWeightedSINR {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (κUE pj ηj : ℝ) {δj : V → ℝ} {ϕ : V} (hδj : DifferentiableAt ℝ δj ϕ)
    (hdenom : 1 + κUE * pj * δj ϕ ≠ 0) (v : V) :
    conjWirtingerDeriv (fun ψ ↦ ((pj * (δj ψ / (1 + κUE * pj * δj ψ)) / ηj : ℝ) : ℂ)) ϕ v =
      ((pj / (ηj * (1 + κUE * pj * δj ϕ) ^ 2) : ℝ) : ℂ) *
        conjWirtingerDeriv (fun ψ ↦ (δj ψ : ℂ)) ϕ v :=
  (conjWirtingerDeriv_ofReal_comp_real (wirtingerDeriv_deWeightedSINR κUE pj ηj (δj ϕ) hdenom)
    hδj v).2

/-- Real scalar multiplication preserves Hermitian matrices. -/
private theorem isHermitian_smul_ofReal {m : Type*} (c : ℝ) {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- Diagonal Hadamard projection preserves Hermitian matrices. -/
private theorem isHermitian_hadamard_one {m : Type*} [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : (Matrix.hadamard 1 A).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    have hdiag := congr_fun (congr_fun hA.eq i) i
    simpa [Matrix.hadamard_apply] using hdiag
  · simp [Matrix.hadamard_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

/-- Finite sums of Hermitian matrices are Hermitian. -/
private theorem isHermitian_finset_sum {ι m : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: `HasDerivAt` for $x \mapsto a / (M (1 + b x))$. -/
private theorem hasDerivAt_inv_affine (a b M x : ℝ) (hden : 1 + b * x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ a / (M * (1 + b * y)))
      (-(a * b) / (M * (1 + b * x) ^ 2)) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ 1 + b * y) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add 1
  have hsc := (hx.inv hden).const_mul (a / M)
  have hsc' : HasDerivAt (fun y : ℝ ↦ a / (M * (1 + b * y)))
      ((a / M) * (-b / (1 + b * x) ^ 2)) x := by
    refine hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv, mul_assoc]
  convert hsc' using 1
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Repaired closed-form Wirtinger derivative equation for
$\frac{\partial \bar{\tau}^\star}{\partial \phi_{\mathrm{idx}}^*}$ (Lemma 3,
with denominator $1 + \delta_i$ matching Appendix A and repairing Formalization Notes
items 4 and 5). -/
noncomputable def lemma3RepairedRhs {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] (M : ℕ) (α mCF κUE κBS : ℝ)
    (η β2 p δ : k → ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (RIRS : k → Matrix n n ℂ)
    (R : k → Matrix m m ℂ) (T : Matrix m m ℂ) (ddelta : k → ℂ) (j : k) (idx : n) : ℂ :=
  (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
    ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
      (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
        (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
      ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
        (((p i * β2 i) / ((M : ℝ) * (1 + δ i)) : ℝ) : ℂ) *
          (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) +
  (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) * (((1 + κUE : ℝ) : ℂ) / (M : ℂ))) *
    ∑ i ∈ Finset.univ.erase j,
      (((p i / ((M : ℝ) * (1 + δ i) ^ 2) : ℝ) : ℂ) * (T * R j * T * R i).trace) * ddelta i

/-- Definitional unfolding of `lemma3RepairedRhs`. -/
theorem lemma3RepairedRhs_def {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] (M : ℕ) (α mCF κUE κBS : ℝ)
    (η β2 p δ : k → ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (RIRS : k → Matrix n n ℂ)
    (R : k → Matrix m m ℂ) (T : Matrix m m ℂ) (ddelta : k → ℂ) (j : k) (idx : n) :
    lemma3RepairedRhs M α mCF κUE κBS η β2 p δ H1 Φ RIRS R T ddelta j idx =
      (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
        ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
          (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
            (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
          ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
            (((p i * β2 i) / ((M : ℝ) * (1 + δ i)) : ℝ) : ℂ) *
              (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) +
      (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) * (((1 + κUE : ℝ) : ℂ) / (M : ℂ))) *
        ∑ i ∈ Finset.univ.erase j,
          (((p i / ((M : ℝ) * (1 + δ i) ^ 2) : ℝ) : ℂ) * (T * R j * T * R i).trace) *
            ddelta i := by
  rfl

/-- Scaling-invariant `[Hoydis2013, Thm. 1]` closed-form Wirtinger derivative equation for
$\frac{\partial \bar{\tau}^\star}{\partial \phi_{\mathrm{idx}}^*}$ corresponding to
`deResolventTrueMatrix` (denominator $1 + p_i(1 + \kappa_{\mathrm{UE}})\delta_i$). -/
noncomputable def lemma3TrueDERhs {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] (M : ℕ) (α mCF κUE κBS : ℝ)
    (η β2 p δ : k → ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (RIRS : k → Matrix n n ℂ)
    (R : k → Matrix m m ℂ) (T : Matrix m m ℂ) (ddelta : k → ℂ) (j : k) (idx : n) : ℂ :=
  (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
    ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
      (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
        (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
      ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
        (((p i * β2 i) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) *
          (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) +
  (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) *
      ((((1 + κUE) ^ 2 : ℝ) : ℂ) / (M : ℂ))) *
    ∑ i ∈ Finset.univ.erase j,
      (((p i ^ 2 / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i) ^ 2) : ℝ) : ℂ) *
        (T * R j * T * R i).trace) * ddelta i

/-- Definitional unfolding of `lemma3TrueDERhs`. -/
theorem lemma3TrueDERhs_def {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] (M : ℕ) (α mCF κUE κBS : ℝ)
    (η β2 p δ : k → ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (RIRS : k → Matrix n n ℂ)
    (R : k → Matrix m m ℂ) (T : Matrix m m ℂ) (ddelta : k → ℂ) (j : k) (idx : n) :
    lemma3TrueDERhs M α mCF κUE κBS η β2 p δ H1 Φ RIRS R T ddelta j idx =
      (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
        ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
          (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
            (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
          ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
            (((p i * β2 i) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) *
              (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) +
      (((p j / (η j * (1 + κUE * p j * δ j) ^ 2) : ℝ) : ℂ) *
          ((((1 + κUE) ^ 2 : ℝ) : ℂ) / (M : ℂ))) *
        ∑ i ∈ Finset.univ.erase j,
          (((p i ^ 2 / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i) ^ 2) : ℝ) : ℂ) *
            (T * R j * T * R i).trace) * ddelta i := by
  rfl

/-- Unified Wirtinger derivative calculation for a parameterized inverse resolvent
$\mathbf{T}^{-1}(\psi) = \sum_{i \neq j} \frac{a_i}{M(1 + b_i \delta_i(\psi))}\mathbf{R}_i(\psi)
+ \sum_i \frac{p_i}{M}\kappa_{\mathrm{BS}}(\mathbf{I}_M \circ \mathbf{R}_i(\psi)) +
\sigma^2 \mathbf{I}_M$, shared between `deResolventMatrix` ($b_i = 1$) and
`deResolventTrueMatrix` ($b_i = p_i(1 + \kappa_{\mathrm{UE}})$). -/
private theorem lemma3_conjWirtingerDeriv_parametric {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (α mCF κUE κBS σSq : ℝ) (η βd β2 p b : k → ℝ) (H1 : Matrix m n ℂ)
    (RBS : k → Matrix m m ℂ) (RIRS : k → Matrix n n ℂ) (δ : (n → ℂ) → k → ℝ) (ϕ : n → ℂ)
    (j : k) (idx : n)
    (hδ_diff : ∀ i, DifferentiableAt ℝ (fun ψ ↦ δ ψ i) ϕ)
    (hden_j : 1 + κUE * p j * δ ϕ j ≠ 0)
    (hden_b : ∀ i ∈ Finset.univ.erase j, 1 + b i * δ ϕ i ≠ 0)
    (hRBS : ∀ i, (RBS i).IsHermitian) (hRIRS : ∀ i, (RIRS i).IsHermitian)
    (hU : IsUnit ((∑ i ∈ Finset.univ.erase j,
        (((p i * (1 + κUE)) / ((Fintype.card m : ℝ) * (1 + b i * δ ϕ i)) : ℝ) : ℂ) •
          effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF (RIRS i)) +
      (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) •
          Matrix.hadamard 1
            (effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF (RIRS i))) +
      (σSq : ℂ) • (1 : Matrix m m ℂ)))
    (hfp : ∀ᶠ ψ in 𝓝 ϕ, δ ψ j = deDeltaParam
      (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i))
      ((∑ i ∈ Finset.univ.erase j,
          (((p i * (1 + κUE)) / ((Fintype.card m : ℝ) * (1 + b i * δ ψ i)) : ℝ) : ℂ) •
            effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i)) +
        (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (effectiveCovariance (βd i) (β2 i) (RBS i) H1
              (irsReflectionMatrix α ψ) mCF (RIRS i))) +
        (σSq : ℂ) • (1 : Matrix m m ℂ))⁻¹ j) :
    let R := fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1
      (irsReflectionMatrix α ϕ) mCF (RIRS i)
    let T := ((∑ i ∈ Finset.univ.erase j,
        (((p i * (1 + κUE)) / ((Fintype.card m : ℝ) * (1 + b i * δ ϕ i)) : ℝ) : ℂ) • R i) +
      (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)) +
      (σSq : ℂ) • (1 : Matrix m m ℂ))⁻¹
    let Φ := irsReflectionMatrix α ϕ
    let ddelta := fun i ↦ conjWirtingerDeriv (fun ψ ↦ (δ ψ i : ℂ)) ϕ (Pi.single idx 1)
    let M : ℕ := Fintype.card m
    conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) j : ℂ)) ϕ (Pi.single idx 1) =
      (((p j / (η j * (1 + κUE * p j * δ ϕ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
        ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
          (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
            (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
          ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
            (((p i * β2 i) / ((M : ℝ) * (1 + b i * δ ϕ i)) : ℝ) : ℂ) *
              (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) +
      (((p j / (η j * (1 + κUE * p j * δ ϕ j) ^ 2) : ℝ) : ℂ) * (((1 + κUE : ℝ) : ℂ) / (M : ℂ))) *
        ∑ i ∈ Finset.univ.erase j,
          ((((p i * b i) / ((M : ℝ) * (1 + b i * δ ϕ i) ^ 2) : ℝ) : ℂ) *
            (T * R j * T * R i).trace) * ddelta i := by
  dsimp only
  let Rfun : (n → ℂ) → k → Matrix m m ℂ := fun ψ i ↦
    effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i)
  let M : ℕ := Fintype.card m
  let c1 : k → (n → ℂ) → ℂ := fun i ψ ↦
    (((p i * (1 + κUE)) / ((M : ℝ) * (1 + b i * δ ψ i)) : ℝ) : ℂ)
  let term1 : k → (n → ℂ) → Matrix m m ℂ := fun i ψ ↦ c1 i ψ • Rfun ψ i
  let term2 : k → (n → ℂ) → Matrix m m ℂ := fun i ψ ↦
    (((p i / (M : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (Rfun ψ i)
  let Tinv : (n → ℂ) → Matrix m m ℂ := fun ψ ↦
    (∑ i ∈ Finset.univ.erase j, term1 i ψ) + (∑ i : k, term2 i ψ) +
      (σSq : ℂ) • (1 : Matrix m m ℂ)
  let T : Matrix m m ℂ := (Tinv ϕ)⁻¹
  let Φ : Matrix n n ℂ := irsReflectionMatrix α ϕ
  let ddelta : k → ℂ := fun i ↦ conjWirtingerDeriv (fun ψ ↦ (δ ψ i : ℂ)) ϕ (Pi.single idx 1)
  have hR_info : ∀ i, DifferentiableAt ℝ (fun ψ ↦ Rfun ψ i) ϕ ∧
      conjWirtingerDeriv (fun ψ ↦ Rfun ψ i) ϕ (Pi.single idx 1) =
        wirtingerDerivRk α (β2 i) H1 Φ mCF (RIRS i) idx :=
    fun i ↦ conjWirtingerDeriv_effectiveCovariance α (βd i) (β2 i) mCF (RBS i) H1 (RIRS i) ϕ idx
  have hc1_info : ∀ i ∈ Finset.univ.erase j, DifferentiableAt ℝ (c1 i) ϕ ∧
      conjWirtingerDeriv (c1 i) ϕ (Pi.single idx 1) =
        ((-(p i * (1 + κUE) * b i) / ((M : ℝ) * (1 + b i * δ ϕ i) ^ 2) : ℝ) : ℂ) * ddelta i := by
    intro i hi
    exact conjWirtingerDeriv_ofReal_comp_real (V := n → ℂ) (g := fun ψ ↦ δ ψ i)
      (hasDerivAt_inv_affine (p i * (1 + κUE)) (b i) (M : ℝ) (δ ϕ i) (hden_b i hi))
      (hδ_diff i) (Pi.single idx 1)
  have ht1_diff : ∀ i ∈ Finset.univ.erase j, DifferentiableAt ℝ (term1 i) ϕ := fun i hi ↦
    (hc1_info i hi).1.smul (hR_info i).1
  have ht2_diff : ∀ i : k, DifferentiableAt ℝ (term2 i) ϕ := fun i ↦ by
    have hH : DifferentiableAt ℝ (fun ψ ↦ Matrix.hadamard 1 (Rfun ψ i)) ϕ := by
      have hcomp := (clmHadamardOne.restrictScalars ℝ).differentiableAt.comp ϕ (hR_info i).1
      exact hcomp
    exact hH.const_smul (((p i / (M : ℝ)) * κBS : ℝ) : ℂ)
  have hS1_diff : DifferentiableAt ℝ (fun ψ ↦ ∑ i ∈ Finset.univ.erase j, term1 i ψ) ϕ :=
    DifferentiableAt.fun_sum ht1_diff
  have hS2_diff : DifferentiableAt ℝ (fun ψ ↦ ∑ i : k, term2 i ψ) ϕ :=
    DifferentiableAt.fun_sum fun i _ ↦ ht2_diff i
  have hTinv_diff : DifferentiableAt ℝ Tinv ϕ :=
    (hS1_diff.add hS2_diff).add (differentiableAt_const _)
  have hTinv_conj : conjWirtingerDeriv Tinv ϕ (Pi.single idx 1) =
      (∑ i ∈ Finset.univ.erase j,
        (c1 i ϕ • wirtingerDerivRk α (β2 i) H1 Φ mCF (RIRS i) idx +
          (((-(p i * (1 + κUE) * b i) / ((M : ℝ) * (1 + b i * δ ϕ i) ^ 2) : ℝ) : ℂ) *
            ddelta i) • Rfun ϕ i)) +
      ∑ i : k, (((p i / (M : ℝ)) * κBS : ℝ) : ℂ) •
        Matrix.hadamard 1 (wirtingerDerivRk α (β2 i) H1 Φ mCF (RIRS i) idx) := by
    have hTinv_eq : Tinv =
        ((fun ψ ↦ ∑ i ∈ Finset.univ.erase j, term1 i ψ) + (fun ψ ↦ ∑ i : k, term2 i ψ)) +
          fun _ ↦ (σSq : ℂ) • (1 : Matrix m m ℂ) := rfl
    have hc0 : conjWirtingerDeriv (fun _ : n → ℂ ↦ (σSq : ℂ) • (1 : Matrix m m ℂ)) ϕ = 0 :=
      (differentiableAt_const (𝕜 := ℂ) _).conjWirtingerDeriv_eq_zero
    rw [hTinv_eq, conjWirtingerDeriv_add (hS1_diff.add hS2_diff) (differentiableAt_const _), hc0,
      add_zero, conjWirtingerDeriv_add hS1_diff hS2_diff, add_apply,
      conjWirtingerDeriv_fun_sum ht1_diff, conjWirtingerDeriv_fun_sum fun i _ ↦ ht2_diff i,
      sum_apply, sum_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [conjWirtingerDeriv_smul_apply (hc1_info i hi).1 (hR_info i).1, (hR_info i).2,
        (hc1_info i hi).2]
    · have h2eq : term2 i = (((p i / (M : ℝ)) * κBS : ℝ) : ℂ) •
          fun ψ ↦ Matrix.hadamard 1 (Rfun ψ i) := rfl
      rw [h2eq, conjWirtingerDeriv_const_smul, smul_apply,
        conjWirtingerDeriv_hadamard_one (hR_info i).1, (hR_info i).2]
  have hHerm : ∀ᶠ ψ in 𝓝 ϕ, (Rfun ψ j).IsHermitian ∧ (Tinv ψ).IsHermitian := by
    refine Filter.Eventually.of_forall fun ψ ↦ ?_
    have hRψ : ∀ i, (Rfun ψ i).IsHermitian := fun i ↦
      effectiveCovariance_isHermitian (βd i) (β2 i) (hRBS i) H1 (irsReflectionMatrix α ψ) mCF
        (hRIRS i)
    refine ⟨hRψ j, ?_⟩
    have h1 : (∑ i ∈ Finset.univ.erase j, term1 i ψ).IsHermitian :=
      isHermitian_finset_sum _ _ fun i _ ↦ isHermitian_smul_ofReal _ (hRψ i)
    have h2 : (∑ i : k, term2 i ψ).IsHermitian :=
      isHermitian_finset_sum _ _ fun i _ ↦
        isHermitian_smul_ofReal _ (isHermitian_hadamard_one (hRψ i))
    exact (h1.add h2).add (isHermitian_smul_ofReal σSq Matrix.isHermitian_one)
  have hδj_conj : ddelta j =
      (1 / (M : ℂ)) * (wirtingerDerivRk α (β2 j) H1 Φ mCF (RIRS j) idx * T).trace -
        (1 / (M : ℂ)) * (Rfun ϕ j * T * conjWirtingerDeriv Tinv ϕ (Pi.single idx 1) * T).trace := by
    have hevC : (fun ψ ↦ (δ ψ j : ℂ)) =ᶠ[𝓝 ϕ]
        (fun ψ ↦ (deDeltaParam (Rfun ψ) (Tinv ψ)⁻¹ j : ℂ)) := by
      filter_upwards [hfp] with ψ hψ; rw [hψ]
    dsimp only [ddelta]
    rw [hevC.conjWirtingerDeriv_eq,
      conjWirtingerDeriv_deDeltaParam j (hR_info j).1 hTinv_diff hU hHerm, (hR_info j).2]
  have hw_eq : conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) j : ℂ)) ϕ
      (Pi.single idx 1) =
      ((p j / (η j * (1 + κUE * p j * δ ϕ j) ^ 2) : ℝ) : ℂ) * ddelta j := by
    have hfun : (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) j : ℂ)) =
        fun ψ ↦ ((p j * (δ ψ j / (1 + κUE * p j * δ ψ j)) / η j : ℝ) : ℂ) := by
      funext ψ; rw [deWeightedSINR_def, deSINR_def]
    rw [hfun]
    exact conjWirtingerDeriv_ofReal_deWeightedSINR κUE (p j) (η j) (hδ_diff j) hden_j
      (Pi.single idx 1)
  have htr1 : (wirtingerDerivRk α (β2 j) H1 Φ mCF (RIRS j) idx * T).trace =
      ((α * β2 j : ℝ) : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx := by
    rw [Matrix.trace_mul_comm, trace_mul_wirtingerDerivRk]
  have htr_big : (Rfun ϕ j * T * conjWirtingerDeriv Tinv ϕ (Pi.single idx 1) * T).trace =
      ((α : ℂ) * ((1 + κUE : ℝ) : ℂ) *
          ∑ i ∈ Finset.univ.erase j,
            (((p i * β2 i) / ((M : ℝ) * (1 + b i * δ ϕ i)) : ℝ) : ℂ) *
              (H1ᴴ * (T * Rfun ϕ j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
        ((1 + κUE : ℝ) : ℂ) *
          ∑ i ∈ Finset.univ.erase j,
            ((((p i * b i) / ((M : ℝ) * (1 + b i * δ ϕ i) ^ 2) : ℝ) : ℂ) *
              (T * Rfun ϕ j * T * Rfun ϕ i).trace) * ddelta i) +
      (α : ℂ) * (κBS : ℂ) *
        ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
          (H1ᴴ * Matrix.hadamard 1 (T * Rfun ϕ j * T) * H1 * Φ *
            tildeRIRS mCF (RIRS i)) idx idx := by
    rw [hTinv_conj, Matrix.trace_mul_comm _ T, ← Matrix.mul_assoc T (Rfun ϕ j * T),
      ← Matrix.mul_assoc T (Rfun ϕ j) T, Matrix.mul_add, Matrix.trace_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_wirtingerDerivRk]
      simp only [c1]
      push_cast
      simp only [div_eq_mul_inv]
      ring
    · rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_mul_hadamard_one_wirtingerDerivRk]
      push_cast
      ring
  change conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) j : ℂ)) ϕ (Pi.single idx 1) =
    (((p j / (η j * (1 + κUE * p j * δ ϕ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
      ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
        (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
          (H1ᴴ * Matrix.hadamard 1 (T * Rfun ϕ j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
        ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
          (((p i * β2 i) / ((M : ℝ) * (1 + b i * δ ϕ i)) : ℝ) : ℂ) *
            (H1ᴴ * (T * Rfun ϕ j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) +
    (((p j / (η j * (1 + κUE * p j * δ ϕ j) ^ 2) : ℝ) : ℂ) * (((1 + κUE : ℝ) : ℂ) / (M : ℂ))) *
      ∑ i ∈ Finset.univ.erase j,
        ((((p i * b i) / ((M : ℝ) * (1 + b i * δ ϕ i) ^ 2) : ℝ) : ℂ) *
          (T * Rfun ϕ j * T * Rfun ϕ i).trace) * ddelta i
  rw [hw_eq, hδj_conj, htr1, htr_big]
  push_cast
  ring

/-- **Lemma 3 (Repaired, Eq. (25))** via genuine
`TauCeti.conjWirtingerDeriv` calculus for the paper's DE resolvent `deResolventMatrix`
(denominator $1 + \delta_i$, repairing Formalization Notes items 4 and 5). -/
theorem lemma3_conjWirtingerDeriv_tauStar_eq {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (α mCF κUE κBS σSq : ℝ) (η βd β2 p : k → ℝ) (H1 : Matrix m n ℂ)
    (RBS : k → Matrix m m ℂ) (RIRS : k → Matrix n n ℂ) (δ : (n → ℂ) → k → ℝ) (ϕ : n → ℂ)
    (j : k) (idx : n)
    (hδ_diff : ∀ i, DifferentiableAt ℝ (fun ψ ↦ δ ψ i) ϕ)
    (hδ_nonneg : ∀ i, 0 ≤ δ ϕ i) (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    (hp : ∀ i, 0 ≤ p i) (hβd : ∀ i, 0 ≤ βd i) (hβ2 : ∀ i, 0 ≤ β2 i) (hm : mCF ^ 2 ≤ 1)
    (hRBS : ∀ i, (RBS i).PosSemidef) (hRIRS : ∀ i, (RIRS i).PosSemidef)
    (hfp : ∀ᶠ ψ in 𝓝 ϕ, δ ψ j = deDeltaParam
      (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i))
      (deResolventMatrix κUE κBS σSq p (δ ψ)
        (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF
          (RIRS i)) j) j) :
    conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) j : ℂ)) ϕ (Pi.single idx 1) =
      lemma3RepairedRhs (Fintype.card m) α mCF κUE κBS η β2 p (δ ϕ) H1
        (irsReflectionMatrix α ϕ) RIRS
        (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF
          (RIRS i))
        (deResolventMatrix κUE κBS σSq p (δ ϕ)
          (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF
            (RIRS i)) j)
        (fun i ↦ conjWirtingerDeriv (fun ψ ↦ (δ ψ i : ℂ)) ϕ (Pi.single idx 1)) j idx := by
  have hR_psd : ∀ i, (effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ)
      mCF (RIRS i)).PosSemidef := fun i ↦
    effectiveCovariance_posSemidef (hβd i) (hβ2 i) (hRBS i) H1 _ hm (hRIRS i)
  have hU : IsUnit (deResolventInvMatrix κUE κBS σSq p (δ ϕ)
      (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF
        (RIRS i)) j) :=
    (deResolventInvMatrix_posDef hκUE hκBS hσ hp hδ_nonneg hR_psd j).isUnit
  have hden_j : 1 + κUE * p j * δ ϕ j ≠ 0 := by
    have := hp j; have := hδ_nonneg j; positivity
  have hmain := lemma3_conjWirtingerDeriv_parametric α mCF κUE κBS σSq η βd β2 p (fun _ ↦ 1) H1
    RBS RIRS δ ϕ j idx hδ_diff hden_j (fun i _ ↦ by linarith [hδ_nonneg i])
    (fun i ↦ (hRBS i).isHermitian) (fun i ↦ (hRIRS i).isHermitian)
    (by simpa [deResolventInvMatrix_def, one_mul] using hU)
    (by filter_upwards [hfp] with ψ hψ; simpa [deResolventMatrix_def, deResolventInvMatrix_def,
      one_mul] using hψ)
  rw [hmain, lemma3RepairedRhs_def]
  simp only [deResolventMatrix_def, deResolventInvMatrix_def, one_mul, mul_one]

/-- **Lemma 3 (Scaling-invariant `[Hoydis2013, Thm. 1]` variant)** via genuine
`TauCeti.conjWirtingerDeriv` calculus for `deResolventTrueMatrix` (denominator
$1 + p_i(1 + \kappa_{\mathrm{UE}})\delta_i$). -/
theorem lemma3_conjWirtingerDeriv_tauStar_trueDE_eq {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (α mCF κUE κBS σSq : ℝ) (η βd β2 p : k → ℝ) (H1 : Matrix m n ℂ)
    (RBS : k → Matrix m m ℂ) (RIRS : k → Matrix n n ℂ) (δ : (n → ℂ) → k → ℝ) (ϕ : n → ℂ)
    (j : k) (idx : n)
    (hδ_diff : ∀ i, DifferentiableAt ℝ (fun ψ ↦ δ ψ i) ϕ)
    (hδ_nonneg : ∀ i, 0 ≤ δ ϕ i) (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    (hp : ∀ i, 0 ≤ p i) (hβd : ∀ i, 0 ≤ βd i) (hβ2 : ∀ i, 0 ≤ β2 i) (hm : mCF ^ 2 ≤ 1)
    (hRBS : ∀ i, (RBS i).PosSemidef) (hRIRS : ∀ i, (RIRS i).PosSemidef)
    (hfp : ∀ᶠ ψ in 𝓝 ϕ, δ ψ j = deDeltaParam
      (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i))
      (deResolventTrueMatrix κUE κBS σSq p (δ ψ)
        (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF
          (RIRS i)) j) j) :
    conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) j : ℂ)) ϕ (Pi.single idx 1) =
      lemma3TrueDERhs (Fintype.card m) α mCF κUE κBS η β2 p (δ ϕ) H1
        (irsReflectionMatrix α ϕ) RIRS
        (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF
          (RIRS i))
        (deResolventTrueMatrix κUE κBS σSq p (δ ϕ)
          (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF
            (RIRS i)) j)
        (fun i ↦ conjWirtingerDeriv (fun ψ ↦ (δ ψ i : ℂ)) ϕ (Pi.single idx 1)) j idx := by
  have hR_psd : ∀ i, (effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ)
      mCF (RIRS i)).PosSemidef := fun i ↦
    effectiveCovariance_posSemidef (hβd i) (hβ2 i) (hRBS i) H1 _ hm (hRIRS i)
  have hU : IsUnit (deResolventTrueInvMatrix κUE κBS σSq p (δ ϕ)
      (fun i ↦ effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF
        (RIRS i)) j) :=
    (deResolventTrueInvMatrix_posDef hκUE hκBS hσ hp hδ_nonneg hR_psd j).isUnit
  have hden_j : 1 + κUE * p j * δ ϕ j ≠ 0 := by
    have := hp j; have := hδ_nonneg j; positivity
  have hden_b : ∀ i ∈ Finset.univ.erase j, 1 + p i * (1 + κUE) * δ ϕ i ≠ 0 := fun i _ ↦ by
    have := hp i; have := hδ_nonneg i; positivity
  have hmain := lemma3_conjWirtingerDeriv_parametric α mCF κUE κBS σSq η βd β2 p
    (fun i ↦ p i * (1 + κUE)) H1 RBS RIRS δ ϕ j idx hδ_diff hden_j hden_b
    (fun i ↦ (hRBS i).isHermitian) (fun i ↦ (hRIRS i).isHermitian)
    (by simpa [deResolventTrueInvMatrix_def] using hU)
    (by filter_upwards [hfp] with ψ hψ
        simpa [deResolventTrueMatrix_def, deResolventTrueInvMatrix_def] using hψ)
  rw [hmain, lemma3TrueDERhs_def]
  simp only [deResolventTrueMatrix_def, deResolventTrueInvMatrix_def]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- Unit-power specialization ($p_k = 1$) of the quotient derivative factor, matching the
expression printed in Appendix A. -/
theorem wirtingerDeriv_deWeightedSINR_unit_power (κUE pk ηk δk : ℝ) (hpk : pk = 1) :
    pk / (ηk * (1 + κUE * pk * δk) ^ 2) = pk / (ηk * (1 + κUE * δk) ^ 2) := by
  rw [hpk, mul_one]

/-- **Source discrepancy 4 counterexample (Appendix A):** omitted $p_k$ factor in
$(1 + \kappa_{\mathrm{UE}} p_k \delta_k)^2$. For $p_k = 2, \eta_k = 1, \kappa_{\mathrm{UE}} = 1,
\delta_k = 1$, the exact derivative is $2/9$, whereas the printed formula gives $1/2 \neq 2/9$. -/
theorem errata_appendixA_eq20_missing_pk_in_denom_counterexample :
    let pk : ℝ := 2
    let ηk : ℝ := 1
    let κUE : ℝ := 1
    let δk : ℝ := 1
    0 < pk ∧ 0 < ηk ∧ 0 < κUE ∧ 0 < δk ∧
      HasDerivAt (fun x : ℝ ↦ (pk * (x / (1 + κUE * pk * x))) / ηk) (2 / 9 : ℝ) δk ∧
      pk / (ηk * (1 + κUE * pk * δk) ^ 2) = (2 / 9 : ℝ) ∧
      pk / (ηk * (1 + κUE * δk) ^ 2) = (1 / 2 : ℝ) ∧
      pk / (ηk * (1 + κUE * pk * δk) ^ 2) ≠ pk / (ηk * (1 + κUE * δk) ^ 2) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num⟩
  have h := wirtingerDeriv_deWeightedSINR 1 2 1 1 (by norm_num)
  convert h using 1; norm_num

/-- Literal right-hand side printed in Lemma 3, with $(1 + \kappa_{\mathrm{UE}}
\delta_j)^2$ in the prefactor, a minus sign before the final sum, omitted outer prefactor on the
final sum, and extra factor $\beta_{2,i}$ inside the final sum. -/
noncomputable def lemma3LiteralEq19Rhs {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] (M : ℕ) (α mCF κUE κBS : ℝ)
    (η β2 p δ : k → ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (RIRS : k → Matrix n n ℂ)
    (R : k → Matrix m m ℂ) (T : Matrix m m ℂ) (ddelta : k → ℂ) (j : k) (idx : n) : ℂ :=
  (((p j / (η j * (1 + κUE * δ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
    ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
      (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
        (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
      ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
        (((p i * β2 i) / ((M : ℝ) * (1 + δ i)) : ℝ) : ℂ) *
          (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) -
  ((1 + κUE : ℝ) : ℂ) *
    ∑ i ∈ Finset.univ.erase j,
      ((((p i * β2 i) / ((M : ℝ) * (1 + δ i) ^ 2) : ℝ) : ℂ) * (T * R j * T * R i).trace) *
        ddelta i

/-- Definitional unfolding of `lemma3LiteralEq19Rhs`. -/
theorem lemma3LiteralEq19Rhs_def {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] (M : ℕ) (α mCF κUE κBS : ℝ)
    (η β2 p δ : k → ℝ) (H1 : Matrix m n ℂ) (Φ : Matrix n n ℂ) (RIRS : k → Matrix n n ℂ)
    (R : k → Matrix m m ℂ) (T : Matrix m m ℂ) (ddelta : k → ℂ) (j : k) (idx : n) :
    lemma3LiteralEq19Rhs M α mCF κUE κBS η β2 p δ H1 Φ RIRS R T ddelta j idx =
      (((p j / (η j * (1 + κUE * δ j) ^ 2) : ℝ) : ℂ) * ((α : ℂ) / (M : ℂ))) *
        ((β2 j : ℂ) * (H1ᴴ * T * H1 * Φ * tildeRIRS mCF (RIRS j)) idx idx -
          (κBS : ℂ) * ∑ i : k, (((p i * β2 i) / (M : ℝ) : ℝ) : ℂ) *
            (H1ᴴ * Matrix.hadamard 1 (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx -
          ((1 + κUE : ℝ) : ℂ) * ∑ i ∈ Finset.univ.erase j,
            (((p i * β2 i) / ((M : ℝ) * (1 + δ i)) : ℝ) : ℂ) *
              (H1ᴴ * (T * R j * T) * H1 * Φ * tildeRIRS mCF (RIRS i)) idx idx) -
      ((1 + κUE : ℝ) : ℂ) *
        ∑ i ∈ Finset.univ.erase j,
          ((((p i * β2 i) / ((M : ℝ) * (1 + δ i) ^ 2) : ℝ) : ℂ) * (T * R j * T * R i).trace) *
            ddelta i := by
  rfl

/-- **Source discrepancy 5 counterexample (Lemma 3):** on a fully consistent
$M = 2, N = 2, K = 2$ system with $\beta_{\mathrm{d}} = (1, 1)$, $\beta_2 = (2, 2)$,
$\sigma^2 = 9/4$, $p = (1, 1)$ (isolating discrepancy 5 from discrepancy 4), $\eta = (1, 1)$,
$\kappa_{\mathrm{UE}} = \kappa_{\mathrm{BS}} = 0$, $\alpha = 1$, $m_{\mathrm{CF}} = 1$,
$\mathbf{H}_1 = \mathbf{R}_{\mathrm{BS},i} = \mathbf{R}_{\mathrm{IRS},i} = \mathbf{I}_2$,
$\boldsymbol{\phi} = (1, 1)$, the implicit function theorem produces a genuine smooth local
fixed-point solution $\boldsymbol{\delta}(\boldsymbol{\psi})$ with
$\boldsymbol{\delta}(\boldsymbol{\phi}) = (1, 1)$ and exact conjugate Wirtinger derivative
$\frac{\partial \bar{\tau}_0}{\partial \phi_0^*} = \frac{\partial \delta_0}{\partial \phi_0^*} =
2/7$. The repaired formula `lemma3RepairedRhs` evaluates to $2/7$ (matching the true derivative),
whereas the literal formula `lemma3LiteralEq19Rhs` evaluates to $3/28 \neq 2/7$. -/
theorem errata_lemma3_eq19_last_term_counterexample :
    let α : ℝ := 1
    let mCF : ℝ := 1
    let κUE : ℝ := 0
    let κBS : ℝ := 0
    let σSq : ℝ := 9 / 4
    let η : Fin 2 → ℝ := fun _ ↦ 1
    let βd : Fin 2 → ℝ := fun _ ↦ 1
    let β2 : Fin 2 → ℝ := fun _ ↦ 2
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let H1 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let ϕ : Fin 2 → ℂ := fun _ ↦ 1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := irsReflectionMatrix α ϕ
    let RBS : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let RIRS : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let R : (Fin 2 → ℂ) → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ψ i ↦
        effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i)
    (∀ i : Fin 2, (RBS i).PosDef ∧ (RBS i).trace = (Fintype.card (Fin 2) : ℂ)) ∧
      (∀ i : Fin 2, (RIRS i).PosDef ∧ (RIRS i).trace = (Fintype.card (Fin 2) : ℂ)) ∧
      IsUnitModulusPhase ϕ ∧
      ∃ δ : (Fin 2 → ℂ) → Fin 2 → ℝ,
        let T : Matrix (Fin 2) (Fin 2) ℂ := deResolventMatrix κUE κBS σSq p (δ ϕ) (R ϕ) 0
        let ddelta : Fin 2 → ℂ :=
          fun i ↦ conjWirtingerDeriv (fun ψ ↦ (δ ψ i : ℂ)) ϕ (Pi.single 0 1)
        (∀ i : Fin 2, δ ϕ i = 1) ∧
          (∀ i : Fin 2, DifferentiableAt ℝ (fun ψ ↦ δ ψ i) ϕ) ∧
          (∀ᶠ ψ in 𝓝 ϕ, ∀ j i : Fin 2,
            deDeltaParam (R ψ) (deResolventMatrix κUE κBS σSq p (δ ψ) (R ψ) j) i = δ ψ i) ∧
          conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) 0 : ℂ)) ϕ (Pi.single 0 1) =
            (2 / 7 : ℂ) ∧
          lemma3RepairedRhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 =
            (2 / 7 : ℂ) ∧
          lemma3LiteralEq19Rhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 =
            (3 / 28 : ℂ) ∧
          conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) 0 : ℂ)) ϕ (Pi.single 0 1) =
            lemma3RepairedRhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 ∧
          conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) 0 : ℂ)) ϕ (Pi.single 0 1) ≠
            lemma3LiteralEq19Rhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 := by
  intro α mCF κUE κBS σSq η βd β2 p H1 ϕ Φ RBS RIRS R
  let r : (Fin 2 → ℂ) → Fin 2 → ℝ := fun ψ a ↦ 1 + 2 * ((ψ a).re ^ 2 + (ψ a).im ^ 2)
  let g : ℝ → ℝ → ℝ := fun x d ↦ 4 * x * (1 + d) / (2 * x + 9 * (1 + d))
  let F : (Fin 2 → ℂ) × ℝ → ℝ := fun q ↦ q.2 - (1 / 2) * (g (r q.1 0) q.2 + g (r q.1 1) q.2)
  have hF0 : F (ϕ, 1) = 0 := by norm_num [F, g, r, ϕ]
  have hr_cd : ∀ a : Fin 2, ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ r q.1 a) (ϕ, 1) := by
    intro a
    have hre : ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ (q.1 a).re) (ϕ, 1) :=
      (Complex.reCLM.comp (((ContinuousLinearMap.proj (R := ℂ) a).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℂ) ℝ))).contDiff.contDiffAt
    have him : ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ (q.1 a).im) (ϕ, 1) :=
      (Complex.imCLM.comp (((ContinuousLinearMap.proj (R := ℂ) a).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℂ) ℝ))).contDiff.contDiffAt
    exact contDiffAt_const.add (contDiffAt_const.mul ((hre.pow 2).add (him.pow 2)))
  have hg_cd : ∀ a : Fin 2,
      ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ g (r q.1 a) q.2) (ϕ, 1) := fun a ↦ by
    have h1 : ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ 1 + q.2) (ϕ, 1) :=
      contDiffAt_const.add contDiffAt_snd
    have hnum : ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ 4 * r q.1 a * (1 + q.2)) (ϕ, 1) :=
      (contDiffAt_const.mul (hr_cd a)).mul h1
    have hden : ContDiffAt ℝ 1 (fun q : (Fin 2 → ℂ) × ℝ ↦ 2 * r q.1 a + 9 * (1 + q.2)) (ϕ, 1) :=
      (contDiffAt_const.mul (hr_cd a)).add (contDiffAt_const.mul h1)
    exact hnum.div hden (by norm_num [r, ϕ])
  have hF_cd : ContDiffAt ℝ 1 F (ϕ, 1) :=
    contDiffAt_snd.sub (contDiffAt_const.mul ((hg_cd 0).add (hg_cd 1)))
  have hslice_deriv : HasDerivAt (fun d : ℝ ↦ F (ϕ, d)) (7 / 8 : ℝ) 1 := by
    have h1 : HasDerivAt (fun d : ℝ ↦ 1 + d) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_add (1 : ℝ)
    have hnum : HasDerivAt (fun d : ℝ ↦ 12 * (1 + d)) 12 1 := by
      simpa using h1.const_mul (12 : ℝ)
    have hden : HasDerivAt (fun d : ℝ ↦ 6 + 9 * (1 + d)) 9 1 := by
      simpa using (h1.const_mul (9 : ℝ)).const_add (6 : ℝ)
    have hsub := (hasDerivAt_id (1 : ℝ)).sub (hnum.div hden (by norm_num))
    have hsub' : HasDerivAt (fun d : ℝ ↦ F (ϕ, d))
        (1 - (12 * (6 + 9 * (1 + 1)) - 12 * (1 + 1) * 9) / (6 + 9 * (1 + 1)) ^ 2) 1 := by
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun d ↦ ?_)
      dsimp only [F, g, r, ϕ, Pi.sub_apply, Pi.div_apply, id_eq]
      norm_num
      ring
    convert hsub' using 1
    norm_num
  have hF_diff : DifferentiableAt ℝ F (ϕ, 1) := hF_cd.differentiableAt one_ne_zero
  have hslice_fderiv : HasFDerivAt (fun d : ℝ ↦ F (ϕ, d))
      (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ) 1 :=
    hF_diff.hasFDerivAt.comp (1 : ℝ)
      ((hasFDerivAt_const ϕ (1 : ℝ)).prodMk (hasFDerivAt_id (1 : ℝ)))
  have hderiv1 : (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ) 1 = 7 / 8 := by
    have hu := hslice_fderiv.unique hslice_deriv.hasFDerivAt
    have h1 := DFunLike.congr_fun hu (1 : ℝ)
    simpa using h1
  have hinv : (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (8 / 7 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one]
      have hmul : (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ) (8 / 7 : ℝ) =
          (8 / 7 : ℝ) * (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ) 1 := by
        simpa [smul_eq_mul] using
          map_smul (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ) (8 / 7 : ℝ) 1
      change (fderiv ℝ F (ϕ, 1) ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℂ) ℝ) (8 / 7 : ℝ) = 1
      rw [hmul, hderiv1]; norm_num
    · ext
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, hderiv1]
      norm_num
  let dFun : (Fin 2 → ℂ) → ℝ := hF_cd.implicitFunction one_ne_zero hinv
  let δ : (Fin 2 → ℂ) → Fin 2 → ℝ := fun ψ _ ↦ dFun ψ
  have hdFun_at : dFun ϕ = 1 := hF_cd.implicitFunction_apply_self one_ne_zero hinv
  have hdFun_diff : DifferentiableAt ℝ dFun ϕ :=
    (hF_cd.contDiffAt_implicitFunction one_ne_zero hinv).differentiableAt one_ne_zero
  have hdFun_ev : ∀ᶠ ψ in 𝓝 ϕ, F (ψ, dFun ψ) = 0 := by
    filter_upwards [hF_cd.eventually_apply_implicitFunction one_ne_zero hinv] with ψ hψ
    rw [hψ, hF0]
  have hdFun_pos : ∀ᶠ ψ in 𝓝 ϕ, 0 < dFun ψ :=
    hdFun_diff.continuousAt.eventually (lt_mem_nhds (by rw [hdFun_at]; norm_num))
  have htilde : ∀ i : Fin 2, tildeRIRS mCF (RIRS i) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun i ↦ by
    rw [tildeRIRS_def]; simp [mCF, RIRS]
  have hR_diag : ∀ ψ (i : Fin 2), R ψ i = Matrix.diagonal (fun a : Fin 2 ↦ (r ψ a : ℂ)) := by
    intro ψ i
    have hΦψ : irsReflectionMatrix α ψ = Matrix.diagonal ψ := by
      rw [irsReflectionMatrix_def]; simp [α]
    change effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i) = _
    rw [effectiveCovariance_def, hΦψ, htilde i]
    simp only [βd, β2, RBS, H1, Complex.ofReal_one, one_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, smul_eq_mul, r]
      have hmul : ψ a * (starRingEnd ℂ) (ψ a) = (((ψ a).re ^ 2 + (ψ a).im ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
      rw [hmul]; push_cast; ring
    · simp [h]
  have hfp_ev : ∀ᶠ ψ in 𝓝 ϕ, ∀ j i : Fin 2,
      deDeltaParam (R ψ) (deResolventMatrix κUE κBS σSq p (δ ψ) (R ψ) j) i = δ ψ i := by
    filter_upwards [hdFun_ev, hdFun_pos] with ψ hFψ hdpos j i
    have hr_pos : ∀ a : Fin 2, 0 < r ψ a := fun a ↦ by dsimp only [r]; positivity
    have hden_pos : ∀ a : Fin 2, 0 < r ψ a / (2 * (1 + dFun ψ)) + 9 / 4 := fun a ↦ by
      have := hr_pos a; positivity
    have hTinv_diag : deResolventInvMatrix κUE κBS σSq p (δ ψ) (R ψ) j =
        Matrix.diagonal (fun a : Fin 2 ↦ ((r ψ a / (2 * (1 + dFun ψ)) + 9 / 4 : ℝ) : ℂ)) := by
      have herase_j : ∃ j' : Fin 2, Finset.univ.erase j = {j'} := by
        fin_cases j
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨j', hj'⟩ := herase_j
      rw [deResolventInvMatrix_def, hj', Finset.sum_singleton, hR_diag ψ j']
      ext a b
      by_cases h : a = b
      · subst h
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, κUE, κBS, σSq, p, δ, Fintype.card_fin, smul_eq_mul, mul_zero,
          Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
        push_cast
        ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, κUE, κBS, σSq, p, δ,
          smul_eq_mul, mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hT_diag : deResolventMatrix κUE κBS σSq p (δ ψ) (R ψ) j =
        Matrix.diagonal
          (fun a : Fin 2 ↦ (((r ψ a / (2 * (1 + dFun ψ)) + 9 / 4)⁻¹ : ℝ) : ℂ)) := by
      rw [deResolventMatrix_def, hTinv_diag]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases h : a = b
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
        rw [mul_inv_cancel₀ (ne_of_gt (hden_pos a)), Complex.ofReal_one]
      · simp [h]
    rw [deDeltaParam_def, hR_diag ψ i, hT_diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fintype.card_fin, Fin.sum_univ_two]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    have hg_eq : ∀ a : Fin 2,
        r ψ a * (r ψ a / (2 * (1 + dFun ψ)) + 9 / 4)⁻¹ = g (r ψ a) (dFun ψ) := fun a ↦ by
      dsimp only [g]
      have h1d : (1 : ℝ) + dFun ψ ≠ 0 := by linarith
      have hden_eq : r ψ a / (2 * (1 + dFun ψ)) + 9 / 4 =
          (2 * r ψ a + 9 * (1 + dFun ψ)) / (4 * (1 + dFun ψ)) := by
        field_simp [h1d]; ring
      rw [hden_eq, inv_div]
      ring
    rw [hg_eq 0, hg_eq 1]
    dsimp only [F] at hFψ
    dsimp only [δ]
    linarith
  have hΦ : Φ = 1 := by
    ext a b
    by_cases h : a = b
    · subst h; simp [Φ, irsReflectionMatrix_def, α, ϕ]
    · simp [Φ, irsReflectionMatrix_def, α, ϕ, h]
  have hRϕ : ∀ i : Fin 2, R ϕ i = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun i ↦ by
    rw [hR_diag ϕ i]
    ext a b
    by_cases h : a = b
    · subst h; simp [r, ϕ]; norm_num
    · simp [h]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hTinvϕ : deResolventInvMatrix κUE κBS σSq p (δ ϕ) (R ϕ) 0 =
      (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [deResolventInvMatrix_def, herase, Finset.sum_singleton, hRϕ 1]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply_eq,
        κUE, κBS, σSq, p, δ, hdFun_at, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
      push_cast; norm_num
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply_ne h,
        κUE, κBS, σSq, p, δ, smul_eq_mul, mul_zero, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  have hTϕ : deResolventMatrix κUE κBS σSq p (δ ϕ) (R ϕ) 0 =
      ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [deResolventMatrix_def, hTinvϕ]
    exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
  let T : Matrix (Fin 2) (Fin 2) ℂ := deResolventMatrix κUE κBS σSq p (δ ϕ) (R ϕ) 0
  let ddelta : Fin 2 → ℂ := fun i ↦ conjWirtingerDeriv (fun ψ ↦ (δ ψ i : ℂ)) ϕ (Pi.single 0 1)
  have hL3 : conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) 0 : ℂ)) ϕ (Pi.single 0 1) =
      lemma3RepairedRhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 := by
    have hfp0 : ∀ᶠ ψ in 𝓝 ϕ, δ ψ 0 = deDeltaParam (R ψ)
        (deResolventMatrix κUE κBS σSq p (δ ψ) (R ψ) 0) 0 := by
      filter_upwards [hfp_ev] with ψ hψ; exact (hψ 0 0).symm
    exact lemma3_conjWirtingerDeriv_tauStar_eq α mCF κUE κBS σSq η βd β2 p H1 RBS RIRS δ ϕ 0 0
      (fun _ ↦ hdFun_diff) (fun _ ↦ by dsimp only [δ]; rw [hdFun_at]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ Matrix.PosDef.one.posSemidef)
      (fun _ ↦ Matrix.PosDef.one.posSemidef) hfp0
  have hT' : T = ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hTϕ
  have hrep_lin : lemma3RepairedRhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 =
      (1 / 4 : ℂ) + (1 / 8 : ℂ) * ddelta 1 := by
    rw [lemma3RepairedRhs_def, herase, Finset.sum_singleton, Finset.sum_singleton]
    simp only [hΦ, hT', hRϕ, htilde, α, κUE, κBS, η, β2, p, δ, hdFun_at, H1,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast; ring
  have hlit_lin : lemma3LiteralEq19Rhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 =
      (1 / 4 : ℂ) - (1 / 2 : ℂ) * ddelta 1 := by
    rw [lemma3LiteralEq19Rhs_def, herase, Finset.sum_singleton, Finset.sum_singleton]
    simp only [hΦ, hT', hRϕ, htilde, α, κUE, κBS, η, β2, p, δ, hdFun_at, H1,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast; ring
  have hsinr_eq : (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) 0 : ℂ)) = fun ψ ↦ (δ ψ 0 : ℂ) := by
    funext ψ; simp [deWeightedSINR_def, κUE, η, p]
  have hdd_eq : ddelta 0 = ddelta 1 := rfl
  have hdd0 : ddelta 0 = (2 / 7 : ℂ) := by
    have h1 : ddelta 0 = (1 / 4 : ℂ) + (1 / 8 : ℂ) * ddelta 0 := by
      rw [hdd_eq, ← hrep_lin, ← hL3, hsinr_eq]
    have h2 : (7 / 8 : ℂ) * ddelta 0 = (1 / 4 : ℂ) := by linear_combination h1
    linear_combination (8 / 7 : ℂ) * h2
  have hdd1 : ddelta 1 = (2 / 7 : ℂ) := hdd_eq.symm.trans hdd0
  have htrue_val :
      conjWirtingerDeriv (fun ψ ↦ (deWeightedSINR κUE η p (δ ψ) 0 : ℂ)) ϕ (Pi.single 0 1) =
        (2 / 7 : ℂ) := by
    rw [hsinr_eq]; exact hdd0
  have hrep_val :
      lemma3RepairedRhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 =
        (2 / 7 : ℂ) := by
    rw [hrep_lin, hdd1]; norm_num
  have hlit_val :
      lemma3LiteralEq19Rhs 2 α mCF κUE κBS η β2 p (δ ϕ) H1 Φ RIRS (R ϕ) T ddelta 0 0 =
        (3 / 28 : ℂ) := by
    rw [hlit_lin, hdd1]; norm_num
  refine ⟨fun _ ↦ ⟨Matrix.PosDef.one, by simp [RBS, Matrix.trace_one]⟩,
    fun _ ↦ ⟨Matrix.PosDef.one, by simp [RIRS, Matrix.trace_one]⟩,
    by rw [isUnitModulusPhase_iff]; intro i; simp [ϕ],
    ⟨δ, fun _ ↦ hdFun_at, fun _ ↦ hdFun_diff, hfp_ev, htrue_val, hrep_val, hlit_val, hL3, ?_⟩⟩
  rw [htrue_val, hlit_val]; norm_num

end Papers.arxiv_2107_02626
