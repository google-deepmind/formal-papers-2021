/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2103_17029.DoubleUnitary
public import Papers.arxiv_2103_17029.UnitaryAggDefs
public import Papers.arxiv_2103_17029.UnitaryHeteroEstimates
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# DSOM Model & Homogeneous Aggregation (`arXiv:2103.17029` App. C)

Formalization of Appendix C (up through Section C.1) of Ha–Kim–Park (*Existence and emergent
dynamics of quadratically separable states to the Lohe tensor model*, `arXiv:2103.17029`,
`ll. 1776–1858`):
- Symmetry of the real Frobenius inner product (`Eq. (C.1)`, Remark C.1 `Eq. (C.3)`) and the
  isometric embedding `realToComplexMat` bridging `SO(n) × SO(m)` into `U(n) × U(m)`.
- The DSOM model (`Eq. (C.2)` / `Eq. (C.10)`), `SO(n) × SO(m)` forward invariance, global
  forward existence and uniqueness on `[0, ∞)`, and homogeneous co-moving solution splitting.
- Homogeneous DSOM differential inequalities (`Eq. (C.6)`–`Eq. (C.8)`), Repaired Theorem C.1
  (exponential complete aggregation on `SO(n) × SO(m)` for *every* `1 ≤ m ≤ n`, removing the
  unitary `n > 16` obstruction), and a concrete non-trivial `SO(3) × SO(2)` synchronization witness.

## Main declarations

- **Bridge & symmetry (`Eq. (C.1)`, `Eq. (C.3)`)**: `realToComplexMat`,
  `dsom_frobenius_inner_comm`, `realToComplexMat_inner_comm`.
- **DSOM ODE & well-posedness (`Eq. (C.2)`, `Eq. (C.10)`)**: `dsomRhsU`, `dsomRhsV`,
  `IsDSOMSol`, `isDUMSol_realToComplexMat_of_isDSOMSol`, `mem_specialUnitaryGroup_of_isDSOMSol`,
  `existsUnique_isDSOMSol`, `isDSOMSol_zeroFreq_of_homogeneous`.
- **Aggregation functionals & Repaired Theorem C.1 (`Eq. (C.5)`–`Eq. (C.9)`)**:
  `ExhibitsDSOMCompleteAggregation`, `TendsToDSOMPhaseLockedState`, `dsomDiam`, `dsomSkew`,
  `dsomTotalAgg`, `dsomDiff`, `dsomSkewDiff`, `dsomRelAgg`, `dsomFreqDiam`, `dsomAlpha`,
  `dsom_homog_totalAgg_hasDerivWithinAt`, `repaired_theoremC_1_complete_aggregation`,
  `dsom_so3_so2_sync_witness`.

## Source correspondence

- `Eq. (C.1)` (`l. 1780`), Remark C.1 `Eq. (C.3)` (`ll. 1795–1801`):
  `dsom_frobenius_inner_comm`, `realToComplexMat_inner_comm`.
- `Eq. (C.2)` (`l. 1783`), `Eq. (C.10)` (`l. 1870`): `dsomRhsU`, `dsomRhsV`, `IsDSOMSol`,
  `mem_specialUnitaryGroup_of_isDSOMSol`, `existsUnique_isDSOMSol`.
- `Eq. (C.4)`–`Eq. (C.9)`, Repaired `Theorem C.1` (`ll. 1805–1857`):
  `isDSOMSol_zeroFreq_of_homogeneous`, `dsomAlpha`, `dsom_homog_totalAgg_hasDerivWithinAt`,
  `repaired_theoremC_1_complete_aggregation`.

## Formalization Notes

- `Theorem C.1` (`Eq. (C.5)`, `main.tex:1818–1827`) misprints the positive root of
  `f(s) = (2n + 8/3) s^2 + (4n + 9) s - 2m` as `(-(12n+27) + √((12n+27)^2 + 24m(3n+4))) / (4(4n+3))`
  instead of `(-(12n+27) + √((12n+27)^2 + 48m(3n+4))) / (4(3n+4))`, and omits `0 < κ` and
  `1 ≤ m ≤ n` (counterexample without `m ≤ n` on `SO(2) × SO(600)` proved in
  `ErrataEstimates.lean`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### 1. Real Frobenius Symmetry (`Eq. (C.1)`) and Real-to-Complex Matrix Bridge -/

section Bridge

/-- Isometric `ℝ`-algebra embedding of real matrices into complex matrices. -/
@[expose] noncomputable def realToComplexMat {α β : Type*} (A : Matrix α β ℝ) : Matrix α β ℂ :=
  A.map Complex.ofReal

theorem realToComplexMat_def {α β : Type*} (A : Matrix α β ℝ) :
    realToComplexMat A = A.map Complex.ofReal := by rfl

@[simp] theorem realToComplexMat_apply {α β : Type*} (A : Matrix α β ℝ) (i : α) (j : β) :
    realToComplexMat A i j = (A i j : ℂ) := by rfl

@[simp] theorem realToComplexMat_zero {α β : Type*} :
    realToComplexMat (0 : Matrix α β ℝ) = 0 := by ext; simp

@[simp] theorem realToComplexMat_one {α : Type*} [DecidableEq α] :
    realToComplexMat (1 : Matrix α α ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

@[simp] theorem realToComplexMat_add {α β : Type*} (A B : Matrix α β ℝ) :
    realToComplexMat (A + B) = realToComplexMat A + realToComplexMat B := by ext; simp

@[simp] theorem realToComplexMat_neg {α β : Type*} (A : Matrix α β ℝ) :
    realToComplexMat (-A) = -realToComplexMat A := by ext; simp

@[simp] theorem realToComplexMat_sub {α β : Type*} (A B : Matrix α β ℝ) :
    realToComplexMat (A - B) = realToComplexMat A - realToComplexMat B := by ext; simp

@[simp] theorem realToComplexMat_smul {α β : Type*} (r : ℝ) (A : Matrix α β ℝ) :
    realToComplexMat (r • A) = (r : ℂ) • realToComplexMat A := by ext; simp

theorem realToComplexMat_real_smul {α β : Type*} (r : ℝ) (A : Matrix α β ℝ) :
    realToComplexMat (r • A) = r • realToComplexMat A := by ext; simp

@[simp] theorem realToComplexMat_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    realToComplexMat (A * B) = realToComplexMat A * realToComplexMat B := by
  ext i k; simp [Matrix.mul_apply]

@[simp] theorem realToComplexMat_conjTranspose {α β : Type*} (A : Matrix α β ℝ) :
    (realToComplexMat A)ᴴ = realToComplexMat Aᵀ := by
  ext i j; simp

@[simp] theorem norm_realToComplexMat {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖realToComplexMat A‖ = ‖A‖ :=
  Matrix.frobenius_norm_map_eq A Complex.ofReal Complex.norm_real

theorem inner_realToComplexMat {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) :
    ⟪realToComplexMat A, realToComplexMat B⟫_ℂ = ((⟪A, B⟫_ℝ : ℝ) : ℂ) := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- `Eq. (C.1)` (`main.tex` l. 1780): on real square matrices,
`⟪A, B⟫_ℝ = tr(A Bᵀ) = tr(B Aᵀ) = ⟪B, A⟫_ℝ`. -/
theorem dsom_frobenius_inner_comm {α : Type*} [Fintype α] (A B : Matrix α α ℝ) :
    ⟪A, B⟫_ℝ = (A * Bᵀ).trace ∧ (A * Bᵀ).trace = (B * Aᵀ).trace ∧ ⟪A, B⟫_ℝ = ⟪B, A⟫_ℝ := by
  have h1 : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
  have h2 : (Aᵀ * B).trace = (A * Bᵀ).trace := by
    rw [← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm Bᵀ A]
  have h3 : (A * Bᵀ).trace = (B * Aᵀ).trace := by
    rw [← Matrix.trace_transpose (A * Bᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm B Aᵀ]
  refine ⟨h1.trans h2, h3, ?_⟩
  exact real_inner_comm B A

/-- Remark C.1 `Eq. (C.3)` (`main.tex` l. 1798): complexified real matrices have symmetric
complex Frobenius inner products `⟪A, B⟫_ℂ = ⟪B, A⟫_ℂ`. -/
theorem realToComplexMat_inner_comm {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) :
    ⟪realToComplexMat A, realToComplexMat B⟫_ℂ = ⟪realToComplexMat B, realToComplexMat A⟫_ℂ := by
  rw [inner_realToComplexMat, inner_realToComplexMat, real_inner_comm]

theorem realToComplexMat_mem_unitaryGroup_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    realToComplexMat A ∈ Matrix.unitaryGroup α ℂ ↔ A ∈ Matrix.unitaryGroup α ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    realToComplexMat_conjTranspose, ← realToComplexMat_mul, ← realToComplexMat_one]
  exact ⟨fun h ↦ by ext i j; exact Complex.ofReal_injective (congrFun (congrFun h i) j),
    fun h ↦ congrArg realToComplexMat h⟩

private noncomputable def realToComplexMatCLM {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] Matrix α β ℂ :=
  LinearMap.mkContinuous
    { toFun := realToComplexMat
      map_add' := realToComplexMat_add
      map_smul' := realToComplexMat_real_smul }
    1 fun A ↦ by
      change ‖realToComplexMat A‖ ≤ 1 * ‖A‖
      rw [one_mul, norm_realToComplexMat]

private lemma hasDerivWithinAt_realToComplexMat {α β : Type*} [Finite α] [Finite β]
    {f : ℝ → Matrix α β ℝ} {f' : Matrix α β ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ realToComplexMat (f x)) (realToComplexMat f') s t := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  exact (realToComplexMatCLM (α := α) (β := β)).hasFDerivAt.comp_hasDerivWithinAt t hf

private noncomputable def reMatCLM {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℂ →L[ℝ] Matrix α β ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.map Complex.re
      map_add' := fun M N ↦ by ext; simp
      map_smul' := fun r M ↦ by ext; simp }
    1 fun M ↦ by
      change ‖M.map Complex.re‖ ≤ 1 * ‖M‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        Matrix.frobenius_norm_sq_eq_sum_normSq]
      have hreal : ‖M.map Complex.re‖ ^ 2 = ∑ i, ∑ j, (M i j).re ^ 2 := by
        have h1 : ‖realToComplexMat (M.map Complex.re)‖ ^ 2 = ‖M.map Complex.re‖ ^ 2 := by
          rw [norm_realToComplexMat]
        rw [← h1, Matrix.frobenius_norm_sq_eq_sum_normSq]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Complex.normSq_ofReal, sq]
      rw [hreal]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [Complex.normSq_apply]; nlinarith

private noncomputable def conjMatCLM {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℂ →L[ℝ] Matrix α β ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.map star
      map_add' := fun M N ↦ by ext; simp
      map_smul' := fun r M ↦ by ext; simp }
    1 fun M ↦ by
      change ‖M.map star‖ ≤ 1 * ‖M‖
      rw [one_mul, Matrix.frobenius_norm_map_eq M star norm_star]

end Bridge

/-! ### 2. DSOM Model (`Eq. (C.2)` / `Eq. (C.10)`) and Global Forward Well-Posedness -/

section DSOMModel

variable {N : ℕ} {n m : Type u} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- Right-hand side of the DSOM model `Eq. (C.2)` / `Eq. (C.10)` for `U j`. -/
noncomputable def dsomRhsU (Ω : Fin N → Matrix n n ℝ) (κ : ℝ)
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) (j : Fin N) : Matrix n n ℝ :=
  Ω j * U j + (κ * (N : ℝ)⁻¹) • ∑ k : Fin N, ⟪V j, V k⟫_ℝ • (U k - U j * (U k)ᵀ * U j)

omit [DecidableEq n] [DecidableEq m] in
theorem dsomRhsU_def (Ω : Fin N → Matrix n n ℝ) (κ : ℝ)
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) (j : Fin N) :
    dsomRhsU Ω κ U V j =
      Ω j * U j + (κ * (N : ℝ)⁻¹) • ∑ k : Fin N, ⟪V j, V k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) := by rfl

omit [DecidableEq n] [DecidableEq m] in
/-- Right-hand side of the DSOM model `Eq. (C.2)` / `Eq. (C.10)` for `V j`. -/
noncomputable def dsomRhsV (Ψ : Fin N → Matrix m m ℝ) (κ : ℝ)
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) (j : Fin N) : Matrix m m ℝ :=
  dsomRhsU Ψ κ V U j

omit [DecidableEq n] [DecidableEq m] in
theorem dsomRhsV_def (Ψ : Fin N → Matrix m m ℝ) (κ : ℝ)
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) (j : Fin N) :
    dsomRhsV Ψ κ U V j = dsomRhsU Ψ κ V U j := by rfl

omit [DecidableEq n] [DecidableEq m] in
theorem realToComplexMat_dsomRhsU (Ω : Fin N → Matrix n n ℝ) (κ : ℝ)
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) (j : Fin N) :
    realToComplexMat (dsomRhsU Ω κ U V j) =
      dumRhsU (fun i ↦ Complex.I • realToComplexMat (Ω i)) κ
        (fun i ↦ realToComplexMat (U i)) (fun i ↦ realToComplexMat (V i)) j := by
  have hII : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I, neg_neg]
  have hfree : -(Complex.I • ((Complex.I • realToComplexMat (Ω j)) * realToComplexMat (U j))) =
      realToComplexMat (Ω j * U j) := by
    rw [Matrix.smul_mul, smul_smul, ← neg_smul, hII, one_smul, realToComplexMat_mul]
  rw [dsomRhsU_def, dumRhsU_def, hfree, realToComplexMat_add, realToComplexMat_smul]
  congr 1
  have hsum : realToComplexMat (∑ k : Fin N, ⟪V j, V k⟫_ℝ • (U k - U j * (U k)ᵀ * U j)) =
      ∑ k : Fin N, (⟪realToComplexMat (V j), realToComplexMat (V k)⟫_ℂ • realToComplexMat (U k) -
        ⟪realToComplexMat (V k), realToComplexMat (V j)⟫_ℂ •
          (realToComplexMat (U j) * (realToComplexMat (U k))ᴴ * realToComplexMat (U j))) := by
    have hmat : ∀ k, realToComplexMat (U j * (U k)ᵀ * U j) =
        realToComplexMat (U j) * (realToComplexMat (U k))ᴴ * realToComplexMat (U j) :=
      fun k ↦ by rw [realToComplexMat_mul, realToComplexMat_mul, realToComplexMat_conjTranspose]
    ext a b
    simp only [realToComplexMat_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_realToComplexMat, inner_realToComplexMat, real_inner_comm (V k) (V j),
      ← realToComplexMat_apply (U j * (U k)ᵀ * U j) a b, hmat k, mul_sub]
  rw [hsum, smul_smul]; push_cast; rfl

/-- Forward solution predicate on `[0, ∞)` for the DSOM model `Eq. (C.10)` on `SO(n) × SO(m)`
with skew-symmetric natural frequencies `(Ω j)ᵀ = -Ω j`, `(Ψ j)ᵀ = -Ψ j`. -/
def IsDSOMSol (Ω : Fin N → Matrix n n ℝ) (Ψ : Fin N → Matrix m m ℝ) (κ : ℝ)
    (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ) : Prop :=
  (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, (Ψ j)ᵀ = -Ψ j) ∧
    (∀ j, U 0 j ∈ Matrix.specialUnitaryGroup n ℝ) ∧
    (∀ j, V 0 j ∈ Matrix.specialUnitaryGroup m ℝ) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt U (fun j ↦ dsomRhsU Ω κ (U t) (V t) j) (Set.Ici 0) t ∧
      HasDerivWithinAt V (fun j ↦ dsomRhsV Ψ κ (U t) (V t) j) (Set.Ici 0) t

theorem isDSOMSol_iff (Ω : Fin N → Matrix n n ℝ) (Ψ : Fin N → Matrix m m ℝ) (κ : ℝ)
    (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ) :
    IsDSOMSol Ω Ψ κ U V ↔
      (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, (Ψ j)ᵀ = -Ψ j) ∧
      (∀ j, U 0 j ∈ Matrix.specialUnitaryGroup n ℝ) ∧
      (∀ j, V 0 j ∈ Matrix.specialUnitaryGroup m ℝ) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt U (fun j ↦ dsomRhsU Ω κ (U t) (V t) j) (Set.Ici 0) t ∧
        HasDerivWithinAt V (fun j ↦ dsomRhsV Ψ κ (U t) (V t) j) (Set.Ici 0) t := by rfl

private lemma hermitian_I_smul_realToComplexMat {α : Type*} {Ω : Matrix α α ℝ}
    (hΩ : Ωᵀ = -Ω) : (Complex.I • realToComplexMat Ω)ᴴ = Complex.I • realToComplexMat Ω := by
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I,
    realToComplexMat_conjTranspose, hΩ, realToComplexMat_neg, smul_neg, neg_smul, neg_neg]

/-- Complexification bridge: every DSOM solution `(U, V)` embeds via `realToComplexMat` into a DUM
solution with Hermitian natural frequencies `(i • Ω_j, i • Ψ_j)`. -/
theorem isDUMSol_realToComplexMat_of_isDSOMSol
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) :
    IsDUMSol (fun j ↦ Complex.I • realToComplexMat (Ω j))
      (fun j ↦ Complex.I • realToComplexMat (Ψ j)) κ
      (fun t j ↦ realToComplexMat (U t j)) (fun t j ↦ realToComplexMat (V t j)) := by
  rw [isDUMSol_iff]
  refine ⟨fun j ↦ hermitian_I_smul_realToComplexMat (hUV.1 j),
    fun j ↦ hermitian_I_smul_realToComplexMat (hUV.2.1 j),
    fun j ↦ (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hUV.2.2.1 j)),
    fun j ↦ (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hUV.2.2.2.1 j)),
    fun t ht ↦ ⟨hasDerivWithinAt_pi.mpr fun j ↦ ?_, hasDerivWithinAt_pi.mpr fun j ↦ ?_⟩⟩
  · have hd := hasDerivWithinAt_realToComplexMat (hasDerivWithinAt_pi.mp (hUV.2.2.2.2 t ht).1 j)
    rwa [realToComplexMat_dsomRhsU] at hd
  · have hd := hasDerivWithinAt_realToComplexMat (hasDerivWithinAt_pi.mp (hUV.2.2.2.2 t ht).2 j)
    rwa [dsomRhsV_def, realToComplexMat_dsomRhsU, ← dumRhsV_def] at hd

private lemma det_eq_one_on_Ici_of_orthogonal {α : Type*} [Fintype α] [DecidableEq α]
    {W : ℝ → Matrix α α ℝ} (hcont : ContinuousOn W (Set.Ici 0))
    (horth : ∀ t ∈ Set.Ici (0 : ℝ), W t ∈ Matrix.unitaryGroup α ℝ)
    (hdet0 : (W 0).det = 1) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (W t).det = 1 := by
  have hsq : ∀ s ∈ Set.Ici (0 : ℝ), (W s).det ^ 2 = 1 := fun s hs ↦ by
    have hmul : W s * (W s)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (horth s hs)
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hd
    exact hd
  by_contra hne
  have hneg1 : (W t).det = -1 :=
    (sq_eq_one_iff.mp (hsq t ht)).resolve_left hne
  have hdet_cont : ContinuousOn (fun s ↦ (W s).det) (Set.Icc 0 t) :=
    Continuous.comp_continuousOn (Continuous.matrix_det continuous_id)
      (hcont.mono Set.Icc_subset_Ici_self)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (W t).det (W 0).det := by rw [hneg1, hdet0]; norm_num
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hdet_cont h0_mem
  have hs_sq := hsq s hs.1
  dsimp only at hs0
  rw [hs0] at hs_sq
  norm_num at hs_sq

/-- Forward invariance of `SO(n) × SO(m)` along any DSOM solution `IsDSOMSol Ω Ψ κ U V`. -/
theorem mem_specialUnitaryGroup_of_isDSOMSol
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin N) :
    U t j ∈ Matrix.specialUnitaryGroup n ℝ ∧ V t j ∈ Matrix.specialUnitaryGroup m ℝ := by
  have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
  have horthU : ∀ s ∈ Set.Ici (0 : ℝ), U s j ∈ Matrix.unitaryGroup n ℝ := fun s hs ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mp (mem_unitaryGroup_of_isDUMSol hdum hs j).1
  have horthV : ∀ s ∈ Set.Ici (0 : ℝ), V s j ∈ Matrix.unitaryGroup m ℝ := fun s hs ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mp (mem_unitaryGroup_of_isDUMSol hdum hs j).2
  have hcontU : ContinuousOn (fun s ↦ U s j) (Set.Ici 0) := fun s hs ↦
    (hasDerivWithinAt_pi.mp (hUV.2.2.2.2 s hs).1 j).continuousWithinAt
  have hcontV : ContinuousOn (fun s ↦ V s j) (Set.Ici 0) := fun s hs ↦
    (hasDerivWithinAt_pi.mp (hUV.2.2.2.2 s hs).2 j).continuousWithinAt
  exact ⟨Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨horthU t ht, det_eq_one_on_Ici_of_orthogonal hcontU horthU
        (Matrix.mem_specialUnitaryGroup_iff.mp (hUV.2.2.1 j)).2 ht⟩,
    Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨horthV t ht, det_eq_one_on_Ici_of_orthogonal hcontV horthV
        (Matrix.mem_specialUnitaryGroup_iff.mp (hUV.2.2.2.1 j)).2 ht⟩⟩

omit [DecidableEq n] [DecidableEq m] in
private lemma map_star_dumRhsU (Ω : Fin N → Matrix n n ℝ) (κ : ℝ)
    (Uc : Fin N → Matrix n n ℂ) (Vc : Fin N → Matrix m m ℂ) (j : Fin N) :
    (dumRhsU (fun i ↦ Complex.I • realToComplexMat (Ω i)) κ Uc Vc j).map star =
      dumRhsU (fun i ↦ Complex.I • realToComplexMat (Ω i)) κ
        (fun i ↦ (Uc i).map star) (fun i ↦ (Vc i).map star) j := by
  have hinner : ∀ a b, star ⟪Vc a, Vc b⟫_ℂ = ⟪(Vc a).map star, (Vc b).map star⟫_ℂ :=
    fun a b ↦ by
      rw [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_sum_conj_mul,
        RCLike.star_def, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
  ext a b
  simp only [dumRhsU_apply, Matrix.map_apply, map_add, map_neg, map_mul, map_inv₀, map_natCast,
    map_sum, map_sub, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  · simp only [Matrix.mul_apply, Matrix.smul_apply, realToComplexMat_apply, Matrix.map_apply,
      smul_eq_mul, map_sum, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      Finset.sum_neg_distrib, mul_neg, neg_neg]
  · congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← RCLike.star_def, hinner j k, hinner k j]
    congr 2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum, map_mul,
      RCLike.star_def]

/-- Global forward existence and uniqueness on `[0, ∞)` for the DSOM model `Eq. (C.10)` on
`SO(n) × SO(m)`. -/
theorem existsUnique_isDSOMSol
    {Ω : Fin N → Matrix n n ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    {Ψ : Fin N → Matrix m m ℝ} (hΨ : ∀ j, (Ψ j)ᵀ = -Ψ j) (κ : ℝ)
    {U₀ : Fin N → Matrix n n ℝ} (hU₀ : ∀ j, U₀ j ∈ Matrix.specialUnitaryGroup n ℝ)
    {V₀ : Fin N → Matrix m m ℝ} (hV₀ : ∀ j, V₀ j ∈ Matrix.specialUnitaryGroup m ℝ) :
    ∃ (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ),
      U 0 = U₀ ∧ V 0 = V₀ ∧ IsDSOMSol Ω Ψ κ U V ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt U (fun j ↦ dsomRhsU Ω κ (U t) (V t) j) t ∧
        HasDerivAt V (fun j ↦ dsomRhsV Ψ κ (U t) (V t) j) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ j,
        U t j ∈ Matrix.specialUnitaryGroup n ℝ ∧ V t j ∈ Matrix.specialUnitaryGroup m ℝ) ∧
      ∀ (U' : ℝ → Fin N → Matrix n n ℝ) (V' : ℝ → Fin N → Matrix m m ℝ),
        U' 0 = U₀ → V' 0 = V₀ → IsDSOMSol Ω Ψ κ U' V' →
          Set.EqOn U' U (Set.Ici 0) ∧ Set.EqOn V' V (Set.Ici 0) := by
  let H : Fin N → Matrix n n ℂ := fun j ↦ Complex.I • realToComplexMat (Ω j)
  let G : Fin N → Matrix m m ℂ := fun j ↦ Complex.I • realToComplexMat (Ψ j)
  have hH : ∀ j, (H j)ᴴ = H j := fun j ↦ hermitian_I_smul_realToComplexMat (hΩ j)
  have hG : ∀ j, (G j)ᴴ = G j := fun j ↦ hermitian_I_smul_realToComplexMat (hΨ j)
  have hU₀c : ∀ j, realToComplexMat (U₀ j) ∈ Matrix.unitaryGroup n ℂ := fun j ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hU₀ j))
  have hV₀c : ∀ j, realToComplexMat (V₀ j) ∈ Matrix.unitaryGroup m ℂ := fun j ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hV₀ j))
  obtain ⟨Uc, Vc, hUc0, hVc0, hUVc_sol, hUVc_deriv, _, hUVc_uniq⟩ :=
    existsUnique_isDUMSol hH hG κ hU₀c hV₀c
  let Ubar : ℝ → Fin N → Matrix n n ℂ := fun t j ↦ (Uc t j).map star
  let Vbar : ℝ → Fin N → Matrix m m ℂ := fun t j ↦ (Vc t j).map star
  have hUbar0 : Ubar 0 = fun j ↦ realToComplexMat (U₀ j) := by
    ext j a b; have h := congrFun (congrFun (congrFun hUc0 j) a) b
    simp [Ubar, h]
  have hVbar0 : Vbar 0 = fun j ↦ realToComplexMat (V₀ j) := by
    ext j a b; have h := congrFun (congrFun (congrFun hVc0 j) a) b
    simp [Vbar, h]
  have hbar_sol : IsDUMSol H G κ Ubar Vbar := by
    rw [isDUMSol_iff]
    refine ⟨hH, hG,
      fun j ↦ by rw [congrFun hUbar0 j]; exact hU₀c j,
      fun j ↦ by rw [congrFun hVbar0 j]; exact hV₀c j,
      fun t ht ↦ ⟨hasDerivWithinAt_pi.mpr fun j ↦ ?_, hasDerivWithinAt_pi.mpr fun j ↦ ?_⟩⟩
    · have hd := (conjMatCLM (α := n) (β := n)).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.mp (hUVc_sol.2.2.2.2 t ht).1 j)
      exact hd.congr_deriv (map_star_dumRhsU Ω κ (Uc t) (Vc t) j)
    · have hd := (conjMatCLM (α := m) (β := m)).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.mp (hUVc_sol.2.2.2.2 t ht).2 j)
      exact hd.congr_deriv (by
        rw [dumRhsV_def, dumRhsV_def]; exact map_star_dumRhsU Ψ κ (Vc t) (Uc t) j)
  obtain ⟨hUbar_eq, hVbar_eq⟩ := hUVc_uniq Ubar Vbar hUbar0 hVbar0 hbar_sol
  let U : ℝ → Fin N → Matrix n n ℝ := fun t j ↦ (Uc t j).map Complex.re
  let V : ℝ → Fin N → Matrix m m ℝ := fun t j ↦ (Vc t j).map Complex.re
  have hU_coe : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j, realToComplexMat (U t j) = Uc t j := fun t ht j ↦ by
    ext a b
    have hconj : star (Uc t j a b) = Uc t j a b :=
      congrFun (congrFun (congrFun (hUbar_eq ht) j) a) b
    have him := congrArg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [realToComplexMat_apply, Complex.ofReal_im]; linarith)
  have hV_coe : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j, realToComplexMat (V t j) = Vc t j := fun t ht j ↦ by
    ext a b
    have hconj : star (Vc t j a b) = Vc t j a b :=
      congrFun (congrFun (congrFun (hVbar_eq ht) j) a) b
    have him := congrArg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [realToComplexMat_apply, Complex.ofReal_im]; linarith)
  have hU0 : U 0 = U₀ := by
    ext j a b; have h := congrFun (congrFun (congrFun hUc0 j) a) b
    simp [U, h]
  have hV0 : V 0 = V₀ := by
    ext j a b; have h := congrFun (congrFun (congrFun hVc0 j) a) b
    simp [V, h]
  have hUV_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt U (fun j ↦ dsomRhsU Ω κ (U t) (V t) j) t ∧
      HasDerivAt V (fun j ↦ dsomRhsV Ψ κ (U t) (V t) j) t := fun t ht ↦ by
    have hUc_eq : Uc t = fun j ↦ realToComplexMat (U t j) :=
      funext fun j ↦ (hU_coe t ht j).symm
    have hVc_eq : Vc t = fun j ↦ realToComplexMat (V t j) :=
      funext fun j ↦ (hV_coe t ht j).symm
    refine ⟨hasDerivAt_pi.mpr fun j ↦ ?_, hasDerivAt_pi.mpr fun j ↦ ?_⟩
    · have hd := (reMatCLM (α := n) (β := n)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mp (hUVc_deriv t ht).1 j)
      refine hd.congr_deriv ?_
      change (dumRhsU H κ (Uc t) (Vc t) j).map Complex.re = _
      rw [hUc_eq, hVc_eq, ← realToComplexMat_dsomRhsU]
      ext; simp
    · have hd := (reMatCLM (α := m) (β := m)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mp (hUVc_deriv t ht).2 j)
      refine hd.congr_deriv ?_
      change (dumRhsV G κ (Uc t) (Vc t) j).map Complex.re = _
      rw [dumRhsV_def, dsomRhsV_def, hUc_eq, hVc_eq, ← realToComplexMat_dsomRhsU]
      ext; simp
  have hUV_sol : IsDSOMSol Ω Ψ κ U V :=
    ⟨hΩ, hΨ, hU0 ▸ hU₀, hV0 ▸ hV₀,
      fun t ht ↦ ⟨(hUV_deriv t ht).1.hasDerivWithinAt, (hUV_deriv t ht).2.hasDerivWithinAt⟩⟩
  refine ⟨U, V, hU0, hV0, hUV_sol, hUV_deriv,
    fun t ht j ↦ mem_specialUnitaryGroup_of_isDSOMSol hUV_sol ht j,
    fun U' V' hU'0 hV'0 h' ↦ ?_⟩
  have h'c := isDUMSol_realToComplexMat_of_isDSOMSol h'
  have hU'c0 : (fun j ↦ realToComplexMat (U' 0 j)) = fun j ↦ realToComplexMat (U₀ j) := by
    rw [hU'0]
  have hV'c0 : (fun j ↦ realToComplexMat (V' 0 j)) = fun j ↦ realToComplexMat (V₀ j) := by
    rw [hV'0]
  obtain ⟨heqU, heqV⟩ := hUVc_uniq _ _ hU'c0 hV'c0 h'c
  refine ⟨fun t ht ↦ funext fun j ↦ ?_, fun t ht ↦ funext fun j ↦ ?_⟩
  · ext a b
    have h1 := congrFun (congrFun (congrFun (heqU ht) j) a) b
    rw [← hU_coe t ht j] at h1
    exact Complex.ofReal_injective h1
  · ext a b
    have h1 := congrFun (congrFun (congrFun (heqV ht) j) a) b
    rw [← hV_coe t ht j] at h1
    exact Complex.ofReal_injective h1

end DSOMModel

/-! ### 3. DSOM Aggregation Functionals, Solution Splitting & Repaired Theorem C.1 -/

section HomogeneousDSOM

variable {N : ℕ} {n m : Type u}

/-- DSOM complete aggregation `lim_{t → ∞} max_{i, j} (‖U_i - U_j‖_F + ‖V_i - V_j‖_F) = 0`. -/
@[expose] def ExhibitsDSOMCompleteAggregation [NeZero N] [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ) : Prop :=
  Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    ‖U t p.1 - U t p.2‖ + ‖V t p.1 - V t p.2‖) atTop (nhds 0)

theorem exhibitsDSOMCompleteAggregation_iff [NeZero N] [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ) :
    ExhibitsDSOMCompleteAggregation U V ↔
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
        ‖U t p.1 - U t p.2‖ + ‖V t p.1 - V t p.2‖) atTop (nhds 0) := by rfl

/-- DSOM asymptotic phase-locking `∃ lim_{t → ∞} U_i U_jᵀ` and `∃ lim_{t → ∞} V_i V_jᵀ`. -/
@[expose] def TendsToDSOMPhaseLockedState [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ) : Prop :=
  ∀ i j : Fin N,
    (∃ Uinf : Matrix n n ℝ, Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (nhds Uinf)) ∧
    (∃ Vinf : Matrix m m ℝ, Tendsto (fun t ↦ V t i * (V t j)ᵀ) atTop (nhds Vinf))

theorem tendsToDSOMPhaseLockedState_iff [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℝ) (V : ℝ → Fin N → Matrix m m ℝ) :
    TendsToDSOMPhaseLockedState U V ↔ ∀ i j : Fin N,
      (∃ Uinf : Matrix n n ℝ, Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (nhds Uinf)) ∧
      (∃ Vinf : Matrix m m ℝ, Tendsto (fun t ↦ V t i * (V t j)ᵀ) atTop (nhds Vinf)) := by rfl

/-- DSOM Frobenius diameter `D(U) = max_{i, j} ‖U_i - U_j‖_F`. -/
@[expose] noncomputable def dsomDiam [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖

theorem dsomDiam_def [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℝ) :
    dsomDiam U =
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖ := by rfl

/-- DSOM inner-product defect diameter `S(U) = max_{i, j} ||n| - ⟪U_i, U_j⟫_ℝ|`. -/
@[expose] noncomputable def dsomSkew [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    |(Fintype.card n : ℝ) - ⟪U p.1, U p.2⟫_ℝ|

theorem dsomSkew_def [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℝ) :
    dsomSkew U = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      |(Fintype.card n : ℝ) - ⟪U p.1, U p.2⟫_ℝ| := by rfl

/-- DSOM total aggregation functional `L(U, V) = D(U) + D(V) + S(U) + S(V)` (`§C.1`). -/
@[expose] noncomputable def dsomTotalAgg [NeZero N] [Fintype n] [Fintype m]
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) : ℝ :=
  dsomDiam U + dsomDiam V + dsomSkew U + dsomSkew V

theorem dsomTotalAgg_def [NeZero N] [Fintype n] [Fintype m]
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) :
    dsomTotalAgg U V = dsomDiam U + dsomDiam V + dsomSkew U + dsomSkew V := by rfl

/-- DSOM two-solution relative diameter `d(U, Ũ) = max_{i, j} ‖U_i U_jᵀ - Ũ_i Ũ_jᵀ‖_F`. -/
@[expose] noncomputable def dsomDiff [NeZero N] [Fintype n]
    (U Utilde : Fin N → Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    ‖U p.1 * (U p.2)ᵀ - Utilde p.1 * (Utilde p.2)ᵀ‖

theorem dsomDiff_def [NeZero N] [Fintype n] (U Utilde : Fin N → Matrix n n ℝ) :
    dsomDiff U Utilde = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      ‖U p.1 * (U p.2)ᵀ - Utilde p.1 * (Utilde p.2)ᵀ‖ := by rfl

/-- DSOM two-solution inner-product difference
`S(U, Ũ) = max_{i, j} |⟪U_i, U_j⟫_ℝ - ⟪Ũ_i, Ũ_j⟫_ℝ|`. -/
@[expose] noncomputable def dsomSkewDiff [NeZero N] [Fintype n]
    (U Utilde : Fin N → Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    |⟪U p.1, U p.2⟫_ℝ - ⟪Utilde p.1, Utilde p.2⟫_ℝ|

theorem dsomSkewDiff_def [NeZero N] [Fintype n] (U Utilde : Fin N → Matrix n n ℝ) :
    dsomSkewDiff U Utilde = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      |⟪U p.1, U p.2⟫_ℝ - ⟪Utilde p.1, Utilde p.2⟫_ℝ| := by rfl

/-- DSOM combined two-solution functional `F = d(U, Ũ) + d(V, Ṽ) + S(U, Ũ) + S(V, Ṽ)` (`§C.2`). -/
@[expose] noncomputable def dsomRelAgg [NeZero N] [Fintype n] [Fintype m]
    (U Utilde : Fin N → Matrix n n ℝ) (V Vtilde : Fin N → Matrix m m ℝ) : ℝ :=
  dsomDiff U Utilde + dsomDiff V Vtilde + dsomSkewDiff U Utilde + dsomSkewDiff V Vtilde

theorem dsomRelAgg_def [NeZero N] [Fintype n] [Fintype m]
    (U Utilde : Fin N → Matrix n n ℝ) (V Vtilde : Fin N → Matrix m m ℝ) :
    dsomRelAgg U Utilde V Vtilde =
      dsomDiff U Utilde + dsomDiff V Vtilde +
        dsomSkewDiff U Utilde + dsomSkewDiff V Vtilde := by rfl

/-- DSOM natural-frequency Frobenius diameter `D_F(Ω) = max_{i, j} ‖Ω_i - Ω_j‖_F`, interpreting
the undefined `‖·‖_∞` notation in `main.tex:1883` as the Frobenius norm from `main.tex:137` to
match the Cauchy–Schwarz proof in `Lemma B.2` (`main.tex:1703–1709`). -/
@[expose] noncomputable def dsomFreqDiam [NeZero N] [Fintype n] (Ω : Fin N → Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖Ω p.1 - Ω p.2‖

theorem dsomFreqDiam_def [NeZero N] [Fintype n] (Ω : Fin N → Matrix n n ℝ) :
    dsomFreqDiam Ω =
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖Ω p.1 - Ω p.2‖ := by rfl

theorem dmDiam_realToComplexMat [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℝ) :
    dmDiam (fun j ↦ realToComplexMat (U j)) = dsomDiam U := by
  rw [dmDiam_def, dsomDiam_def]; congr 1; ext p
  rw [← realToComplexMat_sub, norm_realToComplexMat]

theorem dmSkew_realToComplexMat [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℝ) :
    dmSkew (fun j ↦ realToComplexMat (U j)) = dsomSkew U := by
  rw [dmSkew_def, dsomSkew_def]; congr 1; ext p
  rw [inner_realToComplexMat]
  have hcast : (Fintype.card n : ℂ) - ((⟪U p.1, U p.2⟫_ℝ : ℝ) : ℂ) =
      (((Fintype.card n : ℝ) - ⟪U p.1, U p.2⟫_ℝ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

theorem dmTotalAgg_realToComplexMat [NeZero N] [Fintype n] [Fintype m]
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) :
    dmTotalAgg (fun j ↦ realToComplexMat (U j)) (fun j ↦ realToComplexMat (V j)) =
      dsomTotalAgg U V := by
  rw [dmTotalAgg_def, dsomTotalAgg_def, dmDiam_realToComplexMat, dmDiam_realToComplexMat,
    dmSkew_realToComplexMat, dmSkew_realToComplexMat]

theorem dmDiff_realToComplexMat [NeZero N] [Fintype n] (U Utilde : Fin N → Matrix n n ℝ) :
    dmDiff (fun j ↦ realToComplexMat (U j)) (fun j ↦ realToComplexMat (Utilde j)) =
      dsomDiff U Utilde := by
  rw [dmDiff_def, dsomDiff_def]; congr 1; ext p
  rw [realToComplexMat_conjTranspose, realToComplexMat_conjTranspose,
    ← realToComplexMat_mul, ← realToComplexMat_mul, ← realToComplexMat_sub, norm_realToComplexMat]

theorem dmSkewDiff_realToComplexMat [NeZero N] [Fintype n] (U Utilde : Fin N → Matrix n n ℝ) :
    dmSkewDiff (fun j ↦ realToComplexMat (U j)) (fun j ↦ realToComplexMat (Utilde j)) =
      dsomSkewDiff U Utilde := by
  rw [dmSkewDiff_def, dsomSkewDiff_def]; congr 1; ext p
  rw [inner_realToComplexMat, inner_realToComplexMat, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem dmRelAgg_realToComplexMat [NeZero N] [Fintype n] [Fintype m]
    (U Utilde : Fin N → Matrix n n ℝ) (V Vtilde : Fin N → Matrix m m ℝ) :
    dmRelAgg (fun j ↦ realToComplexMat (U j)) (fun j ↦ realToComplexMat (Utilde j))
        (fun j ↦ realToComplexMat (V j)) (fun j ↦ realToComplexMat (Vtilde j)) =
      dsomRelAgg U Utilde V Vtilde := by
  rw [dmRelAgg_def, dsomRelAgg_def, dmDiff_realToComplexMat, dmDiff_realToComplexMat,
    dmSkewDiff_realToComplexMat, dmSkewDiff_realToComplexMat]

theorem dmFreqDiam_I_smul_realToComplexMat [NeZero N] [Fintype n] (Ω : Fin N → Matrix n n ℝ) :
    dmFreqDiam (fun j ↦ Complex.I • realToComplexMat (Ω j)) = dsomFreqDiam Ω := by
  rw [dmFreqDiam_def, dsomFreqDiam_def]; congr 1; ext p
  rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, ← realToComplexMat_sub,
    norm_realToComplexMat]

private lemma frobeniusRealCompleteSpace {p q : Type*} [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := p) (n := q) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → ℝ))

attribute [local instance] frobeniusRealCompleteSpace in
private lemma exp_skew_mem_specialUnitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {Ω : Matrix α α ℝ} (hΩ : Ωᵀ = -Ω) (t : ℝ) :
    NormedSpace.exp (t • Ω) ∈ Matrix.specialUnitaryGroup α ℝ := by
  have htr : (t • Ω).trace = 0 := by
    have htrΩ : Ω.trace = 0 := by
      have h1 : Ωᵀ.trace = (-Ω).trace := congrArg Matrix.trace hΩ
      rw [Matrix.trace_transpose, Matrix.trace_neg] at h1
      linarith
    rw [Matrix.trace_smul, htrΩ, smul_zero]
  have horth : NormedSpace.exp (t • Ω) ∈ Matrix.unitaryGroup α ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hst : star (NormedSpace.exp (t • Ω)) = NormedSpace.exp (-(t • Ω)) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.exp_transpose, Matrix.transpose_smul, hΩ, smul_neg]
    rw [hst]; exact Matrix.exp_neg_mul_exp _
  have hdet : (NormedSpace.exp (t • Ω)).det = 1 := by
    rw [Matrix.det_exp, htr, NormedSpace.exp_zero]
  exact Matrix.mem_specialUnitaryGroup_iff.mpr ⟨horth, hdet⟩

attribute [local instance] frobeniusRealCompleteSpace in
/-- Homogeneous DSOM solution-splitting (`§C.1`, `Eq. (C.4)`, `ll. 1806–1809`): for identical
skew-symmetric natural frequencies `Ω_j ≡ Ω₀` and `Ψ_j ≡ Ψ₀`, left-multiplying by
`(e^{-t Ω₀}, e^{-t Ψ₀}) ∈ SO(n) × SO(m)` yields a zero-frequency DSOM trajectory preserving
`dsomDiam`, `dsomSkew`, and `dsomTotalAgg` identically for all `t : ℝ`. -/
theorem isDSOMSol_zeroFreq_of_homogeneous [NeZero N] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Ω₀ : Matrix n n ℝ} {Ψ₀ : Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol (fun _ ↦ Ω₀) (fun _ ↦ Ψ₀) κ U V) :
    let Urot : ℝ → Fin N → Matrix n n ℝ := fun t j ↦ NormedSpace.exp (t • (-Ω₀)) * U t j
    let Vrot : ℝ → Fin N → Matrix m m ℝ := fun t j ↦ NormedSpace.exp (t • (-Ψ₀)) * V t j
    IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) κ Urot Vrot ∧
      ∀ t : ℝ, dsomDiam (Urot t) = dsomDiam (U t) ∧ dsomDiam (Vrot t) = dsomDiam (V t) ∧
        dsomSkew (Urot t) = dsomSkew (U t) ∧ dsomSkew (Vrot t) = dsomSkew (V t) ∧
        dsomTotalAgg (Urot t) (Vrot t) = dsomTotalAgg (U t) (V t) := by
  intro Urot Vrot
  have hΩ₀ : Ω₀ᵀ = -Ω₀ := hUV.1 0
  have hΨ₀ : Ψ₀ᵀ = -Ψ₀ := hUV.2.1 0
  have hnegΩ : (-Ω₀)ᵀ = -(-Ω₀) := by rw [Matrix.transpose_neg, hΩ₀]
  have hnegΨ : (-Ψ₀)ᵀ = -(-Ψ₀) := by rw [Matrix.transpose_neg, hΨ₀]
  let EU : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • (-Ω₀))
  let EV : ℝ → Matrix m m ℝ := fun t ↦ NormedSpace.exp (t • (-Ψ₀))
  have hEU_so : ∀ t, EU t ∈ Matrix.specialUnitaryGroup n ℝ := exp_skew_mem_specialUnitaryGroup hnegΩ
  have hEV_so : ∀ t, EV t ∈ Matrix.specialUnitaryGroup m ℝ := exp_skew_mem_specialUnitaryGroup hnegΨ
  have hEU_orth : ∀ t, (EU t)ᵀ * EU t = 1 := fun t ↦ by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup (hEU_so t))
  have hEV_orth : ∀ t, (EV t)ᵀ * EV t = 1 := fun t ↦ by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup (hEV_so t))
  have hinnerU : ∀ t a b, ⟪Urot t a, Urot t b⟫_ℝ = ⟪U t a, U t b⟫_ℝ := fun t a b ↦ by
    have h1 := Matrix.frobenius_inner_eq_trace_conjTranspose_mul (Urot t a) (Urot t b)
    have h2 := Matrix.frobenius_inner_eq_trace_conjTranspose_mul (U t a) (U t b)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
    rw [h1, h2]; dsimp [Urot]
    rw [Matrix.transpose_mul, Matrix.mul_assoc (U t a)ᵀ (EU t)ᵀ (EU t * U t b),
      ← Matrix.mul_assoc (EU t)ᵀ (EU t) (U t b), hEU_orth t, Matrix.one_mul]
  have hinnerV : ∀ t a b, ⟪Vrot t a, Vrot t b⟫_ℝ = ⟪V t a, V t b⟫_ℝ := fun t a b ↦ by
    have h1 := Matrix.frobenius_inner_eq_trace_conjTranspose_mul (Vrot t a) (Vrot t b)
    have h2 := Matrix.frobenius_inner_eq_trace_conjTranspose_mul (V t a) (V t b)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
    rw [h1, h2]; dsimp [Vrot]
    rw [Matrix.transpose_mul, Matrix.mul_assoc (V t a)ᵀ (EV t)ᵀ (EV t * V t b),
      ← Matrix.mul_assoc (EV t)ᵀ (EV t) (V t b), hEV_orth t, Matrix.one_mul]
  constructor
  · rw [isDSOMSol_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
      fun j ↦ by
        dsimp [Urot]; rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; exact hUV.2.2.1 j,
      fun j ↦ by
        dsimp [Vrot]; rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; exact hUV.2.2.2.1 j,
      fun t ht ↦ ⟨hasDerivWithinAt_pi.mpr fun j ↦ ?_, hasDerivWithinAt_pi.mpr fun j ↦ ?_⟩⟩
    · have hdE := (hasDerivAt_exp_smul_const (-Ω₀) t).hasDerivWithinAt (s := Set.Ici 0)
      have hdU := hasDerivWithinAt_pi.mp (hUV.2.2.2.2 t ht).1 j
      refine (hdE.mul hdU).congr_deriv ?_
      rw [dsomRhsU_def, dsomRhsU_def, Matrix.zero_mul, zero_add, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc _ Ω₀ (U t j), neg_add_cancel_left,
        Matrix.mul_smul, Matrix.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinnerV t j k, Matrix.mul_smul, Matrix.mul_sub]
      congr 2; dsimp [Urot]
      rw [Matrix.transpose_mul,
        Matrix.mul_assoc (EU t * U t j) ((U t k)ᵀ * (EU t)ᵀ) (EU t * U t j),
        Matrix.mul_assoc (U t k)ᵀ (EU t)ᵀ (EU t * U t j),
        ← Matrix.mul_assoc (EU t)ᵀ (EU t) (U t j), hEU_orth t, Matrix.one_mul]
      dsimp only [EU]; simp only [Matrix.mul_assoc]; rfl
    · have hdE := (hasDerivAt_exp_smul_const (-Ψ₀) t).hasDerivWithinAt (s := Set.Ici 0)
      have hdV := hasDerivWithinAt_pi.mp (hUV.2.2.2.2 t ht).2 j
      refine (hdE.mul hdV).congr_deriv ?_
      rw [dsomRhsV_def, dsomRhsV_def, dsomRhsU_def, dsomRhsU_def, Matrix.zero_mul, zero_add,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc _ Ψ₀ (V t j),
        neg_add_cancel_left, Matrix.mul_smul, Matrix.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinnerU t j k, Matrix.mul_smul, Matrix.mul_sub]
      congr 2; dsimp [Vrot]
      rw [Matrix.transpose_mul,
        Matrix.mul_assoc (EV t * V t j) ((V t k)ᵀ * (EV t)ᵀ) (EV t * V t j),
        Matrix.mul_assoc (V t k)ᵀ (EV t)ᵀ (EV t * V t j),
        ← Matrix.mul_assoc (EV t)ᵀ (EV t) (V t j), hEV_orth t, Matrix.one_mul]
      dsimp only [EV]; simp only [Matrix.mul_assoc]; rfl
  · intro t
    have hdU : dsomDiam (Urot t) = dsomDiam (U t) := by
      rw [dsomDiam_def, dsomDiam_def]; congr 1; ext p; dsimp [Urot]; rw [← Matrix.mul_sub]
      exact Matrix.frobenius_norm_unitary_mul
        ⟨EU t, Matrix.specialUnitaryGroup_le_unitaryGroup (hEU_so t)⟩ _
    have hdV : dsomDiam (Vrot t) = dsomDiam (V t) := by
      rw [dsomDiam_def, dsomDiam_def]; congr 1; ext p; dsimp [Vrot]; rw [← Matrix.mul_sub]
      exact Matrix.frobenius_norm_unitary_mul
        ⟨EV t, Matrix.specialUnitaryGroup_le_unitaryGroup (hEV_so t)⟩ _
    have hsU : dsomSkew (Urot t) = dsomSkew (U t) := by
      rw [dsomSkew_def, dsomSkew_def]; congr 1; ext p; rw [hinnerU t p.1 p.2]
    have hsV : dsomSkew (Vrot t) = dsomSkew (V t) := by
      rw [dsomSkew_def, dsomSkew_def]; congr 1; ext p; rw [hinnerV t p.1 p.2]
    refine ⟨hdU, hdV, hsU, hsV, ?_⟩
    rw [dsomTotalAgg_def, dsomTotalAgg_def, hdU, hdV, hsU, hsV]

/-- Repaired positive root `α_{m, n}` of `f(s) = (2n + 8/3) s^2 + (4n + 9) s - 2m` in
`Eq. (C.5)` / `Eq. (C.9)` (`main.tex` ll. 1821, 1850). -/
noncomputable def dsomAlpha (n m : ℕ) : ℝ :=
  (-(12 * (n : ℝ) + 27) +
    Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
    (4 * (3 * (n : ℝ) + 4))

theorem dsomAlpha_def (n m : ℕ) :
    dsomAlpha n m =
      (-(12 * (n : ℝ) + 27) +
        Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
        (4 * (3 * (n : ℝ) + 4)) := by rfl

theorem dsomAlpha_pos {n m : ℕ} (hm : 1 ≤ m) : 0 < dsomAlpha n m := by
  rw [dsomAlpha_def]
  refine div_pos ?_ (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h1 : (12 * (n : ℝ) + 27) ^ 2 <
      (12 * (n : ℝ) + 27) ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4) := by
    have h2 : 0 < 3 * (n : ℝ) + 4 := by positivity
    nlinarith
  have hsqrt : 12 * (n : ℝ) + 27 <
      Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
    calc 12 * (n : ℝ) + 27 = Real.sqrt ((12 * (n : ℝ) + 27) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < _ := Real.sqrt_lt_sqrt (by positivity) h1
  linarith

theorem dsomAlpha_quad_eq (n m : ℕ) :
    (2 * (n : ℝ) + 8 / 3) * dsomAlpha n m ^ 2 + (4 * (n : ℝ) + 9) * dsomAlpha n m -
      2 * (m : ℝ) = 0 := by
  set B := 12 * (n : ℝ) + 27
  set A := 4 * (3 * (n : ℝ) + 4)
  have hA : A ≠ 0 := by positivity
  have hdisc : 0 ≤ B ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4) := by positivity
  have hs : A * dsomAlpha n m + B = Real.sqrt (B ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
    rw [dsomAlpha_def]
    change A * ((-B + Real.sqrt (B ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4))) / A) + B = _
    rw [mul_div_cancel₀ _ hA]; ring
  have hsq := congrArg (· ^ 2) hs
  rw [Real.sq_sqrt hdisc] at hsq
  have hid : 24 * (3 * (n : ℝ) + 4) *
      ((2 * (n : ℝ) + 8 / 3) * dsomAlpha n m ^ 2 + (4 * (n : ℝ) + 9) * dsomAlpha n m -
        2 * (m : ℝ)) =
      (A * dsomAlpha n m + B) ^ 2 - (B ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
    dsimp [A, B]; ring
  have h0 : 24 * (3 * (n : ℝ) + 4) *
      ((2 * (n : ℝ) + 8 / 3) * dsomAlpha n m ^ 2 + (4 * (n : ℝ) + 9) * dsomAlpha n m -
        2 * (m : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · have hpos : 0 < 24 * (3 * (n : ℝ) + 4) := by positivity
    linarith
  · exact h

/-- `Eq. (C.8)` (`main.tex` l. 1846): along any homogeneous zero-frequency DSOM trajectory with
`0 ≤ κ` and `|m| ≤ |n|`, `L(t) = dsomTotalAgg (U t) (V t)` has right-hand derivative bounded by
`-2 κ |m| L + κ (4 |n| + 9) L^2 + κ (2 |n| + 8 / 3) L^3`. -/
theorem dsom_homog_totalAgg_hasDerivWithinAt [NeZero N] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {κ : ℝ} (hκ : 0 ≤ κ) (hmn : Fintype.card m ≤ Fintype.card n)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dsomTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ -2 * κ * (Fintype.card m : ℝ) * dsomTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dsomTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dsomTotalAgg (U t) (V t) ^ 3 := by
  have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
  have hH0 : (fun _ : Fin N ↦ Complex.I • realToComplexMat (0 : Matrix n n ℝ)) = fun _ ↦ 0 := by
    ext; simp
  have hG0 : (fun _ : Fin N ↦ Complex.I • realToComplexMat (0 : Matrix m m ℝ)) = fun _ ↦ 0 := by
    ext; simp
  rw [hH0, hG0] at hdum
  have hDH0 : dmFreqDiam (fun _ : Fin N ↦ (0 : Matrix n n ℂ)) = 0 := by
    rw [dmFreqDiam_def]; apply le_antisymm
    · rw [Finset.sup'_le_iff]; simp
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (by simp)
  have hDG0 : dmFreqDiam (fun _ : Fin N ↦ (0 : Matrix m m ℂ)) = 0 := by
    rw [dmFreqDiam_def]; apply le_antisymm
    · rw [Finset.sup'_le_iff]; simp
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (by simp)
  obtain ⟨dL, hdL, hle⟩ := symm_hetero_dmTotalAgg_hasDerivWithinAt hκ hmn
    (by rw [hDG0, hDH0]) hdum ht
    (fun a b ↦ realToComplexMat_inner_comm (U t a) (U t b))
    (fun a b ↦ realToComplexMat_inner_comm (V t a) (V t b))
  have hcongr : (fun s ↦ dmTotalAgg (fun j ↦ realToComplexMat (U s j))
      (fun j ↦ realToComplexMat (V s j))) = fun s ↦ dsomTotalAgg (U s) (V s) :=
    funext fun s ↦ dmTotalAgg_realToComplexMat (U s) (V s)
  rw [hcongr] at hdL
  rw [dmTotalAgg_realToComplexMat, hDH0, mul_zero] at hle
  exact ⟨dL, hdL, by linarith⟩

theorem continuousOn_dsomTotalAgg [NeZero N] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) :
    ContinuousOn (fun t ↦ dsomTotalAgg (U t) (V t)) (Set.Ici 0) := by
  have hcU : ContinuousOn U (Set.Ici 0) := fun t ht ↦ (hUV.2.2.2.2 t ht).1.continuousWithinAt
  have hcV : ContinuousOn V (Set.Ici 0) := fun t ht ↦ (hUV.2.2.2.2 t ht).2.continuousWithinAt
  have hcDU : ContinuousOn (fun t ↦ dsomDiam (U t)) (Set.Ici 0) := by
    simp only [dsomDiam_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      (((continuous_apply p.1).comp_continuousOn hcU).sub
        ((continuous_apply p.2).comp_continuousOn hcU)).norm
  have hcDV : ContinuousOn (fun t ↦ dsomDiam (V t)) (Set.Ici 0) := by
    simp only [dsomDiam_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      (((continuous_apply p.1).comp_continuousOn hcV).sub
        ((continuous_apply p.2).comp_continuousOn hcV)).norm
  have hcSU : ContinuousOn (fun t ↦ dsomSkew (U t)) (Set.Ici 0) := by
    simp only [dsomSkew_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      (continuousOn_const.sub
        (((continuous_apply p.1).comp_continuousOn hcU).inner
          ((continuous_apply p.2).comp_continuousOn hcU))).abs
  have hcSV : ContinuousOn (fun t ↦ dsomSkew (V t)) (Set.Ici 0) := by
    simp only [dsomSkew_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      (continuousOn_const.sub
        (((continuous_apply p.1).comp_continuousOn hcV).inner
          ((continuous_apply p.2).comp_continuousOn hcV))).abs
  simp only [dsomTotalAgg_def]
  exact (((hcDU.add hcDV).add hcSU).add hcSV)

/-- Repaired `Theorem C.1` (`main.tex:1818–1827`): for any homogeneous zero-frequency DSOM
trajectory on `SO(n) × SO(m)` with `0 < κ`, `1 ≤ |m| ≤ |n|`, and
`dsomTotalAgg (U 0) (V 0) < dsomAlpha |n| |m|`, the total aggregation functional `L(t)` decays
exponentially to `0`, and `(U, V)` exhibits complete aggregation. -/
theorem repaired_theoremC_1_complete_aggregation [NeZero N] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {κ : ℝ} (hκ : 0 < κ) (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V)
    (hL0 : dsomTotalAgg (U 0) (V 0) < dsomAlpha (Fintype.card n) (Fintype.card m)) :
    ∃ μ > 0, (∀ t ≥ 0, dsomTotalAgg (U t) (V t) ≤
        dsomTotalAgg (U 0) (V 0) * Real.exp (-μ * t)) ∧
      Tendsto (fun t ↦ dsomTotalAgg (U t) (V t)) atTop (nhds 0) ∧
      ExhibitsDSOMCompleteAggregation U V := by
  let α := dsomAlpha (Fintype.card n) (Fintype.card m)
  have hα_pos : 0 < α := dsomAlpha_pos hm
  have hL_nn : ∀ t, 0 ≤ dsomTotalAgg (U t) (V t) := fun t ↦ by
    have h1 : 0 ≤ dsomDiam (U t) := by
      rw [dsomDiam_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
    have h2 : 0 ≤ dsomDiam (V t) := by
      rw [dsomDiam_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
    have h3 : 0 ≤ dsomSkew (U t) := by
      rw [dsomSkew_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
    have h4 : 0 ≤ dsomSkew (V t) := by
      rw [dsomSkew_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
    rw [dsomTotalAgg_def]; linarith
  let B := max (dsomTotalAgg (U 0) (V 0)) (α / 2)
  have hB_pos : 0 < B := (half_pos hα_pos).trans_le (le_max_right _ _)
  have hB_lt_α : B < α := max_lt hL0 (half_lt_self hα_pos)
  have hL0_le_B : dsomTotalAgg (U 0) (V 0) ≤ B := le_max_left _ _
  let f : ℝ → ℝ := fun s ↦
    (2 * (Fintype.card n : ℝ) + 8 / 3) * s ^ 2 +
      (4 * (Fintype.card n : ℝ) + 9) * s - 2 * (Fintype.card m : ℝ)
  have hfα : f α = 0 := dsomAlpha_quad_eq (Fintype.card n) (Fintype.card m)
  have hfB_neg : f B < 0 := by
    have hlt : f B < f α := by
      dsimp [f]
      have hsq : B ^ 2 < α ^ 2 := pow_lt_pow_left₀ hB_lt_α hB_pos.le two_ne_zero
      have ha : 0 < 2 * (Fintype.card n : ℝ) + 8 / 3 := by positivity
      have hb : 0 < 4 * (Fintype.card n : ℝ) + 9 := by positivity
      nlinarith
    linarith
  let μ := -κ * f B
  have hμ_pos : 0 < μ := by dsimp [μ]; nlinarith
  have hd_ex : ∀ t ∈ Set.Ici (0 : ℝ), ∃ dL : ℝ,
      HasDerivWithinAt (fun s ↦ dsomTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ κ * dsomTotalAgg (U t) (V t) * f (dsomTotalAgg (U t) (V t)) := fun t ht ↦ by
    obtain ⟨dL, hdL, hle⟩ := dsom_homog_totalAgg_hasDerivWithinAt hκ.le hmn hUV ht
    refine ⟨dL, hdL, hle.trans_eq (by dsimp [f]; ring)⟩
  let L' : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Ici (0 : ℝ) then Classical.choose (hd_ex t ht) else 0
  have hLd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ dsomTotalAgg (U r) (V r)) (L' s) (Set.Ici s) s := fun s hs ↦ by
    dsimp [L']; simp only [hs, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex s hs)).1
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), dsomTotalAgg (U s) (V s) ≤ B →
      L' s ≤ -μ * dsomTotalAgg (U s) (V s) := fun s hs hLs ↦ by
    dsimp [L']; simp only [hs, ↓reduceDIte]
    have h1 := (Classical.choose_spec (hd_ex s hs)).2
    have hLs_nn := hL_nn s
    have hf_le : f (dsomTotalAgg (U s) (V s)) ≤ f B := by
      dsimp [f]
      have hsq : dsomTotalAgg (U s) (V s) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ hLs_nn hLs 2
      have ha : 0 < 2 * (Fintype.card n : ℝ) + 8 / 3 := by positivity
      have hb : 0 < 4 * (Fintype.card n : ℝ) + 9 := by positivity
      nlinarith
    calc Classical.choose (hd_ex s hs)
        ≤ κ * dsomTotalAgg (U s) (V s) * f (dsomTotalAgg (U s) (V s)) := h1
      _ ≤ κ * dsomTotalAgg (U s) (V s) * f B :=
          mul_le_mul_of_nonneg_left hf_le (mul_nonneg hκ.le hLs_nn)
      _ = -μ * dsomTotalAgg (U s) (V s) := by dsimp [μ]; ring
  have hexp_bound : ∀ t ≥ 0,
      dsomTotalAgg (U t) (V t) ≤ dsomTotalAgg (U 0) (V 0) * Real.exp (-μ * t) := fun t ht ↦ by
    have hb := (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ_pos hB_pos
      (continuousOn_dsomTotalAgg hUV) hLd hL0_le_B hdec ht).2
    simpa using hb
  have htend_exp : Tendsto (fun t : ℝ ↦ dsomTotalAgg (U 0) (V 0) * Real.exp (-μ * t))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ_pos)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (dsomTotalAgg (U 0) (V 0))
  have htend_L : Tendsto (fun t ↦ dsomTotalAgg (U t) (V t)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
      (Eventually.of_forall hL_nn) (Filter.eventually_atTop.mpr ⟨0, hexp_bound⟩)
  refine ⟨μ, hμ_pos, hexp_bound, htend_L, ?_⟩
  rw [exhibitsDSOMCompleteAggregation_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_L
    (Eventually.of_forall fun t ↦
      Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (by positivity))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Finset.sup'_le_iff]; intro p _
  have hdU : ‖U t p.1 - U t p.2‖ ≤ dsomDiam (U t) := by
    rw [dsomDiam_def]; exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U t q.1 - U t q.2‖)
      (Finset.mem_univ p)
  have hdV : ‖V t p.1 - V t p.2‖ ≤ dsomDiam (V t) := by
    rw [dsomDiam_def]; exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖V t q.1 - V t q.2‖)
      (Finset.mem_univ p)
  have hsU : 0 ≤ dsomSkew (U t) := by
    rw [dsomSkew_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
  have hsV : 0 ≤ dsomSkew (V t) := by
    rw [dsomSkew_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
  rw [dsomTotalAgg_def]; linarith

private noncomputable def rotSO3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else if i = 1 ∧ j = 1 then Real.cos θ
    else if i = 2 ∧ j = 2 then 1
    else 0

private lemma rotSO3_mem_specialUnitaryGroup (θ : ℝ) :
    rotSO3 θ ∈ Matrix.specialUnitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotSO3, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ
  · simp only [rotSO3, Matrix.det_fin_three, Matrix.of_apply]
    norm_num
    linear_combination Real.cos_sq_add_sin_sq θ

/-- Concrete non-trivial `SO(3) × SO(2)` witness for Repaired `Theorem C.1`, exhibiting global
`SO(3) × SO(2)` trajectory existence and exponential complete aggregation from non-identical
initial data (`U 0 0 ≠ U 0 1`). -/
theorem dsom_so3_so2_sync_witness :
    ∃ (U : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (V : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
      U 0 0 ≠ U 0 1 ∧
      0 < dsomTotalAgg (U 0) (V 0) ∧
      dsomTotalAgg (U 0) (V 0) < dsomAlpha 3 2 ∧
      ExhibitsDSOMCompleteAggregation U V := by
  have hα_pos : 0 < dsomAlpha 3 2 := dsomAlpha_pos (by norm_num)
  have hcont_rot : Continuous rotSO3 := by
    apply continuous_matrix
    intro i j
    dsimp only [rotSO3, Matrix.of_apply]; split_ifs <;> fun_prop
  let Uinit : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun θ ↦ ![1, rotSO3 θ]
  let Vinit : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
  have hcU : Continuous Uinit := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · simpa [Uinit] using continuous_const
    · simpa [Uinit] using hcont_rot
  have hcL : Continuous (fun θ : ℝ ↦ dsomTotalAgg (Uinit θ) Vinit) := by
    have hcDU : Continuous (fun θ : ℝ ↦ dsomDiam (Uinit θ)) := by
      simp only [dsomDiam_def]
      exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
        (((continuous_apply p.1).comp hcU).sub ((continuous_apply p.2).comp hcU)).norm
    have hcSU : Continuous (fun θ : ℝ ↦ dsomSkew (Uinit θ)) := by
      simp only [dsomSkew_def]
      exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
        (continuous_const.sub
          (((continuous_apply p.1).comp hcU).inner ((continuous_apply p.2).comp hcU))).abs
    simp only [dsomTotalAgg_def]
    exact (((hcDU.add continuous_const).add hcSU).add continuous_const)
  have hrot0 : rotSO3 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotSO3]
  have hL0 : dsomTotalAgg (Uinit 0) Vinit = 0 := by
    have hU0 : Uinit 0 = fun _ ↦ 1 := by ext j i k; fin_cases j <;> simp [Uinit, hrot0]
    have hV0 : Vinit = fun _ ↦ 1 := by ext j i k; fin_cases j <;> simp [Vinit]
    rw [hU0, hV0, dsomTotalAgg_def, dsomDiam_def, dsomDiam_def, dsomSkew_def, dsomSkew_def]
    simp [Fintype.card_fin]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcL.continuousAt (dsomAlpha 3 2) hα_pos
  let θ := min (δ / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hδ) one_pos
  have hθ_lt_pi : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hθ_lt_α : dsomTotalAgg (Uinit θ) Vinit < dsomAlpha 3 2 := by
    have hd : dist θ 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hθ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hb := hball hd
    rw [hL0, Real.dist_0_eq_abs] at hb
    exact (le_abs_self _).trans_lt hb
  have hrot_ne : (1 : Matrix (Fin 3) (Fin 3) ℝ) ≠ rotSO3 θ := by
    intro heq
    have h10 := congrFun (congrFun heq.symm 1) 0
    simp only [rotSO3, Matrix.of_apply, Fin.one_eq_zero_iff,
      ↓reduceIte, and_true, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)] at h10
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne' h10
  obtain ⟨U, V, hU_init, hV_init, hsol, _, _, _⟩ := existsUnique_isDSOMSol
    (Ω := fun _ : Fin 2 ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ ↦ by simp)
    (Ψ := fun _ : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ by simp) 1
    (U₀ := Uinit θ)
    (fun j ↦ by
      fin_cases j
      · simp [Uinit]
      · simpa [Uinit] using rotSO3_mem_specialUnitaryGroup θ)
    (V₀ := Vinit)
    (fun j ↦ by fin_cases j <;> simp [Vinit])
  have hUne : U 0 0 ≠ U 0 1 := by
    rw [hU_init]; simpa [Uinit] using hrot_ne
  have hL0_pos : 0 < dsomTotalAgg (U 0) (V 0) := by
    have hd_pos : 0 < ‖U 0 0 - U 0 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUne)
    have hdU : ‖U 0 0 - U 0 1‖ ≤ dsomDiam (U 0) := by
      rw [dsomDiam_def]
      exact Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖U 0 q.1 - U 0 q.2‖)
        (Finset.mem_univ (0, 1))
    have hdV : 0 ≤ dsomDiam (V 0) := by
      rw [dsomDiam_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    have hsU : 0 ≤ dsomSkew (U 0) := by
      rw [dsomSkew_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (abs_nonneg _)
    have hsV : 0 ≤ dsomSkew (V 0) := by
      rw [dsomSkew_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (abs_nonneg _)
    rw [dsomTotalAgg_def]; linarith
  have hL0_lt : dsomTotalAgg (U 0) (V 0) <
      dsomAlpha (Fintype.card (Fin 3)) (Fintype.card (Fin 2)) := by
    rw [hU_init, hV_init]; simpa [Fintype.card_fin] using hθ_lt_α
  obtain ⟨_, _, _, _, hagg⟩ := repaired_theoremC_1_complete_aggregation
    one_pos (by simp) (by simp) hsol hL0_lt
  exact ⟨U, V, hsol, hUne, hL0_pos, by simpa [Fintype.card_fin] using hL0_lt, hagg⟩

end HomogeneousDSOM

end Papers.arxiv_2103_17029
