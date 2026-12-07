module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Topology.Instances.Matrix

/-!
# Properties of Projective Robustness and Free Projective Robustness (`arXiv:2112.11321v4`)

Formalization of Section 3.1 (Theorem 1, Lemma 2, and Corollary 3) of Bartosz Regula,
*"Tight constraints on probabilistic convertibility of quantum states"* (`arXiv:2112.11321v4`,
<https://arxiv.org/abs/2112.11321>), proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_11321`:

- **Lemma 2 (minimum eigenvalue)**: `minEigenvalue`, `minEigenvalue_nonneg`,
  `minEigenvalue_pos_iff_posDef`, `minEigenvalue_smul_one_le`,
  `exists_pureState_hermTraceInner_eq_minEigenvalue`, `rMax_le_inv_minEigenvalue`,
  `exists_pureState_rMax_eq_inv_minEigenvalue`,
  `exists_isDensityMatrix_rMax_eq_inv_minEigenvalue`, `iSup_rMax_eq_inv_minEigenvalue`.
- **Kronecker monotonicity and tensor powers**: `kronecker_mono`, `tensorPow`, `tensorPow_zero`,
  `tensorPow_posSemidef`, `trace_tensorPow`, `isDensityMatrix_tensorPow`, `tensorPow_smul`,
  `tensorPow_mono`.
- **Theorem 1 (`projRobustness`)**: support (`suppProj_eq_iff_ker_eq`, `rMax_lt_top_iff_ker_le`,
  `projRobustness_lt_top_iff_exists_ker_eq`, `projRobustness_lt_top_iff_exists_suppProj_eq`),
  faithfulness (`robustness_eq_one_iff`, `stdRobustness_eq_one_iff`, `projRobustness_eq_one_iff`),
  sub-multiplicativity (`projRobustness_kronecker_le`, `projRobustness_tensorPow_le_of_pos`,
  `projRobustness_tensorPow_le`), quasiconvexity (`projRobustness_convex_le_max`),
  lower semicontinuity (`isClosed_sublevel_projRobustness`, `projRobustness_le_liminf`), and
  bounds (`projRobustness_le_robustness_mul_rMax`,
  `projRobustness_le_robustness_mul_inv_minEigenvalue`, `projRobustness_le_inv_weight_mul_rMax`).
  Scale invariance (`projRobustness_smul`) and the lower bound
  `robustness_mul_inv_weight_le_projRobustness` live in `Monotones.lean`.
- **Corollary 3 (`freeProjRobustness`)**: faithfulness (`freeProjRobustness_eq_one_iff`),
  quasiconvexity (`freeProjRobustness_convex_le_max`), lower semicontinuity
  (`isClosed_sublevel_freeProjRobustness`, `freeProjRobustness_le_liminf`), and bounds
  (`stdRobustness_mul_inv_weight_le_freeProjRobustness`,
  `freeProjRobustness_le_stdRobustness_mul_rMax`,
  `freeProjRobustness_le_stdRobustness_mul_inv_minEigenvalue`,
  `freeProjRobustness_le_inv_weight_mul_rMaxFree`).
  Scale invariance (`freeProjRobustness_smul`) lives in `Monotones.lean`.

## Source correspondence

`probabilistic_long_quantum.tex`, Section 3.1 (lines 568–724):
Theorem 1 (`\label{thm:proj_properties}`, items (i), (iv)–(viii)), Lemma 2, and Corollary 3
(`\label{cor:projf_properties}`, items (iii)–(vi)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### 1. Minimum Eigenvalue and Worst-Case Max-Relative Entropy -/

section MinEigenvalue

variable {m : Type*} [Fintype m]

private lemma univ_nonempty_of_isDensityMatrix {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (Finset.univ : Finset m).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have htr := hρ.trace
  simp only [Matrix.trace, Matrix.diag_apply, h, Finset.sum_empty] at htr
  exact zero_ne_one htr

variable [DecidableEq m]

/-- Smallest eigenvalue of a Hermitian complex matrix (defaulting to `0` when the matrix is not
Hermitian or the index type is empty). -/
def minEigenvalue (ρ : Matrix m m ℂ) : ℝ :=
  if hρ : ρ.IsHermitian then
    if hne : (Finset.univ : Finset m).Nonempty then Finset.univ.inf' hne hρ.eigenvalues else 0
  else 0

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def (ρ : Matrix m m ℂ) :
    minEigenvalue ρ =
      if hρ : ρ.IsHermitian then
        if hne : (Finset.univ : Finset m).Nonempty then Finset.univ.inf' hne hρ.eigenvalues else 0
      else 0 := rfl

private lemma minEigenvalue_eq_inf' {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (hne : (Finset.univ : Finset m).Nonempty) :
    minEigenvalue ρ = Finset.univ.inf' hne hρ.eigenvalues := by
  rw [minEigenvalue_def]; split_ifs; rfl

/-- Every positive semidefinite complex matrix has nonnegative minimum eigenvalue. -/
theorem minEigenvalue_nonneg {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : 0 ≤ minEigenvalue ρ := by
  rw [minEigenvalue_def]
  split_ifs with h1 h2
  · exact Finset.le_inf' h2 _ fun i _ ↦ hρ.eigenvalues_nonneg i
  · exact le_rfl
  · exact le_rfl

/-- A density matrix has strictly positive minimum eigenvalue iff it is positive definite. -/
theorem minEigenvalue_pos_iff_posDef {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    0 < minEigenvalue ρ ↔ ρ.PosDef := by
  rw [minEigenvalue_eq_inf' hρ.isHermitian (univ_nonempty_of_isDensityMatrix hρ),
    Finset.lt_inf'_iff, hρ.isHermitian.posDef_iff_eigenvalues_pos]
  simp

/-- Every positive semidefinite complex matrix is bounded below by `minEigenvalue ρ • 1` in the
Loewner order. -/
theorem minEigenvalue_smul_one_le {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    minEigenvalue ρ • (1 : Matrix m m ℂ) ≤ ρ := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine algebraMap_le_of_le_spectrum (fun x hx ↦ ?_) hρ.isHermitian.isSelfAdjoint
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [minEigenvalue_eq_inf' hρ.isHermitian ⟨i, Finset.mem_univ i⟩]
  exact Finset.inf'_le hρ.isHermitian.eigenvalues (Finset.mem_univ i)

/-- Every density matrix admits a pure state achieving
`Matrix.hermTraceInner φ ρ = minEigenvalue ρ`. -/
theorem exists_pureState_hermTraceInner_eq_minEigenvalue {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ φ : Matrix m m ℂ, IsPureState φ ∧ Matrix.hermTraceInner φ ρ = minEigenvalue ρ := by
  have hne := univ_nonempty_of_isDensityMatrix hρ
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne hρ.isHermitian.eigenvalues
  refine ⟨pureState (hρ.isHermitian.eigenvectorBasis i),
    ⟨hρ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis.orthonormal.1 i, rfl⟩, ?_⟩
  rw [minEigenvalue_eq_inf' hρ.isHermitian hne, hi, hermTraceInner_pureState_left,
    hρ.isHermitian.eigenvalues_eq i]
  rfl

/-- For any two density matrices `ρ` and `ω`, `rMax ω ρ` is bounded above by the reciprocal of the
minimum eigenvalue of `ρ`. -/
theorem rMax_le_inv_minEigenvalue {ρ ω : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hω : ω.IsDensityMatrix) :
    rMax ω ρ ≤ (ENNReal.ofReal (minEigenvalue ρ))⁻¹ := by
  rcases eq_or_lt_of_le (minEigenvalue_nonneg hρ.posSemidef) with hzero | hpos
  · rw [← hzero, ENNReal.ofReal_zero, ENNReal.inv_zero]; exact le_top
  · have h1 : (1 : Matrix m m ℂ) ≤ (minEigenvalue ρ)⁻¹ • ρ := by
      rw [Matrix.le_iff]
      have hsub := (Matrix.le_iff.mp (minEigenvalue_smul_one_le hρ.posSemidef)).smul
        (inv_nonneg.mpr hpos.le)
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hsub
    rw [← ENNReal.ofReal_inv_of_pos hpos]
    exact rMax_le_of_le (inv_nonneg.mpr hpos.le) ((isDensityMatrix_le_one hω).trans h1)

/-- The reciprocal minimum eigenvalue bound `(ENNReal.ofReal (minEigenvalue ρ))⁻¹` on `rMax ω ρ` is
attained by a pure state `ω`. -/
theorem exists_pureState_rMax_eq_inv_minEigenvalue {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ ω : Matrix m m ℂ, IsPureState ω ∧ rMax ω ρ = (ENNReal.ofReal (minEigenvalue ρ))⁻¹ := by
  obtain ⟨φ, hφ, hinner⟩ := exists_pureState_hermTraceInner_eq_minEigenvalue hρ
  refine ⟨φ, hφ, le_antisymm (rMax_le_inv_minEigenvalue hρ hφ.isDensityMatrix) ?_⟩
  rw [le_rMax_iff]
  intro c _ hle
  have hnn : 0 ≤ Matrix.hermTraceInner φ (c • ρ - φ) :=
    hφ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hle)
  have hself : Matrix.hermTraceInner φ φ = 1 := by
    rw [Matrix.hermTraceInner_def, hφ.mul_self, hφ.isDensityMatrix.trace, Complex.one_re]
  rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right, hinner, hself] at hnn
  rcases eq_or_lt_of_le (minEigenvalue_nonneg hρ.posSemidef) with hzero | hpos
  · rw [← hzero, mul_zero] at hnn; linarith
  · rw [← ENNReal.ofReal_inv_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hpos).mpr (by linarith))

/-- Attainment of the supremum `⨆ ω, rMax ω ρ = (ENNReal.ofReal (minEigenvalue ρ))⁻¹` by a density
matrix `ω`. -/
theorem exists_isDensityMatrix_rMax_eq_inv_minEigenvalue {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ ω : Matrix m m ℂ, ω.IsDensityMatrix ∧ rMax ω ρ = (ENNReal.ofReal (minEigenvalue ρ))⁻¹ :=
  let ⟨ω, hω, heq⟩ := exists_pureState_rMax_eq_inv_minEigenvalue hρ
  ⟨ω, hω.isDensityMatrix, heq⟩

/-- Maximum of `rMax ω ρ` over all density matrices `ω` equals the inverse of the smallest
eigenvalue of `ρ`. -/
theorem iSup_rMax_eq_inv_minEigenvalue {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (⨆ ω ∈ {ω : Matrix m m ℂ | ω.IsDensityMatrix}, rMax ω ρ) =
      (ENNReal.ofReal (minEigenvalue ρ))⁻¹ := by
  obtain ⟨ω₀, hω₀, heq⟩ := exists_isDensityMatrix_rMax_eq_inv_minEigenvalue hρ
  exact le_antisymm (iSup₂_le fun _ hω ↦ rMax_le_inv_minEigenvalue hρ hω)
    (heq.symm.trans_le (le_iSup₂_of_le ω₀ hω₀ le_rfl))

end MinEigenvalue

/-! ### 2. Kronecker Monotonicity and Tensor Powers -/

section KroneckerAndTensorPow

/-- Monotonicity of the Kronecker product on positive semidefinite complex matrices with respect to
the Loewner order. -/
theorem kronecker_mono {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    {A₁ B₁ : Matrix m₁ m₁ ℂ} {A₂ B₂ : Matrix m₂ m₂ ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) :
    Matrix.kronecker A₁ A₂ ≤ Matrix.kronecker B₁ B₂ := by
  rw [Matrix.le_iff]
  have hB₂ : B₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA₂.nonneg.trans h₂)
  have hdecomp : Matrix.kronecker B₁ B₂ - Matrix.kronecker A₁ A₂ =
      Matrix.kronecker A₁ (B₂ - A₂) + Matrix.kronecker (B₁ - A₁) B₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker, Matrix.kronecker_apply]; ring
  rw [hdecomp]
  exact (hA₁.kronecker (Matrix.le_iff.mp h₂)).add ((Matrix.le_iff.mp h₁).kronecker hB₂)

/-- The `n`-fold Kronecker tensor power `ρ^{⊗ n}` on `Fin n → m`. -/
def tensorPow {m : Type*} (n : ℕ) (ρ : Matrix m m ℂ) : Matrix (Fin n → m) (Fin n → m) ℂ :=
  fun i j ↦ ∏ k : Fin n, ρ (i k) (j k)

/-- Definitional unfolding of `tensorPow`. -/
theorem tensorPow_def {m : Type*} (n : ℕ) (ρ : Matrix m m ℂ) :
    tensorPow n ρ = fun i j ↦ ∏ k : Fin n, ρ (i k) (j k) := rfl

/-- Entrywise evaluation of `tensorPow`. -/
@[simp, grind =]
theorem tensorPow_apply {m : Type*} (n : ℕ) (ρ : Matrix m m ℂ) (i j : Fin n → m) :
    tensorPow n ρ i j = ∏ k : Fin n, ρ (i k) (j k) := rfl

/-- The zeroth tensor power of any matrix is the identity matrix on `Fin 0 → m`. -/
theorem tensorPow_zero {m : Type*} (ρ : Matrix m m ℂ) : tensorPow 0 ρ = 1 := by
  ext i j; simp [Subsingleton.elim i j, Matrix.one_apply]

private lemma tensorPow_succ_eq_submatrix {m : Type*} (n : ℕ) (ρ : Matrix m m ℂ) :
    tensorPow (n + 1) ρ =
      (Matrix.kronecker ρ (tensorPow n ρ)).submatrix
        (fun i : Fin (n + 1) → m ↦ (i 0, i ∘ Fin.succ))
        (fun i : Fin (n + 1) → m ↦ (i 0, i ∘ Fin.succ)) := by
  ext i j
  simp only [tensorPow_apply, Matrix.submatrix_apply, Matrix.kronecker, Matrix.kronecker_apply,
    Function.comp_apply, Fin.prod_univ_succ]

/-- Every tensor power of a positive semidefinite complex matrix is positive semidefinite. -/
theorem tensorPow_posSemidef {m : Type*} [Finite m] (n : ℕ) {ρ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) : (tensorPow n ρ).PosSemidef := by
  induction n with
  | zero => rw [tensorPow_zero]; exact Matrix.PosSemidef.one
  | succ n ih => rw [tensorPow_succ_eq_submatrix]; exact (hρ.kronecker ih).submatrix _

/-- The trace of an `n`-fold tensor power equals the `n`-th power of the trace. -/
theorem trace_tensorPow {m : Type*} [Fintype m] (n : ℕ) (ρ : Matrix m m ℂ) :
    (tensorPow n ρ).trace = ρ.trace ^ n := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, tensorPow_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : m) ↦ ρ x x), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Every tensor power of a density matrix is a density matrix. -/
theorem isDensityMatrix_tensorPow {m : Type*} [Fintype m] (n : ℕ)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : (tensorPow n ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨tensorPow_posSemidef n hρ.posSemidef, by rw [trace_tensorPow, hρ.trace, one_pow]⟩

/-- Scalar homogeneity of `tensorPow` under real scalar multiplication. -/
theorem tensorPow_smul {m : Type*} (n : ℕ) (c : ℝ) (ρ : Matrix m m ℂ) :
    tensorPow n (c • ρ) = (c ^ n) • tensorPow n ρ := by
  ext i j
  simp only [tensorPow_apply, Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]

/-- Monotonicity of `tensorPow` on positive semidefinite complex matrices in the Loewner order. -/
theorem tensorPow_mono {m : Type*} [Finite m] (n : ℕ) {ρ σ : Matrix m m ℂ}
    (hρ : 0 ≤ ρ) (hle : ρ ≤ σ) : tensorPow n ρ ≤ tensorPow n σ := by
  have hρ_psd : ρ.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hρ
  induction n with
  | zero => rw [tensorPow_zero, tensorPow_zero]
  | succ n ih =>
    rw [Matrix.le_iff, tensorPow_succ_eq_submatrix, tensorPow_succ_eq_submatrix]
    have hstep := kronecker_mono hρ_psd (tensorPow_posSemidef n hρ_psd) hle ih
    exact (Matrix.le_iff.mp hstep).submatrix _

end KroneckerAndTensorPow

/-! ### 3. Shared Cone-Sandwich Helpers for Quasiconvexity and Lower Semicontinuity -/

section ConeHelpers

variable {m : Type*}

private lemma eq_of_isDensityMatrix_le [Fintype m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hle : ρ ≤ σ) : ρ = σ := by
  classical
  have hsub_tr : (σ - ρ).trace = 0 := by rw [Matrix.trace_sub, hσ.trace, hρ.trace, sub_self]
  exact (sub_eq_zero.mp ((Matrix.le_iff.mp hle).trace_eq_zero_iff.mp hsub_tr)).symm

private lemma isDensityMatrix_convex_comb [Fintype m] {ρ ω : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hω : ω.IsDensityMatrix) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • ρ + (1 - t) • ω).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨(hρ.posSemidef.smul ht0).add (hω.posSemidef.smul (sub_nonneg.mpr ht1)), by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.trace, hω.trace,
        Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add,
        add_sub_cancel, Complex.ofReal_one]⟩

private lemma smul_le_smul_of_posSemidef {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : a • ρ ≤ b • ρ := by
  rw [Matrix.le_iff, ← sub_smul]; exact hρ.smul (sub_nonneg.mpr hab)

private lemma cone_quasiconvex [Fintype m] {F K : Set (Matrix m m ℂ)}
    (hF_conv : Convex ℝ F) (hK_conv : Convex ℝ K) {val : Matrix m m ℂ → ℝ≥0∞}
    (hform : ∀ τ, τ.IsDensityMatrix →
      val τ = sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, X - τ ∈ K ∧ X ≤ γ • τ})
    (hwit : ∀ τ, τ.IsDensityMatrix → val τ < ⊤ →
      ∃ γ : ℝ, 0 ≤ γ ∧ ENNReal.ofReal γ = val τ ∧
        ∃ X ∈ freeCone F, X - τ ∈ K ∧ X ≤ γ • τ)
    {ρ ω : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hω : ω.IsDensityMatrix)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    val (t • ρ + (1 - t) • ω) ≤ max (val ρ) (val ω) := by
  rcases eq_or_ne (val ρ) ⊤ with htop1 | hntop1
  · rw [htop1]; exact le_trans le_top (le_max_left _ _)
  rcases eq_or_ne (val ω) ⊤ with htop2 | hntop2
  · rw [htop2]; exact le_trans le_top (le_max_right _ _)
  obtain ⟨c₁, hc₁, heq₁, X₁, hX₁_cone, hX₁_K, hX₁_le⟩ :=
    hwit ρ hρ (lt_top_iff_ne_top.mpr hntop1)
  obtain ⟨c₂, hc₂, heq₂, X₂, hX₂_cone, hX₂_K, hX₂_le⟩ :=
    hwit ω hω (lt_top_iff_ne_top.mpr hntop2)
  set γ : ℝ := max c₁ c₂
  have hY_cone : t • X₁ + (1 - t) • X₂ ∈ freeCone F :=
    (convex_freeCone hF_conv) hX₁_cone hX₂_cone ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  have hY_K : t • X₁ + (1 - t) • X₂ - (t • ρ + (1 - t) • ω) ∈ K := by
    have heq : t • X₁ + (1 - t) • X₂ - (t • ρ + (1 - t) • ω) =
        t • (X₁ - ρ) + (1 - t) • (X₂ - ω) := by rw [smul_sub, smul_sub]; abel
    rw [heq]; exact hK_conv hX₁_K hX₂_K ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  have hY_le : t • X₁ + (1 - t) • X₂ ≤ γ • (t • ρ + (1 - t) • ω) := by
    calc t • X₁ + (1 - t) • X₂
        ≤ t • (γ • ρ) + (1 - t) • (γ • ω) :=
          add_le_add
            (smul_le_smul_of_nonneg_left
              (hX₁_le.trans (smul_le_smul_of_posSemidef hρ.posSemidef (le_max_left _ _))) ht0)
            (smul_le_smul_of_nonneg_left
              (hX₂_le.trans (smul_le_smul_of_posSemidef hω.posSemidef (le_max_right _ _)))
              (sub_nonneg.mpr ht1))
      _ = γ • (t • ρ + (1 - t) • ω) := by
          rw [smul_add, smul_comm t γ ρ, smul_comm (1 - t) γ ω]
  rw [hform _ (isDensityMatrix_convex_comb hρ hω ht0 ht1)]
  calc sInf {r : ℝ≥0∞ | ∃ c : ℝ, 0 ≤ c ∧ r = ENNReal.ofReal c ∧
          ∃ X ∈ freeCone F, X - (t • ρ + (1 - t) • ω) ∈ K ∧
            X ≤ c • (t • ρ + (1 - t) • ω)}
      ≤ ENNReal.ofReal γ :=
        sInf_le ⟨γ, hc₁.trans (le_max_left _ _), rfl, _, hY_cone, hY_K, hY_le⟩
    _ = max (ENNReal.ofReal c₁) (ENNReal.ofReal c₂) := ENNReal.ofReal_mono.map_max
    _ = max (val ρ) (val ω) := by rw [heq₁, heq₂]

private lemma isClosed_sublevel_of_cone [Fintype m] {F K : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) (hK_psd : ∀ A ∈ K, A.PosSemidef) (hK_closed : IsClosed K)
    {val : Matrix m m ℂ → ℝ≥0∞} (hone : ∀ τ, τ.IsDensityMatrix → 1 ≤ val τ)
    (hform : ∀ τ, τ.IsDensityMatrix →
      val τ = sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, X - τ ∈ K ∧ X ≤ γ • τ})
    (hwit : ∀ τ, τ.IsDensityMatrix → val τ < ⊤ →
      ∃ γ : ℝ, 0 ≤ γ ∧ ENNReal.ofReal γ = val τ ∧
        ∃ X ∈ freeCone F, X - τ ∈ K ∧ X ≤ γ • τ)
    (γ : ℝ) :
    IsClosed {ρ : Matrix m m ℂ | ρ.IsDensityMatrix ∧ val ρ ≤ ENNReal.ofReal γ} := by
  classical
  refine isSeqClosed_iff_isClosed.mp fun ρ_seq ρ hmem hlim ↦ ?_
  have hρ_dm : ρ.IsDensityMatrix := (isCompact_setOf_isDensityMatrix m).isClosed.mem_of_tendsto
    hlim (Filter.Eventually.of_forall fun n ↦ (hmem n).1)
  have hγ_nn : 0 ≤ γ :=
    le_trans zero_le_one (ENNReal.one_le_ofReal.mp ((hone _ (hmem 0).1).trans (hmem 0).2))
  have hex : ∀ n, ∃ X ∈ freeCone F, X - ρ_seq n ∈ K ∧ X ≤ γ • ρ_seq n := fun n ↦ by
    obtain ⟨c, -, heq, X, hX_cone, hX_K, hX_le⟩ :=
      hwit _ (hmem n).1 ((hmem n).2.trans_lt ENNReal.ofReal_lt_top)
    exact ⟨X, hX_cone, hX_K, hX_le.trans (smul_le_smul_of_posSemidef (hmem n).1.posSemidef
      ((ENNReal.ofReal_le_ofReal_iff hγ_nn).mp (heq.trans_le (hmem n).2)))⟩
  choose X hX_cone hX_K hX_le using hex
  have hX_mem : ∀ n, X n ∈ Set.Icc (0 : Matrix m m ℂ) (γ • (1 : Matrix m m ℂ)) := fun n ↦
    ⟨(hmem n).1.posSemidef.nonneg.trans (Matrix.le_iff.mpr (hK_psd _ (hX_K n))),
      (hX_le n).trans (smul_le_smul_of_nonneg_left (isDensityMatrix_le_one (hmem n).1) hγ_nn)⟩
  obtain ⟨X₀, -, φ, hφ, hX_lim⟩ := isCompact_Icc.tendsto_subseq hX_mem
  have hρ_sub : Tendsto (ρ_seq ∘ φ) atTop (𝓝 ρ) := hlim.comp hφ.tendsto_atTop
  refine ⟨hρ_dm, ?_⟩
  rw [hform ρ hρ_dm]
  exact sInf_le ⟨γ, hγ_nn, rfl, X₀,
    (isClosed_freeCone hF.1 hF.isClosed).mem_of_tendsto hX_lim
      (Filter.Eventually.of_forall fun n ↦ hX_cone (φ n)),
    hK_closed.mem_of_tendsto (hX_lim.sub hρ_sub)
      (Filter.Eventually.of_forall fun n ↦ hX_K (φ n)),
    le_of_tendsto_of_tendsto hX_lim (hρ_sub.const_smul γ)
      (Filter.Eventually.of_forall fun n ↦ hX_le (φ n))⟩

private lemma le_liminf_of_isClosed_sublevel [Fintype m] {f : Matrix m m ℂ → ℝ≥0∞}
    (hclosed : ∀ γ : ℝ, IsClosed {ω : Matrix m m ℂ | ω.IsDensityMatrix ∧ f ω ≤ ENNReal.ofReal γ})
    {ρ_seq : ℕ → Matrix m m ℂ} (hseq : ∀ n, (ρ_seq n).IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hlim : Tendsto ρ_seq atTop (𝓝 ρ)) :
    f ρ ≤ Filter.liminf (fun n ↦ f (ρ_seq n)) atTop := by
  set L : ℝ≥0∞ := Filter.liminf (fun n ↦ f (ρ_seq n)) atTop
  rcases eq_or_ne L ⊤ with htop | hntop
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hadd : ENNReal.ofReal (L.toReal + (ε : ℝ)) = L + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hε).le,
        ENNReal.ofReal_toReal hntop, ENNReal.ofReal_coe_nnreal]
    have hfreq : ∃ᶠ n in atTop, f (ρ_seq n) < ENNReal.ofReal (L.toReal + (ε : ℝ)) :=
      Filter.frequently_lt_of_liminf_lt
        (h := hadd ▸ ENNReal.lt_add_right hntop (ENNReal.coe_ne_zero.mpr hε.ne'))
    exact ((hclosed (L.toReal + (ε : ℝ))).mem_of_frequently_of_tendsto
      (hfreq.mono fun n hn ↦ ⟨hseq n, hn.le⟩) hlim).2.trans_eq hadd

end ConeHelpers

/-! ### 4. Properties of Projective Robustness -/

section ProjectiveProperties

variable {m : Type*}

private lemma nonempty_of_projRobustness_lt_top {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ}
    (hlt : projRobustness F ρ < ⊤) : F.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [projRobustness_def, h] at hlt

private lemma projRobustness_cone_witness [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hlt : projRobustness F ρ < ⊤) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ENNReal.ofReal γ = projRobustness F ρ ∧
      ∃ X ∈ freeCone F, X - ρ ∈ {A : Matrix m m ℂ | A.PosSemidef} ∧ X ≤ γ • ρ := by
  obtain ⟨σ, hσ, lam, mu, hlam, hmu, heq, h1, h2⟩ :=
    exists_projRobustness_witness_of_lt_top hF.1 hF.isClosed
      (nonempty_of_projRobustness_lt_top hlt) hρ hlt
  refine ⟨lam * mu, mul_nonneg hlam hmu, heq, lam • σ,
    mem_freeCone_iff.mpr ⟨lam, hlam, σ, hσ, rfl⟩, Matrix.le_iff.mp h1, ?_⟩
  have h := (Matrix.le_iff.mp h2).smul hlam
  rw [smul_sub, smul_smul] at h; exact Matrix.le_iff.mpr h

/-- Two Hermitian matrices have the same support projection iff they have the same kernel. -/
theorem suppProj_eq_iff_ker_eq [Fintype m] [DecidableEq m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    suppProj σ = suppProj ρ ↔ LinearMap.ker σ.mulVecLin = LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h ↦ le_antisymm
    ((suppProj_mul_eq_iff_ker_le hσ hρ).mp (by rw [h, suppProj_mul hρ]))
    ((suppProj_mul_eq_iff_ker_le hρ hσ).mp (by rw [← h, suppProj_mul hσ])), fun hker ↦ ?_⟩
  have h1 : suppProj σ * suppProj ρ = suppProj ρ :=
    (suppProj_mul_eq_iff_ker_le hσ (suppProj_isHermitian ρ)).mpr (hker.symm ▸
      (suppProj_mul_eq_iff_ker_le hρ (suppProj_isHermitian ρ)).mp (suppProj_mul_self ρ))
  have h2 : suppProj ρ * suppProj σ = suppProj σ :=
    (suppProj_mul_eq_iff_ker_le hρ (suppProj_isHermitian σ)).mpr (hker ▸
      (suppProj_mul_eq_iff_ker_le hσ (suppProj_isHermitian σ)).mp (suppProj_mul_self σ))
  have h1' := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, (suppProj_isHermitian ρ).eq, (suppProj_isHermitian σ).eq] at h1'
  exact h2.symm.trans h1'

/-- For density matrices `ρ` and `σ`, `rMax ρ σ < ⊤` iff `ker σ ≤ ker ρ`. -/
theorem rMax_lt_top_iff_ker_le [Fintype m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    rMax ρ σ < ⊤ ↔ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  rw [← exists_pos_smul_ge_iff_ker_le hσ.posSemidef hρ.posSemidef]
  refine ⟨fun hlt ↦ ?_, fun ⟨c, hc, hle⟩ ↦ (rMax_le_of_le hc.le hle).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨c, hc, -, hle⟩ := exists_le_of_rMax_lt_top hlt
  refine ⟨c, lt_of_le_of_ne hc ?_, hle⟩
  rintro rfl; rw [zero_smul] at hle
  have htr : 0 ≤ ((0 : Matrix m m ℂ) - ρ).trace.re :=
    (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hle).trace_nonneg).1
  rw [zero_sub, Matrix.trace_neg, Complex.neg_re, hρ.trace, Complex.one_re] at htr; linarith

/-- Projective robustness of a density matrix `ρ` is finite iff `F` contains a state with the same
kernel as `ρ`. -/
theorem projRobustness_lt_top_iff_exists_ker_eq [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F ρ < ⊤ ↔ ∃ σ ∈ F, LinearMap.ker σ.mulVecLin = LinearMap.ker ρ.mulVecLin := by
  rw [projRobustness_def]
  simp only [iInf_lt_iff, exists_prop]
  refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ ?_
  have hσ_dm := hF.isDensityMatrix hσ
  have hne1 : rMax ρ σ ≠ 0 := (zero_lt_one.trans_le (one_le_rMax hρ hσ_dm)).ne'
  have hne2 : rMax σ ρ ≠ 0 := (zero_lt_one.trans_le (one_le_rMax hσ_dm hρ)).ne'
  rw [ENNReal.mul_lt_top_iff]
  simp only [hne1, hne2, or_false, rMax_lt_top_iff_ker_le hρ hσ_dm,
    rMax_lt_top_iff_ker_le hσ_dm hρ, le_antisymm_iff]

/-- Projective robustness of a density matrix `ρ` is finite iff `F` contains a state with the same
support projection as `ρ`. -/
theorem projRobustness_lt_top_iff_exists_suppProj_eq [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F ρ < ⊤ ↔ ∃ σ ∈ F, suppProj σ = suppProj ρ := by
  rw [projRobustness_lt_top_iff_exists_ker_eq hF hρ]
  exact exists_congr fun σ ↦ and_congr_right fun hσ ↦
    (suppProj_eq_iff_ker_eq hρ.isHermitian (hF.isDensityMatrix hσ).isHermitian).symm

/-- Faithfulness of generalised robustness on a resource set: `robustness F ρ = 1 ↔ ρ ∈ F`. -/
theorem robustness_eq_one_iff [Fintype m] {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : robustness F ρ = 1 ↔ ρ ∈ F := by
  refine ⟨fun h1 ↦ ?_, robustness_eq_one_of_mem hF.1⟩
  have hne : F.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [robustness_def, h] at h1
  obtain ⟨σ, hσ, hopt⟩ := exists_robustness_eq hF.1 hF.isClosed hne ρ
  obtain ⟨c, hc, hceq, hle⟩ :=
    exists_le_of_rMax_lt_top (by rw [← hopt, h1]; exact ENNReal.one_lt_top)
  have hc1 : c = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff hc zero_le_one).mp (by rw [hceq, ← hopt, h1, ENNReal.ofReal_one])
  rw [hc1, one_smul] at hle
  rwa [eq_of_isDensityMatrix_le hρ (hF.isDensityMatrix hσ) hle]

/-- Faithfulness of standard robustness on a resource set: `stdRobustness F ρ = 1 ↔ ρ ∈ F`. -/
theorem stdRobustness_eq_one_iff [Fintype m] {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : stdRobustness F ρ = 1 ↔ ρ ∈ F :=
  ⟨fun h1 ↦ (robustness_eq_one_iff hF hρ).mp
    (le_antisymm ((robustness_le_stdRobustness hF.1 ρ).trans_eq h1) (one_le_robustness hF.1 hρ)),
    stdRobustness_eq_one_of_mem hF.1⟩

/-- Faithfulness of projective robustness on a resource set: `projRobustness F ρ = 1 ↔ ρ ∈ F`. -/
theorem projRobustness_eq_one_iff [Fintype m] {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : projRobustness F ρ = 1 ↔ ρ ∈ F := by
  refine ⟨fun h1 ↦ (robustness_eq_one_iff hF hρ).mp ?_, projRobustness_eq_one_of_mem hF.1⟩
  have hle : robustness F ρ ≤ projRobustness F ρ := calc
    robustness F ρ = robustness F ρ * 1 := (mul_one _).symm
    _ ≤ robustness F ρ * (weight F ρ)⁻¹ :=
        mul_le_mul' le_rfl (ENNReal.one_le_inv.mpr (weight_le_one hF.1 hρ))
    _ ≤ projRobustness F ρ := robustness_mul_inv_weight_le_projRobustness F ρ
  exact le_antisymm (hle.trans_eq h1) (one_le_robustness hF.1 hρ)

/-- Sub-multiplicativity of projective robustness under Kronecker products when free states are
closed under Kronecker products. -/
theorem projRobustness_kronecker_le {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {F₁ : Set (Matrix m₁ m₁ ℂ)} {F₂ : Set (Matrix m₂ m₂ ℂ)}
    {F₁₂ : Set (Matrix (m₁ × m₂) (m₁ × m₂) ℂ)}
    (hF₁ : IsResourceSet F₁) (hF₂ : IsResourceSet F₂)
    (hprod : ∀ σ₁ ∈ F₁, ∀ σ₂ ∈ F₂, Matrix.kronecker σ₁ σ₂ ∈ F₁₂)
    {ρ : Matrix m₁ m₁ ℂ} {ω : Matrix m₂ m₂ ℂ}
    (hρ : ρ.IsDensityMatrix) (hω : ω.IsDensityMatrix) :
    projRobustness F₁₂ (Matrix.kronecker ρ ω) ≤ projRobustness F₁ ρ * projRobustness F₂ ω := by
  have hne1 : projRobustness F₁ ρ ≠ 0 := (zero_lt_one.trans_le (one_le_projRobustness hF₁.1 hρ)).ne'
  have hne2 : projRobustness F₂ ω ≠ 0 := (zero_lt_one.trans_le (one_le_projRobustness hF₂.1 hω)).ne'
  rcases eq_or_ne (projRobustness F₁ ρ) ⊤ with htop1 | hntop1
  · rw [htop1, ENNReal.top_mul hne2]; exact le_top
  rcases eq_or_ne (projRobustness F₂ ω) ⊤ with htop2 | hntop2
  · rw [htop2, ENNReal.mul_top hne1]; exact le_top
  have hlt1 := lt_top_iff_ne_top.mpr hntop1
  have hlt2 := lt_top_iff_ne_top.mpr hntop2
  obtain ⟨σ₁, hσ₁, lam₁, mu₁, hlam₁, hmu₁, heq₁, hle₁, hge₁⟩ :=
    exists_projRobustness_witness_of_lt_top hF₁.1 hF₁.isClosed
      (nonempty_of_projRobustness_lt_top hlt1) hρ hlt1
  obtain ⟨σ₂, hσ₂, lam₂, mu₂, hlam₂, hmu₂, heq₂, hle₂, hge₂⟩ :=
    exists_projRobustness_witness_of_lt_top hF₂.1 hF₂.isClosed
      (nonempty_of_projRobustness_lt_top hlt2) hω hlt2
  have hkro₁ : Matrix.kronecker ρ ω ≤ (lam₁ * lam₂) • Matrix.kronecker σ₁ σ₂ := by
    simpa only [Matrix.kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      mul_comm] using kronecker_mono hρ.posSemidef hω.posSemidef hle₁ hle₂
  have hkro₂ : Matrix.kronecker σ₁ σ₂ ≤ (mu₁ * mu₂) • Matrix.kronecker ρ ω := by
    simpa only [Matrix.kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      mul_comm] using kronecker_mono (hF₁.isDensityMatrix hσ₁).posSemidef
        (hF₂.isDensityMatrix hσ₂).posSemidef hge₁ hge₂
  calc projRobustness F₁₂ (Matrix.kronecker ρ ω)
      ≤ rMax (Matrix.kronecker ρ ω) (Matrix.kronecker σ₁ σ₂) *
          rMax (Matrix.kronecker σ₁ σ₂) (Matrix.kronecker ρ ω) :=
        projRobustness_le_mul (hprod σ₁ hσ₁ σ₂ hσ₂)
    _ ≤ ENNReal.ofReal (lam₁ * lam₂) * ENNReal.ofReal (mu₁ * mu₂) :=
        mul_le_mul' (rMax_le_of_le (mul_nonneg hlam₁ hlam₂) hkro₁)
          (rMax_le_of_le (mul_nonneg hmu₁ hmu₂) hkro₂)
    _ = ENNReal.ofReal ((lam₁ * mu₁) * (lam₂ * mu₂)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hlam₁ hlam₂)]; congr 1; ring
    _ = projRobustness F₁ ρ * projRobustness F₂ ω := by
        rw [ENNReal.ofReal_mul (mul_nonneg hlam₁ hmu₁), heq₁, heq₂]

/-- Weak sub-multiplicativity of projective robustness for positive tensor powers `n > 0`. -/
theorem projRobustness_tensorPow_le_of_pos [Fintype m] {F : Set (Matrix m m ℂ)} {n : ℕ}
    {F_n : Set (Matrix (Fin n → m) (Fin n → m) ℂ)} (hF : IsResourceSet F) (hn : 0 < n)
    (hpow : ∀ σ ∈ F, tensorPow n σ ∈ F_n) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F_n (tensorPow n ρ) ≤ (projRobustness F ρ) ^ n := by
  rcases eq_or_ne (projRobustness F ρ) ⊤ with htop | hntop
  · rw [htop, ENNReal.top_pow hn.ne']; exact le_top
  have hlt := lt_top_iff_ne_top.mpr hntop
  obtain ⟨σ, hσ, lam, mu, hlam, hmu, heq, hle, hge⟩ :=
    exists_projRobustness_witness_of_lt_top hF.1 hF.isClosed
      (nonempty_of_projRobustness_lt_top hlt) hρ hlt
  have hpow₁ : tensorPow n ρ ≤ (lam ^ n) • tensorPow n σ := by
    rw [← tensorPow_smul]; exact tensorPow_mono n hρ.posSemidef.nonneg hle
  have hpow₂ : tensorPow n σ ≤ (mu ^ n) • tensorPow n ρ := by
    rw [← tensorPow_smul]
    exact tensorPow_mono n (hF.isDensityMatrix hσ).posSemidef.nonneg hge
  calc projRobustness F_n (tensorPow n ρ)
      ≤ rMax (tensorPow n ρ) (tensorPow n σ) * rMax (tensorPow n σ) (tensorPow n ρ) :=
        projRobustness_le_mul (hpow σ hσ)
    _ ≤ ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (mu ^ n) :=
        mul_le_mul' (rMax_le_of_le (pow_nonneg hlam n) hpow₁)
          (rMax_le_of_le (pow_nonneg hmu n) hpow₂)
    _ = ENNReal.ofReal ((lam * mu) ^ n) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hlam n), mul_pow]
    _ = (projRobustness F ρ) ^ n := by rw [ENNReal.ofReal_pow (mul_nonneg hlam hmu), heq]

/-- Weak sub-multiplicativity of projective robustness for all tensor powers `n : ℕ` over a
nonempty resource set `F`. -/
theorem projRobustness_tensorPow_le [Fintype m] {F : Set (Matrix m m ℂ)} {n : ℕ}
    {F_n : Set (Matrix (Fin n → m) (Fin n → m) ℂ)} (hF : IsResourceSet F) (hne : F.Nonempty)
    (hpow : ∀ σ ∈ F, tensorPow n σ ∈ F_n) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F_n (tensorPow n ρ) ≤ (projRobustness F ρ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨σ, hσ⟩ := hne
    have hmem : tensorPow 0 ρ ∈ F_n := by simpa only [tensorPow_zero] using hpow σ hσ
    rw [pow_zero]
    exact (projRobustness_le_mul hmem).trans
      ((mul_le_mul' (rMax_self_le_one _) (rMax_self_le_one _)).trans_eq (one_mul 1))
  · exact projRobustness_tensorPow_le_of_pos hF hn hpow hρ

/-- Quasiconvexity of projective robustness on a convex resource set. -/
theorem projRobustness_convex_le_max [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsConvexResourceSet F) {ρ ω : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hω : ω.IsDensityMatrix) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    projRobustness F (t • ρ + (1 - t) • ω) ≤ max (projRobustness F ρ) (projRobustness F ω) :=
  cone_quasiconvex (K := {A : Matrix m m ℂ | A.PosSemidef}) hF.convex
    (fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb))
    (fun τ hτ ↦ by
      rw [projRobustness_eq_sInf_freeCone hF.toIsResourceSet.1 hτ]
      simp only [Set.mem_ofPred_eq, Matrix.le_iff])
    (fun _ hτ hlt ↦ projRobustness_cone_witness hF.toIsResourceSet hτ hlt) hρ hω ht0 ht1

/-- Every sublevel set `{ρ | ρ.IsDensityMatrix ∧ projRobustness F ρ ≤ ENNReal.ofReal γ}` is closed
for a resource set `F`. -/
theorem isClosed_sublevel_projRobustness [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) (γ : ℝ) :
    IsClosed {ρ : Matrix m m ℂ | ρ.IsDensityMatrix ∧ projRobustness F ρ ≤ ENNReal.ofReal γ} :=
  isClosed_sublevel_of_cone (K := {A : Matrix m m ℂ | A.PosSemidef}) hF (fun _ h ↦ h)
    (by
      have heq : {A : Matrix m m ℂ | A.PosSemidef} = Set.Ici (0 : Matrix m m ℂ) := by
        ext A; simp [Matrix.nonneg_iff_posSemidef]
      rw [heq]; exact isClosed_Ici)
    (fun _ hτ ↦ one_le_projRobustness hF.1 hτ)
    (fun τ hτ ↦ by
      rw [projRobustness_eq_sInf_freeCone hF.1 hτ]
      simp only [Set.mem_ofPred_eq, Matrix.le_iff])
    (fun _ hτ hlt ↦ projRobustness_cone_witness hF hτ hlt) γ

/-- Sequential lower semicontinuity of projective robustness on density matrices. -/
theorem projRobustness_le_liminf [Fintype m] {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {ρ_seq : ℕ → Matrix m m ℂ} (hseq : ∀ n, (ρ_seq n).IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hlim : Tendsto ρ_seq atTop (𝓝 ρ)) :
    projRobustness F ρ ≤ Filter.liminf (fun n ↦ projRobustness F (ρ_seq n)) atTop :=
  le_liminf_of_isClosed_sublevel (isClosed_sublevel_projRobustness hF) hseq hlim

/-- Upper bound on projective robustness via an optimal state for generalised robustness. -/
theorem projRobustness_le_robustness_mul_rMax {F : Set (Matrix m m ℂ)} {ρ σ_R : Matrix m m ℂ}
    (hσ : σ_R ∈ F) (hopt : robustness F ρ = rMax ρ σ_R) :
    projRobustness F ρ ≤ robustness F ρ * rMax σ_R ρ := by
  rw [hopt]; exact projRobustness_le_mul hσ

/-- Upper bound on projective robustness in terms of generalised robustness and the inverse
minimum eigenvalue. -/
theorem projRobustness_le_robustness_mul_inv_minEigenvalue [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F ρ ≤ robustness F ρ * (ENNReal.ofReal (minEigenvalue ρ))⁻¹ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [robustness_def]
    simp [ENNReal.top_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  · obtain ⟨σ_R, hσ_R, hopt⟩ := exists_robustness_eq hF.1 hF.isClosed hne ρ
    exact (projRobustness_le_robustness_mul_rMax hσ_R hopt).trans
      (mul_le_mul' le_rfl (rMax_le_inv_minEigenvalue hρ (hF.isDensityMatrix hσ_R)))

/-- Upper bound on projective robustness via an optimal state for resource weight. -/
theorem projRobustness_le_inv_weight_mul_rMax {F : Set (Matrix m m ℂ)} {ρ σ_W : Matrix m m ℂ}
    (hσ : σ_W ∈ F) (hopt : weight F ρ = (rMax σ_W ρ)⁻¹) :
    projRobustness F ρ ≤ (weight F ρ)⁻¹ * rMax ρ σ_W := by
  rw [hopt, inv_inv, mul_comm]; exact projRobustness_le_mul hσ

end ProjectiveProperties

/-! ### 5. Properties of Free Projective Robustness -/

section FreeProjectiveProperties

variable {m : Type*}

private lemma nonempty_of_freeProjRobustness_lt_top {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ}
    (hlt : freeProjRobustness F ρ < ⊤) : F.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [freeProjRobustness_def, h] at hlt

private lemma freeProjRobustness_eq_sInf_freeCone [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : ∀ σ ∈ F, σ.IsDensityMatrix) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness F ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, X - ρ ∈ freeCone F ∧ X ≤ γ • ρ} := by
  rw [freeProjRobustness_eq_sInf hF hρ]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, hσ, lam, mu, hlam, hmu, hr, hdiff, hle⟩ ↦
    ⟨lam * mu, mul_nonneg hlam hmu, hr, lam • σ, mem_freeCone_iff.mpr ⟨lam, hlam, σ, hσ, rfl⟩,
      hdiff, Matrix.le_iff.mpr (by
        have h := (Matrix.le_iff.mp hle).smul hlam; rwa [smul_sub, smul_smul] at h)⟩,
    fun ⟨γ, hγ, hr, _, ⟨lam, hlam, σ, hσ, rfl⟩, hdiff, hle⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exfalso; rw [zero_smul] at hdiff
    have htr : 0 ≤ ((0 : Matrix m m ℂ) - ρ).trace.re :=
      (RCLike.nonneg_iff.mp (freeCone_posSemidef hF hdiff).trace_nonneg).1
    rw [zero_sub, Matrix.trace_neg, Complex.neg_re, hρ.trace, Complex.one_re] at htr; linarith
  · refine ⟨σ, hσ, lam, lam⁻¹ * γ, hlam_pos.le, mul_nonneg (inv_nonneg.mpr hlam_pos.le) hγ,
      hr.trans (congrArg ENNReal.ofReal
        (by rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul])), hdiff, Matrix.le_iff.mpr ?_⟩
    have h := (Matrix.le_iff.mp hle).smul (inv_nonneg.mpr hlam_pos.le)
    rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at h

private lemma freeProjRobustness_cone_witness [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hlt : freeProjRobustness F ρ < ⊤) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ENNReal.ofReal γ = freeProjRobustness F ρ ∧
      ∃ X ∈ freeCone F, X - ρ ∈ freeCone F ∧ X ≤ γ • ρ := by
  obtain ⟨σ, hσ, lam, mu, hlam, hmu, heq, hdiff, h2⟩ :=
    exists_freeProjRobustness_witness_of_lt_top hF.1 hF.isClosed
      (nonempty_of_freeProjRobustness_lt_top hlt) hρ hlt
  refine ⟨lam * mu, mul_nonneg hlam hmu, heq, lam • σ,
    mem_freeCone_iff.mpr ⟨lam, hlam, σ, hσ, rfl⟩, hdiff, ?_⟩
  have h := (Matrix.le_iff.mp h2).smul hlam
  rw [smul_sub, smul_smul] at h; exact Matrix.le_iff.mpr h

/-- Faithfulness of free projective robustness on a resource set:
`freeProjRobustness F ρ = 1 ↔ ρ ∈ F`. -/
theorem freeProjRobustness_eq_one_iff [Fintype m] {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : freeProjRobustness F ρ = 1 ↔ ρ ∈ F :=
  ⟨fun h1 ↦ (projRobustness_eq_one_iff hF hρ).mp
    (le_antisymm ((projRobustness_le_freeProjRobustness hF.1 ρ).trans_eq h1)
      (one_le_projRobustness hF.1 hρ)), freeProjRobustness_eq_one_of_mem hF.1⟩

/-- Quasiconvexity of free projective robustness on a convex resource set. -/
theorem freeProjRobustness_convex_le_max [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsConvexResourceSet F) {ρ ω : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hω : ω.IsDensityMatrix) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    freeProjRobustness F (t • ρ + (1 - t) • ω) ≤
      max (freeProjRobustness F ρ) (freeProjRobustness F ω) :=
  cone_quasiconvex (K := freeCone F) hF.convex (convex_freeCone hF.convex)
    (fun _ hτ ↦ freeProjRobustness_eq_sInf_freeCone hF.toIsResourceSet.1 hτ)
    (fun _ hτ hlt ↦ freeProjRobustness_cone_witness hF.toIsResourceSet hτ hlt) hρ hω ht0 ht1

/-- Every sublevel set `{ρ | ρ.IsDensityMatrix ∧ freeProjRobustness F ρ ≤ ENNReal.ofReal γ}` is
closed for a resource set `F`. -/
theorem isClosed_sublevel_freeProjRobustness [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) (γ : ℝ) :
    IsClosed {ρ : Matrix m m ℂ |
      ρ.IsDensityMatrix ∧ freeProjRobustness F ρ ≤ ENNReal.ofReal γ} :=
  isClosed_sublevel_of_cone (K := freeCone F) hF
    (fun _ h ↦ freeCone_posSemidef hF.1 h) (isClosed_freeCone hF.1 hF.isClosed)
    (fun _ hτ ↦ one_le_freeProjRobustness hF.1 hτ)
    (fun _ hτ ↦ freeProjRobustness_eq_sInf_freeCone hF.1 hτ)
    (fun _ hτ hlt ↦ freeProjRobustness_cone_witness hF hτ hlt) γ

/-- Sequential lower semicontinuity of free projective robustness on density matrices. -/
theorem freeProjRobustness_le_liminf [Fintype m] {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {ρ_seq : ℕ → Matrix m m ℂ} (hseq : ∀ n, (ρ_seq n).IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hlim : Tendsto ρ_seq atTop (𝓝 ρ)) :
    freeProjRobustness F ρ ≤ Filter.liminf (fun n ↦ freeProjRobustness F (ρ_seq n)) atTop :=
  le_liminf_of_isClosed_sublevel (isClosed_sublevel_freeProjRobustness hF) hseq hlim

/-- Lower bound on free projective robustness via standard robustness and inverse resource
weight. -/
theorem stdRobustness_mul_inv_weight_le_freeProjRobustness (F : Set (Matrix m m ℂ))
    (ρ : Matrix m m ℂ) : stdRobustness F ρ * (weight F ρ)⁻¹ ≤ freeProjRobustness F ρ := by
  rw [stdRobustness_def, inv_weight_eq_iInf_rMax, freeProjRobustness_def]
  exact le_iInf₂ fun σ hσ ↦ mul_le_mul' (iInf₂_le σ hσ) (iInf₂_le σ hσ)

/-- Upper bound on free projective robustness via an optimal state for standard robustness. -/
theorem freeProjRobustness_le_stdRobustness_mul_rMax {F : Set (Matrix m m ℂ)}
    {ρ σ_R : Matrix m m ℂ} (hσ : σ_R ∈ F) (hopt : stdRobustness F ρ = rMaxFree F ρ σ_R) :
    freeProjRobustness F ρ ≤ stdRobustness F ρ * rMax σ_R ρ := by
  rw [hopt]; exact freeProjRobustness_le_mul hσ

/-- Upper bound on free projective robustness in terms of standard robustness and the inverse
minimum eigenvalue. -/
theorem freeProjRobustness_le_stdRobustness_mul_inv_minEigenvalue [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness F ρ ≤ stdRobustness F ρ * (ENNReal.ofReal (minEigenvalue ρ))⁻¹ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [stdRobustness_def]
    simp [ENNReal.top_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  · obtain ⟨σ_R, hσ_R, hopt⟩ := exists_stdRobustness_eq hF.1 hF.isClosed hne ρ
    exact (freeProjRobustness_le_stdRobustness_mul_rMax hσ_R hopt).trans
      (mul_le_mul' le_rfl (rMax_le_inv_minEigenvalue hρ (hF.isDensityMatrix hσ_R)))

/-- Upper bound on free projective robustness via an optimal state for resource weight. -/
theorem freeProjRobustness_le_inv_weight_mul_rMaxFree {F : Set (Matrix m m ℂ)}
    {ρ σ_W : Matrix m m ℂ} (hσ : σ_W ∈ F) (hopt : weight F ρ = (rMax σ_W ρ)⁻¹) :
    freeProjRobustness F ρ ≤ (weight F ρ)⁻¹ * rMaxFree F ρ σ_W := by
  rw [hopt, inv_inv, mul_comm]; exact freeProjRobustness_le_mul hσ

end FreeProjectiveProperties

end Papers.arxiv_2112_11321
