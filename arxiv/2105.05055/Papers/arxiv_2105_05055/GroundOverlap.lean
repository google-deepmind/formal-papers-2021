module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.XYGibbsState
public import Papers.arxiv_2105_05055.TwoLevelFidelity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Pure-State Overlap Fidelity, Bogoliubov Ground States, and Sector Eigenvectors

This module formalizes the pure-state overlap fidelity, its operator-theoretic bridge to
`uhlmannFidelity` on rank-one pure-state density matrices, multi-mode BCS/Bogoliubov pair and
product states, the transverse-field Ising Bogoliubov angle and its consistency with
`xyBogoliubovAngle`, the positive- and negative-parity Ising ground states and overlaps, and their
embeddings as unit parity-projected ground-state eigenvectors of the mode-graded sector
Hamiltonians from Section 1 (``, ``), Section 2
(``, ``, ``), and Section 5.1
(``) of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and
Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*,
New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.pureStateOverlapFidelity`,
  `Papers.arxiv_2105_05055.pureStateProj`,
  `Papers.arxiv_2105_05055.isDensityMatrix_pureStateProj`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_pureStateProj`: pure-state overlap fidelity
  $F_0(\psi_1, \psi_2) = |\langle \psi_1 \mid \psi_2 \rangle|$, rank-one pure-state density matrix
  $\ket{\psi}\bra{\psi}$, and exact agreement $F(\ket{\psi_1}\bra{\psi_1},
  \ket{\psi_2}\bra{\psi_2}) = |\langle \psi_1 \mid \psi_2 \rangle|$ for unit state vectors.
* `Papers.arxiv_2105_05055.bcsPairState`, `Papers.arxiv_2105_05055.bcsProductState`:
  single-mode and multi-mode BCS pair product states, inner product factorization
  `inner_bcsProductState`, unit normalization `norm_bcsProductState`, and overlap product formula
  `pureStateOverlapFidelity_bcsProductState`.
* `Papers.arxiv_2105_05055.isingBogoliubovAngle`,
  `Papers.arxiv_2105_05055.isingBogoliubovAngle_eq_xyBogoliubovAngle`: transverse-field Ising
  Bogoliubov angle $\vartheta_k(g)$, trigonometric and derivative identities, smoothness
  `contDiffAt_isingBogoliubovAngle`, and agreement with `xyBogoliubovAngle 1 g k` on $(0, \pi)$.
* `Papers.arxiv_2105_05055.isingPosGroundState`,
  `Papers.arxiv_2105_05055.isingNegGroundState`,
  `Papers.arxiv_2105_05055.isingPosGroundOverlap`,
  `Papers.arxiv_2105_05055.isingNegGroundOverlap`: positive- and negative-parity Ising ground
  states and closed-form cosine-product overlaps, including field-reversal invariance
  `isingPosGroundOverlap_neg` and `isingNegGroundOverlap_neg`.
* `Papers.arxiv_2105_05055.isingPosSectorGroundVec`,
  `Papers.arxiv_2105_05055.isingNegSectorGroundVec`,
  `Papers.arxiv_2105_05055.xyPosSectorHamiltonian_mulVec_isingPosSectorGroundVec`,
  `Papers.arxiv_2105_05055.xyNegSectorHamiltonian_mulVec_isingNegSectorGroundVec`:
  mode-graded sector embeddings of the positive- and negative-parity Ising ground states, with unit
  norm, parity-projector invariance, overlap agreement, and ground-state eigenvector equations.

## Source correspondence

* Section 1 (``, ``): `pureStateOverlapFidelity`,
  `pureStateProj`, `isDensityMatrix_pureStateProj`, `uhlmannFidelity_pureStateProj`.
* Section 2 (``, ``, ``): `bcsPairState`,
  `bcsProductState`, `isingBogoliubovAngle`, `xyModeEnergy_one_left`,
  `isingBogoliubovAngle_eq_xyBogoliubovAngle`, `isingPosGroundState`, `isingNegGroundState`,
  `isingPosSectorGroundVec`, `isingNegSectorGroundVec`,
  `xyPosSectorHamiltonian_mulVec_isingPosSectorGroundVec`,
  `xyNegSectorHamiltonian_mulVec_isingNegSectorGroundVec`.
* Section 5.1 (``): `isingPosGroundOverlap`, `isingNegGroundOverlap`,
  `pureStateOverlapFidelity_isingPosGroundState`, `pureStateOverlapFidelity_isingNegGroundState`,
  `isingPosGroundOverlap_neg`, `isingNegGroundOverlap_neg`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Pure-State Overlap Fidelity and Rank-One Density Matrix Bridge -/

section PureStateOverlap

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pure-state overlap fidelity $F_0(\psi_1, \psi_2) = |\langle \psi_1 \mid \psi_2 \rangle|$
for state vectors in a complex inner product space. -/
def pureStateOverlapFidelity (ψ₁ ψ₂ : E) : ℝ := ‖⟪ψ₁, ψ₂⟫_ℂ‖

/-- Definitional expansion of `pureStateOverlapFidelity`. -/
theorem pureStateOverlapFidelity_def (ψ₁ ψ₂ : E) :
    pureStateOverlapFidelity ψ₁ ψ₂ = ‖⟪ψ₁, ψ₂⟫_ℂ‖ := by rfl

/-- Nonnegativity of `pureStateOverlapFidelity`. -/
theorem pureStateOverlapFidelity_nonneg (ψ₁ ψ₂ : E) : 0 ≤ pureStateOverlapFidelity ψ₁ ψ₂ :=
  norm_nonneg _

/-- Symmetry of `pureStateOverlapFidelity`. -/
theorem pureStateOverlapFidelity_symm (ψ₁ ψ₂ : E) :
    pureStateOverlapFidelity ψ₁ ψ₂ = pureStateOverlapFidelity ψ₂ ψ₁ := by
  rw [pureStateOverlapFidelity_def, pureStateOverlapFidelity_def, norm_inner_symm]

/-- Cauchy–Schwarz upper bound on `pureStateOverlapFidelity`. -/
theorem pureStateOverlapFidelity_le_mul_norm (ψ₁ ψ₂ : E) :
    pureStateOverlapFidelity ψ₁ ψ₂ ≤ ‖ψ₁‖ * ‖ψ₂‖ := norm_inner_le_norm ψ₁ ψ₂

/-- Self-overlap fidelity equals the squared norm `‖ψ‖ ^ 2`. -/
theorem pureStateOverlapFidelity_self (ψ : E) : pureStateOverlapFidelity ψ ψ = ‖ψ‖ ^ 2 := by
  simp [pureStateOverlapFidelity_def, inner_self_eq_norm_sq_to_K]

/-- Self-overlap fidelity of any unit state vector equals `1`. -/
theorem pureStateOverlapFidelity_self_eq_one {ψ : E} (hψ : ‖ψ‖ = 1) :
    pureStateOverlapFidelity ψ ψ = 1 := by rw [pureStateOverlapFidelity_self, hψ, one_pow]

/-- Overlap fidelity between two unit state vectors is at most `1`. -/
theorem pureStateOverlapFidelity_le_one {ψ₁ ψ₂ : E} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    pureStateOverlapFidelity ψ₁ ψ₂ ≤ 1 := by
  simpa [h₁, h₂] using pureStateOverlapFidelity_le_mul_norm ψ₁ ψ₂

end InnerProduct

/-- Rank-one pure-state projection matrix $\ket{\psi}\bra{\psi}$ with entries
$\psi_i \overline{\psi_j}$ for $\psi \in \mathbb{C}^n$. -/
def pureStateProj {n : Type*} (ψ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

/-- Definitional expansion of `pureStateProj`. -/
theorem pureStateProj_def {n : Type*} (ψ : EuclideanSpace ℂ n) :
    pureStateProj ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := by rfl

@[simp, grind =]
theorem pureStateProj_apply {n : Type*} (ψ : EuclideanSpace ℂ n) (i j : n) :
    pureStateProj ψ i j = ψ i * star (ψ j) := by rfl

/-- `pureStateProj ψ` is Hermitian. -/
theorem isHermitian_pureStateProj {n : Type*} (ψ : EuclideanSpace ℂ n) :
    (pureStateProj ψ).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

/-- `pureStateProj ψ` is positive semidefinite. -/
theorem posSemidef_pureStateProj {n : Type*} [Finite n] (ψ : EuclideanSpace ℂ n) :
    (pureStateProj ψ).PosSemidef := by
  let A : Matrix (Fin 1) n ℂ := Matrix.of fun _ j ↦ star (ψ j)
  have hfac : Aᴴ * A = pureStateProj ψ := by ext i j; simp [A, Matrix.mul_apply]
  rw [← hfac]; exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Product of two rank-one pure-state matrices:
$\ket{\psi_1}\bra{\psi_1}\ket{\psi_2}\bra{\psi_2} =
\langle \psi_1, \psi_2 \rangle \ket{\psi_1}\bra{\psi_2}$. -/
theorem pureStateProj_mul_pureStateProj {n : Type*} [Fintype n] (ψ₁ ψ₂ : EuclideanSpace ℂ n) :
    pureStateProj ψ₁ * pureStateProj ψ₂ =
      ⟪ψ₁, ψ₂⟫_ℂ • Matrix.of fun i j ↦ ψ₁ i * star (ψ₂ j) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, PiLp.inner_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, ← Complex.star_def, pureStateProj_apply, pureStateProj_apply]; ring

/-- Idempotency $\ket{\psi}\bra{\psi}^2 = \ket{\psi}\bra{\psi}$ for a unit vector `‖ψ‖ = 1`. -/
theorem pureStateProj_mul_self {n : Type*} [Fintype n] {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) :
    pureStateProj ψ * pureStateProj ψ = pureStateProj ψ := by
  rw [pureStateProj_mul_pureStateProj, ← pureStateProj_def]
  have hin : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [hin, one_smul]

/-- Trace of `pureStateProj ψ` equals `‖ψ‖ ^ 2`. -/
@[simp]
theorem trace_pureStateProj {n : Type*} [Fintype n] (ψ : EuclideanSpace ℂ n) :
    (pureStateProj ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hin : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  rw [← hin, PiLp.inner_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, pureStateProj_apply, RCLike.inner_apply, ← Complex.star_def]

/-- For any unit vector `‖ψ‖ = 1`, `pureStateProj ψ` is a valid quantum density matrix. -/
theorem isDensityMatrix_pureStateProj {n : Type*} [Fintype n] {ψ : EuclideanSpace ℂ n}
    (hψ : ‖ψ‖ = 1) : (pureStateProj ψ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureStateProj ψ, ?_⟩
  rw [trace_pureStateProj, hψ, one_pow, Complex.ofReal_one]

/-- Operator-theoretic Uhlmann fidelity between two rank-one pure-state density matrices equals the
pure-state overlap fidelity $|\langle \psi_1 \mid \psi_2 \rangle|$. -/
theorem uhlmannFidelity_pureStateProj {n : Type*} [Fintype n] [DecidableEq n]
    {ψ₁ ψ₂ : EuclideanSpace ℂ n} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    uhlmannFidelity (pureStateProj ψ₁) (pureStateProj ψ₂) = pureStateOverlapFidelity ψ₁ ψ₂ := by
  have hρ₁ : (pureStateProj ψ₁).IsDensityMatrix := isDensityMatrix_pureStateProj h₁
  have hsqrt₁ : CFC.sqrt (pureStateProj ψ₁) = pureStateProj ψ₁ :=
    CFC.sqrt_unique (pureStateProj_mul_self h₁) hρ₁.posSemidef.nonneg
  let K : Matrix n n ℂ := Matrix.of fun i j ↦ ψ₁ i * star (ψ₂ j)
  have hKK : K * Kᴴ = pureStateProj ψ₁ := by
    have hin₂ : (∑ k : n, ψ₂ k * star (ψ₂ k)) = 1 := by
      have htr := trace_pureStateProj ψ₂
      rw [h₂, one_pow, Complex.ofReal_one] at htr
      simpa [Matrix.trace] using htr
    ext i l
    rw [Matrix.mul_apply, pureStateProj_apply, ← one_mul (ψ₁ i * star (ψ₁ l)), ← hin₂,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star]
    ring
  set r : ℝ := pureStateOverlapFidelity ψ₁ ψ₂
  have hsand : pureStateProj ψ₁ * pureStateProj ψ₂ * pureStateProj ψ₁ =
      ((r ^ 2 : ℝ) : ℂ) • pureStateProj ψ₁ := by
    calc pureStateProj ψ₁ * pureStateProj ψ₂ * pureStateProj ψ₁
        = (pureStateProj ψ₁ * pureStateProj ψ₂) * (pureStateProj ψ₁ * pureStateProj ψ₂)ᴴ := by
            rw [Matrix.conjTranspose_mul, (isHermitian_pureStateProj ψ₁).eq,
              (isHermitian_pureStateProj ψ₂).eq, Matrix.mul_assoc, Matrix.mul_assoc,
              ← Matrix.mul_assoc (pureStateProj ψ₂), pureStateProj_mul_self h₂]
      _ = (⟪ψ₁, ψ₂⟫_ℂ • K) * (⟪ψ₁, ψ₂⟫_ℂ • K)ᴴ := by rw [pureStateProj_mul_pureStateProj]
      _ = ((r ^ 2 : ℝ) : ℂ) • pureStateProj ψ₁ := by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKK,
              Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rfl
  have hsqrt₂ : CFC.sqrt (pureStateProj ψ₁ * pureStateProj ψ₂ * pureStateProj ψ₁) =
      (r : ℂ) • pureStateProj ψ₁ := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pureStateProj_mul_self h₁, hsand,
        ← Complex.ofReal_mul, ← sq]
    · have hsmul : (r : ℂ) • pureStateProj ψ₁ = r • pureStateProj ψ₁ := by
        ext i j; simp [Complex.real_smul]
      rw [hsmul]; exact (hρ₁.posSemidef.smul (pureStateOverlapFidelity_nonneg ψ₁ ψ₂)).nonneg
  have htr : (uhlmannSandwich (pureStateProj ψ₁) (pureStateProj ψ₂)).trace = (r : ℂ) := by
    rw [uhlmannSandwich_def, hsqrt₁, hsqrt₂, Matrix.trace_smul, hρ₁.trace, smul_eq_mul, mul_one]
  rw [uhlmannFidelity_def, htr, RCLike.re_eq_complex_re, Complex.ofReal_re]

end PureStateOverlap

/-! ### 2. BCS Pair and Multi-Mode Product States -/

section BCSStates

/-- Single-mode BCS/Bogoliubov pair state
$\ket{\psi(\vartheta)} = (\cos(\vartheta/2), -\sin(\vartheta/2)) \in \mathbb{R}^2$. -/
def bcsPairState (ϑ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos (ϑ / 2), -Real.sin (ϑ / 2)]

/-- Definitional expansion of `bcsPairState`. -/
theorem bcsPairState_def (ϑ : ℝ) :
    bcsPairState ϑ = !₂[Real.cos (ϑ / 2), -Real.sin (ϑ / 2)] := by rfl

@[simp, grind =]
theorem bcsPairState_apply_zero (ϑ : ℝ) : bcsPairState ϑ 0 = Real.cos (ϑ / 2) := by rfl

@[simp, grind =]
theorem bcsPairState_apply_one (ϑ : ℝ) : bcsPairState ϑ 1 = -Real.sin (ϑ / 2) := by rfl

/-- Every `bcsPairState` is normalized to unit norm. -/
@[simp]
theorem norm_bcsPairState (ϑ : ℝ) : ‖bcsPairState ϑ‖ = 1 := by
  have hsq : ‖bcsPairState ϑ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, bcsPairState_apply_zero,
      bcsPairState_apply_one, neg_sq, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (bcsPairState ϑ)]

/-- Inner product between two single-mode BCS pair states equals
$\cos((\vartheta_1 - \vartheta_2)/2)$. -/
theorem inner_bcsPairState (ϑ₁ ϑ₂ : ℝ) :
    ⟪bcsPairState ϑ₁, bcsPairState ϑ₂⟫_ℝ = Real.cos ((ϑ₁ - ϑ₂) / 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, bcsPairState_apply_zero, bcsPairState_apply_zero,
    bcsPairState_apply_one, bcsPairState_apply_one]
  simp only [RCLike.inner_apply, conj_trivial, mul_neg, neg_mul, neg_neg]
  rw [sub_div, Real.cos_sub]; ring

/-- Multi-mode BCS product state
$\bigotimes_{i \in \iota} (\cos(\vartheta_i/2)\ket{0}_i - \sin(\vartheta_i/2)\ket{1}_i)$
in `EuclideanSpace ℂ (ι → Fin 2)`. -/
def bcsProductState {ι : Type*} [Fintype ι] (ϑ : ι → ℝ) : EuclideanSpace ℂ (ι → Fin 2) :=
  WithLp.toLp 2 fun x : ι → Fin 2 ↦
    ∏ i : ι, if x i = 0 then (Real.cos (ϑ i / 2) : ℂ) else (-Real.sin (ϑ i / 2) : ℂ)

/-- Definitional expansion of `bcsProductState`. -/
theorem bcsProductState_def {ι : Type*} [Fintype ι] (ϑ : ι → ℝ) :
    bcsProductState ϑ = WithLp.toLp 2 fun x : ι → Fin 2 ↦
      ∏ i : ι, if x i = 0 then (Real.cos (ϑ i / 2) : ℂ) else (-Real.sin (ϑ i / 2) : ℂ) := by rfl

@[simp, grind =]
theorem bcsProductState_apply {ι : Type*} [Fintype ι] (ϑ : ι → ℝ) (x : ι → Fin 2) :
    bcsProductState ϑ x =
      ∏ i : ι, if x i = 0 then (Real.cos (ϑ i / 2) : ℂ) else (-Real.sin (ϑ i / 2) : ℂ) := by rfl

/-- Each amplitude of `bcsProductState` is the product of `bogoliubovGroundVec` entries. -/
theorem bcsProductState_apply_eq_prod_bogoliubovGroundVec {ι : Type*} [Fintype ι]
    (ϑ : ι → ℝ) (x : ι → Fin 2) :
    bcsProductState ϑ x = ∏ i : ι, bogoliubovGroundVec (ϑ i) (x i) := by
  rw [bcsProductState_apply]
  exact Finset.prod_congr rfl fun i _ ↦ (bogoliubovGroundVec_apply (ϑ i) (x i)).symm

/-- Inner product of two multi-mode BCS product states factorizes into the product of single-mode
cosines $\prod_{i \in \iota} \cos((\vartheta_{1,i} - \vartheta_{2,i})/2)$. -/
theorem inner_bcsProductState {ι : Type*} [Fintype ι] [DecidableEq ι] (ϑ₁ ϑ₂ : ι → ℝ) :
    ⟪bcsProductState ϑ₁, bcsProductState ϑ₂⟫_ℂ =
      ∏ i : ι, (Real.cos ((ϑ₁ i - ϑ₂ i) / 2) : ℂ) := by
  rw [PiLp.inner_apply]
  have hterm : (∑ x : ι → Fin 2, ⟪bcsProductState ϑ₁ x, bcsProductState ϑ₂ x⟫_ℂ) =
      ∑ x : ι → Fin 2, ∏ i : ι,
        (if x i = 0 then (Real.cos (ϑ₁ i / 2) : ℂ) else (-Real.sin (ϑ₁ i / 2) : ℂ)) *
        (if x i = 0 then (Real.cos (ϑ₂ i / 2) : ℂ) else (-Real.sin (ϑ₂ i / 2) : ℂ)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, bcsProductState_apply, bcsProductState_apply, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconj : starRingEnd ℂ (if x i = 0 then (Real.cos (ϑ₁ i / 2) : ℂ)
        else (-Real.sin (ϑ₁ i / 2) : ℂ)) =
        if x i = 0 then (Real.cos (ϑ₁ i / 2) : ℂ) else (-Real.sin (ϑ₁ i / 2) : ℂ) := by
      split_ifs <;> simp only [map_neg, Complex.conj_ofReal]
    rw [hconj, mul_comm]
  rw [hterm, ← Fintype.prod_sum (fun i (a : Fin 2) ↦
    (if a = 0 then (Real.cos (ϑ₁ i / 2) : ℂ) else (-Real.sin (ϑ₁ i / 2) : ℂ)) *
    (if a = 0 then (Real.cos (ϑ₂ i / 2) : ℂ) else (-Real.sin (ϑ₂ i / 2) : ℂ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [Fin.isValue, ↓reduceIte, h10, mul_neg, neg_mul, neg_neg]
  norm_cast; rw [sub_div, Real.cos_sub]

/-- Every multi-mode BCS product state is normalized to unit norm. -/
@[simp]
theorem norm_bcsProductState {ι : Type*} [Fintype ι] [DecidableEq ι] (ϑ : ι → ℝ) :
    ‖bcsProductState ϑ‖ = 1 := by
  have hin : (‖bcsProductState ϑ‖ : ℂ) ^ 2 = ⟪bcsProductState ϑ, bcsProductState ϑ⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  have hsq : ‖bcsProductState ϑ‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]; push_cast; rw [hin, inner_bcsProductState]; simp
  nlinarith [norm_nonneg (bcsProductState ϑ)]

/-- Overlap fidelity between two multi-mode BCS product states equals
$\prod_{i \in \iota} |\cos((\vartheta_{1,i} - \vartheta_{2,i})/2)|$. -/
@[simp]
theorem pureStateOverlapFidelity_bcsProductState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ϑ₁ ϑ₂ : ι → ℝ) :
    pureStateOverlapFidelity (bcsProductState ϑ₁) (bcsProductState ϑ₂) =
      ∏ i : ι, |Real.cos ((ϑ₁ i - ϑ₂ i) / 2)| := by
  rw [pureStateOverlapFidelity_def, inner_bcsProductState, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]

end BCSStates

/-! ### 3. Transverse-Field Ising Bogoliubov Angle and Bridge to `XYSpinChain` -/

section IsingBogoliubov

/-- Bogoliubov angle $\vartheta_k(g) = \arccos\!\left(\frac{g - \cos k}{\sqrt{(g - \cos k)^2 +
\sin^2 k}}\right)$ for the transverse-field Ising model ($\gamma = 1$). -/
def isingBogoliubovAngle (k g : ℝ) : ℝ :=
  Real.arccos ((g - Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2))

/-- Definitional expansion of `isingBogoliubovAngle`. -/
theorem isingBogoliubovAngle_def (k g : ℝ) : isingBogoliubovAngle k g =
    Real.arccos ((g - Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2)) := by rfl

private theorem sin_pos_of_mem_Ioo {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin k :=
  Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2

private theorem denom_pos_of_sin_ne_zero {k : ℝ} (hsin : Real.sin k ≠ 0) (g : ℝ) :
    0 < (g - Real.cos k) ^ 2 + Real.sin k ^ 2 := by positivity

private theorem cos_ratio_mem_Ioo {k : ℝ} (hsin : Real.sin k ≠ 0) (g : ℝ) :
    (g - Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) ∈ Set.Ioo (-1) 1 := by
  set d := (g - Real.cos k) ^ 2 + Real.sin k ^ 2
  have hd : 0 < d := denom_pos_of_sin_ne_zero hsin g
  have hsq_lt : (g - Real.cos k) ^ 2 < d := by linarith [sq_pos_of_ne_zero hsin]
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  exact abs_lt.mp <| by
    rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- For `k ∈ (0, π)`, $\cos \vartheta_k(g) = \frac{g - \cos k}{\sqrt{(g - \cos k)^2 + \sin^2 k}}$.
-/
theorem cos_isingBogoliubovAngle {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    Real.cos (isingBogoliubovAngle k g) =
      (g - Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) := by
  have hm := cos_ratio_mem_Ioo (sin_pos_of_mem_Ioo hk).ne' g
  rw [isingBogoliubovAngle_def, Real.cos_arccos hm.1.le hm.2.le]

/-- For `k ∈ (0, π)`, $\sin \vartheta_k(g) = \frac{\sin k}{\sqrt{(g - \cos k)^2 + \sin^2 k}}$. -/
theorem sin_isingBogoliubovAngle {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    Real.sin (isingBogoliubovAngle k g) =
      Real.sin k / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) := by
  have hsin := sin_pos_of_mem_Ioo hk; set d := (g - Real.cos k) ^ 2 + Real.sin k ^ 2
  have hd : 0 < d := denom_pos_of_sin_ne_zero hsin.ne' g
  rw [isingBogoliubovAngle_def, Real.sin_arccos]
  have hid : 1 - ((g - Real.cos k) / Real.sqrt d) ^ 2 = Real.sin k ^ 2 / d := by
    rw [div_pow, Real.sq_sqrt hd.le]; field_simp [hd.ne']; dsimp [d]; ring
  rw [hid, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsin.le]

/-- For `k ∈ (0, π)`, the Bogoliubov angle $\vartheta_k(g)$ lies strictly inside `(0, π)`. -/
theorem isingBogoliubovAngle_mem_Ioo {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    isingBogoliubovAngle k g ∈ Set.Ioo 0 Real.pi := by
  have hm := cos_ratio_mem_Ioo (sin_pos_of_mem_Ioo hk).ne' g; rw [isingBogoliubovAngle_def]
  exact ⟨Real.arccos_pos.mpr hm.2, Real.arccos_lt_pi.mpr hm.1⟩

/-- Momentum-and-field reflection identity $\vartheta_{\pi - k}(-g) = \pi - \vartheta_k(g)$. -/
theorem isingBogoliubovAngle_pi_sub (k g : ℝ) :
    isingBogoliubovAngle (Real.pi - k) (-g) = Real.pi - isingBogoliubovAngle k g := by
  rw [isingBogoliubovAngle_def, isingBogoliubovAngle_def, Real.cos_pi_sub, Real.sin_pi_sub,
    show (-g - -Real.cos k) ^ 2 = (g - Real.cos k) ^ 2 by ring,
    show (-g - -Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) =
      -((g - Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2)) by ring,
    Real.arccos_neg]

/-- First derivative of the Ising Bogoliubov angle:
$\frac{d\vartheta_k}{dg}(g) = -\frac{\sin k}{(g - \cos k)^2 + \sin^2 k}$ for $k \in (0, \pi)$. -/
theorem hasDerivAt_isingBogoliubovAngle {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    HasDerivAt (isingBogoliubovAngle k)
      (-Real.sin k / ((g - Real.cos k) ^ 2 + Real.sin k ^ 2)) g := by
  have hsin := sin_pos_of_mem_Ioo hk; set d : ℝ → ℝ := fun t ↦ (t - Real.cos k) ^ 2 + Real.sin k ^ 2
  have hd : ∀ t, 0 < d t := fun t ↦ denom_pos_of_sin_ne_zero hsin.ne' t
  have hsqrt_ne : Real.sqrt (d g) ≠ 0 := (Real.sqrt_pos.mpr (hd g)).ne'
  have hd_d : HasDerivAt d (2 * (g - Real.cos k)) g := by
    simpa [d] using (((hasDerivAt_id g).sub_const (Real.cos k)).pow 2).add_const (Real.sin k ^ 2)
  have hu_d : HasDerivAt (fun t ↦ (t - Real.cos k) / Real.sqrt (d t))
      (Real.sin k ^ 2 / (d g * Real.sqrt (d g))) g := by
    convert ((hasDerivAt_id' g).sub_const (Real.cos k)).fun_div (hd_d.sqrt (hd g).ne')
      hsqrt_ne using 1
    have hsq : (Real.sqrt (d g)) ^ 2 = d g := Real.sq_sqrt (hd g).le
    field_simp [hsqrt_ne, (hd g).ne']; rw [hsq]; dsimp [d]; ring
  have hmem := cos_ratio_mem_Ioo hsin.ne' g
  have harccos : HasDerivAt (isingBogoliubovAngle k) _ g :=
    (Real.hasDerivAt_arccos hmem.1.ne' hmem.2.ne).comp g hu_d
  have h1sub :
      Real.sqrt (1 - ((g - Real.cos k) / Real.sqrt (d g)) ^ 2) = Real.sin k / Real.sqrt (d g) := by
    have hid : 1 - ((g - Real.cos k) / Real.sqrt (d g)) ^ 2 = Real.sin k ^ 2 / d g := by
      rw [div_pow, Real.sq_sqrt (hd g).le]; field_simp [(hd g).ne']; dsimp [d]; ring
    rw [hid, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsin.le]
  convert harccos using 1; dsimp only [d] at h1sub ⊢
  rw [h1sub]; field_simp [hsin.ne', hsqrt_ne, (hd g).ne']

/-- Squared derivative of the Ising Bogoliubov angle:
$\left(\frac{d\vartheta_k}{dg}(g)\right)^2 = \frac{\sin^2 k}{((g - \cos k)^2 + \sin^2 k)^2}$
for $k \in (0, \pi)$. -/
theorem deriv_isingBogoliubovAngle_sq {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    (deriv (isingBogoliubovAngle k) g) ^ 2 =
      Real.sin k ^ 2 / ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) ^ 2 := by
  rw [(hasDerivAt_isingBogoliubovAngle hk g).deriv, div_pow, neg_sq]

/-- Smoothness (`ContDiffAt ℝ n`) of `isingBogoliubovAngle k` at any field `g` when
`k ∈ (0, π)`. -/
theorem contDiffAt_isingBogoliubovAngle {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (isingBogoliubovAngle k) g := by
  have hsin := sin_pos_of_mem_Ioo hk
  have hd : (g - Real.cos k) ^ 2 + Real.sin k ^ 2 ≠ 0 :=
    (denom_pos_of_sin_ne_zero hsin.ne' g).ne'
  have hsqrt : Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (denom_pos_of_sin_ne_zero hsin.ne' g)).ne'
  have hinner : ContDiffAt ℝ n (fun t : ℝ ↦ (t - Real.cos k) ^ 2 + Real.sin k ^ 2) g := by
    fun_prop
  have hu : ContDiffAt ℝ n
      (fun t : ℝ ↦ (t - Real.cos k) / Real.sqrt ((t - Real.cos k) ^ 2 + Real.sin k ^ 2)) g :=
    (contDiffAt_id.sub contDiffAt_const).div (hinner.sqrt hd) hsqrt
  have hm := cos_ratio_mem_Ioo hsin.ne' g
  have harc : ContDiffAt ℝ n Real.arccos
      ((g - Real.cos k) / Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2)) :=
    Real.contDiffAt_arccos hm.1.ne' hm.2.ne
  simpa only [Function.comp_def, ← isingBogoliubovAngle_def] using harc.comp g hu

/-- Global smoothness (`ContDiff ℝ n`) of `isingBogoliubovAngle k` on `ℝ` when `k ∈ (0, π)`. -/
theorem contDiff_isingBogoliubovAngle {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) {n : WithTop ℕ∞} :
    ContDiff ℝ n (isingBogoliubovAngle k) :=
  contDiff_iff_contDiffAt.mpr fun g ↦ contDiffAt_isingBogoliubovAngle hk g

/-- At Ising anisotropy $\gamma = 1$, `xyModeEnergy 1 g k` equals
$\sqrt{(g - \cos k)^2 + \sin^2 k}$. -/
@[simp]
theorem xyModeEnergy_one_left (g k : ℝ) :
    xyModeEnergy 1 g k = Real.sqrt ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) := by
  rw [xyModeEnergy_def, one_mul]

/-- On `k ∈ (0, π)`, `isingBogoliubovAngle k g` agrees with `xyBogoliubovAngle 1 g k`. -/
theorem isingBogoliubovAngle_eq_xyBogoliubovAngle {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    isingBogoliubovAngle k g = xyBogoliubovAngle 1 g k := by
  have hsin : 0 < Real.sin k := sin_pos_of_mem_Ioo hk
  have hε : xyModeEnergy 1 g k ≠ 0 := (xyModeEnergy_pos_of_mem_Ioo one_ne_zero hk g).ne'
  have h1 : isingBogoliubovAngle k g ∈ Set.Icc 0 Real.pi :=
    Set.Ioo_subset_Icc_self (isingBogoliubovAngle_mem_Ioo hk g)
  have h2 : xyBogoliubovAngle 1 g k ∈ Set.Icc 0 Real.pi := by
    rw [xyBogoliubovAngle_def]
    refine ⟨Complex.arg_nonneg_iff.mpr ?_, Complex.arg_le_pi _⟩
    simp [hsin.le]
  refine Real.injOn_cos h1 h2 ?_
  rw [cos_isingBogoliubovAngle hk g, cos_xyBogoliubovAngle_of_ne_zero hε, xyModeEnergy_one_left]

end IsingBogoliubov

/-! ### 4. Ising Ground States, Overlaps, and Sector Hamiltonian Eigenvectors -/

section IsingGroundStates

/-- Positive-parity Ising ground state
$\ket{g}^+ = \prod_{k \in \mathbf{k}^+}
\left(\cos\frac{\vartheta_k(g)}{2} - \sin\frac{\vartheta_k(g)}{2} c_k^\dagger c_{-k}^\dagger
\right) \ket{\mathrm{vac}}$ for chain length $N = 2m$. -/
def isingPosGroundState (m : ℕ) (g : ℝ) : EuclideanSpace ℂ (Fin m → Fin 2) :=
  bcsProductState (fun j : Fin m ↦ isingBogoliubovAngle (posMomentum m j) g)

/-- Definitional expansion of `isingPosGroundState`. -/
theorem isingPosGroundState_def (m : ℕ) (g : ℝ) : isingPosGroundState m g =
    bcsProductState (fun j : Fin m ↦ isingBogoliubovAngle (posMomentum m j) g) := by rfl

/-- Every `isingPosGroundState` has unit norm. -/
@[simp]
theorem norm_isingPosGroundState (m : ℕ) (g : ℝ) : ‖isingPosGroundState m g‖ = 1 :=
  norm_bcsProductState _

/-- Negative-parity Ising ground state
$\ket{g}^- = c_0^\dagger \prod_{k \in \mathbf{k}^-}
\left(\cos\frac{\vartheta_k(g)}{2} - \sin\frac{\vartheta_k(g)}{2} c_k^\dagger c_{-k}^\dagger
\right) \ket{\mathrm{vac}}$ for chain length $N = 2m$. -/
def isingNegGroundState (m : ℕ) (g : ℝ) :
    EuclideanSpace ℂ (Fin 2 × Fin 2 × (Fin (m - 1) → Fin 2)) :=
  WithLp.toLp 2 fun idx : Fin 2 × Fin 2 × (Fin (m - 1) → Fin 2) ↦
    (if idx.1 = 1 then (1 : ℂ) else 0) * (if idx.2.1 = 0 then (1 : ℂ) else 0) *
      bcsProductState (fun j : Fin (m - 1) ↦ isingBogoliubovAngle (negMomentum m j) g) idx.2.2

/-- Definitional expansion of `isingNegGroundState`. -/
theorem isingNegGroundState_def (m : ℕ) (g : ℝ) :
    isingNegGroundState m g = WithLp.toLp 2 fun idx : Fin 2 × Fin 2 × (Fin (m - 1) → Fin 2) ↦
      (if idx.1 = 1 then (1 : ℂ) else 0) * (if idx.2.1 = 0 then (1 : ℂ) else 0) *
        bcsProductState (fun j : Fin (m - 1) ↦ isingBogoliubovAngle (negMomentum m j) g)
          idx.2.2 := by rfl

/-- Every `isingNegGroundState` has unit norm. -/
@[simp]
theorem norm_isingNegGroundState (m : ℕ) (g : ℝ) : ‖isingNegGroundState m g‖ = 1 := by
  have hnorm := congrArg (· ^ 2)
    (norm_bcsProductState (fun j : Fin (m - 1) ↦ isingBogoliubovAngle (negMomentum m j) g))
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  have hsq : ‖isingNegGroundState m g‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [isingNegGroundState, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      WithLp.ofLp_toLp, Fin.zero_eq_one_iff, ↓reduceIte, one_mul, Fin.one_eq_zero_iff]
    simpa [EuclideanSpace.norm_sq_eq] using hnorm
  nlinarith [norm_nonneg (isingNegGroundState m g)]

/-- Positive-parity Ising ground-state overlap fidelity $F_0^+(g_1 \mid g_2)$ for chain length
$N = 2m$. -/
def isingPosGroundOverlap (m : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  ∏ j : Fin m, Real.cos ((isingBogoliubovAngle (posMomentum m j) g₁ -
    isingBogoliubovAngle (posMomentum m j) g₂) / 2)

/-- Definitional expansion of `isingPosGroundOverlap`. -/
theorem isingPosGroundOverlap_def (m : ℕ) (g₁ g₂ : ℝ) : isingPosGroundOverlap m g₁ g₂ =
    ∏ j : Fin m, Real.cos ((isingBogoliubovAngle (posMomentum m j) g₁ -
      isingBogoliubovAngle (posMomentum m j) g₂) / 2) := by rfl

/-- Negative-parity Ising ground-state overlap fidelity $F_0^-(g_1 \mid g_2)$ for chain length
$N = 2m$. -/
def isingNegGroundOverlap (m : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  ∏ j : Fin (m - 1), Real.cos ((isingBogoliubovAngle (negMomentum m j) g₁ -
    isingBogoliubovAngle (negMomentum m j) g₂) / 2)

/-- Definitional expansion of `isingNegGroundOverlap`. -/
theorem isingNegGroundOverlap_def (m : ℕ) (g₁ g₂ : ℝ) : isingNegGroundOverlap m g₁ g₂ =
    ∏ j : Fin (m - 1), Real.cos ((isingBogoliubovAngle (negMomentum m j) g₁ -
      isingBogoliubovAngle (negMomentum m j) g₂) / 2) := by rfl

private theorem abs_cos_half_sub_bogoliubov {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g₁ g₂ : ℝ) :
    |Real.cos ((isingBogoliubovAngle k g₁ - isingBogoliubovAngle k g₂) / 2)| =
      Real.cos ((isingBogoliubovAngle k g₁ - isingBogoliubovAngle k g₂) / 2) := by
  have h1 := isingBogoliubovAngle_mem_Ioo hk g₁
  have h2 := isingBogoliubovAngle_mem_Ioo hk g₂
  exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)

/-- Overlap fidelity between two positive-parity Ising ground states equals
`isingPosGroundOverlap`. -/
theorem pureStateOverlapFidelity_isingPosGroundState (m : ℕ) (g₁ g₂ : ℝ) :
    pureStateOverlapFidelity (isingPosGroundState m g₁) (isingPosGroundState m g₂) =
      isingPosGroundOverlap m g₁ g₂ := by
  rw [isingPosGroundState_def, isingPosGroundState_def, pureStateOverlapFidelity_bcsProductState,
    isingPosGroundOverlap_def]
  exact Finset.prod_congr rfl fun j _ ↦
    abs_cos_half_sub_bogoliubov (posMomentum_mem_Ioo m j) g₁ g₂

/-- Overlap fidelity between two negative-parity Ising ground states equals
`isingNegGroundOverlap`. -/
theorem pureStateOverlapFidelity_isingNegGroundState (m : ℕ) (g₁ g₂ : ℝ) :
    pureStateOverlapFidelity (isingNegGroundState m g₁) (isingNegGroundState m g₂) =
      isingNegGroundOverlap m g₁ g₂ := by
  rw [pureStateOverlapFidelity_def, isingNegGroundState_def, isingNegGroundState_def]
  have hinner : ⟪WithLp.toLp 2 (fun idx : Fin 2 × Fin 2 × (Fin (m - 1) → Fin 2) ↦
        (if idx.1 = 1 then (1 : ℂ) else 0) * (if idx.2.1 = 0 then (1 : ℂ) else 0) *
          bcsProductState (fun j : Fin (m - 1) ↦
            isingBogoliubovAngle (negMomentum m j) g₁) idx.2.2),
      WithLp.toLp 2 (fun idx : Fin 2 × Fin 2 × (Fin (m - 1) → Fin 2) ↦
        (if idx.1 = 1 then (1 : ℂ) else 0) * (if idx.2.1 = 0 then (1 : ℂ) else 0) *
          bcsProductState (fun j : Fin (m - 1) ↦
            isingBogoliubovAngle (negMomentum m j) g₂) idx.2.2)⟫_ℂ =
      ⟪bcsProductState (fun j : Fin (m - 1) ↦ isingBogoliubovAngle (negMomentum m j) g₁),
        bcsProductState (fun j : Fin (m - 1) ↦
          isingBogoliubovAngle (negMomentum m j) g₂)⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]; simp [Fintype.sum_prod_type, RCLike.inner_apply]
  rw [hinner, ← pureStateOverlapFidelity_def, pureStateOverlapFidelity_bcsProductState,
    isingNegGroundOverlap_def]
  exact Finset.prod_congr rfl fun j _ ↦
    abs_cos_half_sub_bogoliubov (negMomentum_mem_Ioo m j) g₁ g₂

/-- Self-overlap fidelity `isingPosGroundOverlap m g g` equals `1`. -/
@[simp]
theorem isingPosGroundOverlap_self (m : ℕ) (g : ℝ) : isingPosGroundOverlap m g g = 1 := by
  simp [isingPosGroundOverlap_def]

/-- Self-overlap fidelity `isingNegGroundOverlap m g g` equals `1`. -/
@[simp]
theorem isingNegGroundOverlap_self (m : ℕ) (g : ℝ) : isingNegGroundOverlap m g g = 1 := by
  simp [isingNegGroundOverlap_def]

/-- Symmetry of `isingPosGroundOverlap`. -/
theorem isingPosGroundOverlap_symm (m : ℕ) (g₁ g₂ : ℝ) :
    isingPosGroundOverlap m g₁ g₂ = isingPosGroundOverlap m g₂ g₁ := by
  rw [← pureStateOverlapFidelity_isingPosGroundState, pureStateOverlapFidelity_symm,
    pureStateOverlapFidelity_isingPosGroundState]

/-- Symmetry of `isingNegGroundOverlap`. -/
theorem isingNegGroundOverlap_symm (m : ℕ) (g₁ g₂ : ℝ) :
    isingNegGroundOverlap m g₁ g₂ = isingNegGroundOverlap m g₂ g₁ := by
  rw [← pureStateOverlapFidelity_isingNegGroundState, pureStateOverlapFidelity_symm,
    pureStateOverlapFidelity_isingNegGroundState]

/-- Field-reversal invariance $F_0^+(-g_1 \mid -g_2) = F_0^+(g_1 \mid g_2)$ of the
positive-parity Ising ground-state overlap. -/
theorem isingPosGroundOverlap_neg (m : ℕ) (g₁ g₂ : ℝ) :
    isingPosGroundOverlap m (-g₁) (-g₂) = isingPosGroundOverlap m g₁ g₂ := by
  rw [isingPosGroundOverlap_def, isingPosGroundOverlap_def,
    ← Equiv.prod_comp Fin.revPerm (fun j : Fin m ↦
      Real.cos ((isingBogoliubovAngle (posMomentum m j) (-g₁) -
        isingBogoliubovAngle (posMomentum m j) (-g₂)) / 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.revPerm_apply, posMomentum_rev, isingBogoliubovAngle_pi_sub,
    isingBogoliubovAngle_pi_sub,
    show (Real.pi - isingBogoliubovAngle (posMomentum m j) g₁ -
        (Real.pi - isingBogoliubovAngle (posMomentum m j) g₂)) / 2 =
      -((isingBogoliubovAngle (posMomentum m j) g₁ -
        isingBogoliubovAngle (posMomentum m j) g₂) / 2) by ring,
    Real.cos_neg]

/-- Field-reversal invariance $F_0^-(-g_1 \mid -g_2) = F_0^-(g_1 \mid g_2)$ of the
negative-parity Ising ground-state overlap. -/
theorem isingNegGroundOverlap_neg (m : ℕ) (g₁ g₂ : ℝ) :
    isingNegGroundOverlap m (-g₁) (-g₂) = isingNegGroundOverlap m g₁ g₂ := by
  rw [isingNegGroundOverlap_def, isingNegGroundOverlap_def,
    ← Equiv.prod_comp Fin.revPerm (fun j : Fin (m - 1) ↦
      Real.cos ((isingBogoliubovAngle (negMomentum m j) (-g₁) -
        isingBogoliubovAngle (negMomentum m j) (-g₂)) / 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.revPerm_apply, negMomentum_rev, isingBogoliubovAngle_pi_sub,
    isingBogoliubovAngle_pi_sub,
    show (Real.pi - isingBogoliubovAngle (negMomentum m j) g₁ -
        (Real.pi - isingBogoliubovAngle (negMomentum m j) g₂)) / 2 =
      -((isingBogoliubovAngle (negMomentum m j) g₁ -
        isingBogoliubovAngle (negMomentum m j) g₂) / 2) by ring,
    Real.cos_neg]

/-! ### 5. Embeddings into Mode-Graded Sector Spaces and Eigenvector Identities -/

private lemma inner_toLp_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ψ₁ ψ₂ : ∀ i, α i → ℂ) :
    ⟪WithLp.toLp 2 (fun c : ∀ i, α i ↦ ∏ i, ψ₁ i (c i)),
      WithLp.toLp 2 (fun c : ∀ i, α i ↦ ∏ i, ψ₂ i (c i))⟫_ℂ =
      ∏ i : ι, (star (ψ₁ i) ⬝ᵥ ψ₂ i) := by
  rw [PiLp.inner_apply]
  have hterm : (∑ c : ∀ i, α i, ⟪∏ i, ψ₁ i (c i), ∏ i, ψ₂ i (c i)⟫_ℂ) =
      ∑ c : ∀ i, α i, ∏ i, (star (ψ₁ i (c i)) * ψ₂ i (c i)) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [RCLike.inner_apply, ← Complex.star_def, star_prod, mul_comm, ← Finset.prod_mul_distrib]
  rw [hterm, ← Fintype.prod_sum (fun i (a : α i) ↦ star (ψ₁ i a) * ψ₂ i a)]
  rfl

private lemma configParitySign_mul_prod_of_mode_sign {ι : Type*} [Fintype ι] {dp dn : ι → Type*}
    (ψ : ∀ i, dp i ⊕ dn i → ℂ) (s : ι → ℂ)
    (hs : ∀ i u, (if u.isRight then (-1 : ℂ) else 1) * ψ i u = s i * ψ i u)
    (c : ParityTensorIdx dp dn) :
    configParitySign c * (∏ i, ψ i (c i)) = (∏ i, s i) * (∏ i, ψ i (c i)) := by
  rw [configParitySign_def, ← Finset.prod_mul_distrib]
  simp_rw [hs, Finset.prod_mul_distrib]

private lemma multiKroneckerSum_mulVec_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix (α i) (α i) ℂ) (ψ : ∀ i, α i → ℂ)
    (E : ι → ℂ) (heig : ∀ i, U i *ᵥ ψ i = E i • ψ i) :
    Matrix.multiKroneckerSum U *ᵥ (fun c : ∀ i, α i ↦ ∏ i, ψ i (c i)) =
      (∑ i, E i) • (fun c : ∀ i, α i ↦ ∏ i, ψ i (c i)) := by
  ext c
  rw [Matrix.multiKroneckerSum_def, Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  let f : α i → (∀ j, α j) := fun b ↦ Function.update c i b
  have hsub : (∑ d : ∀ j, α j, Matrix.subsystemLift i (U i) c d * (∏ j, ψ j (d j))) =
      ∑ d ∈ Finset.univ.image f, Matrix.subsystemLift i (U i) c d * (∏ j, ψ j (d j)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_).symm
    rw [Matrix.subsystemLift_apply]
    have hne : ¬ (∀ j, j ≠ i → c j = d j) := fun hall ↦ hd <|
      Finset.mem_image.mpr ⟨d i, Finset.mem_univ _, funext fun j ↦ by
        dsimp only [f]
        by_cases hji : j = i
        · subst hji; exact Function.update_self j (d j) c
        · rw [Function.update_of_ne hji, hall j hji]⟩
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Function.update_injective c i hab)]
  have hbody : (∑ b : α i, Matrix.subsystemLift i (U i) c (f b) * (∏ j, ψ j (f b j))) =
      ∑ b : α i, (U i (c i) b * ψ i b) * (∏ j ∈ Finset.univ.erase i, ψ j (c j)) :=
    Finset.sum_congr rfl fun b _ ↦ by
      have hlift : Matrix.subsystemLift i (U i) c (f b) = U i (c i) b := by
        rw [Matrix.subsystemLift_apply, ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot fun j hj ↦ (Function.update_of_ne hj b c).symm)]
        dsimp only [f]
        rw [Function.update_self]
      have hprod : (∏ j, ψ j (f b j)) = ψ i b * ∏ j ∈ Finset.univ.erase i, ψ j (c j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · dsimp only [f]; rw [Function.update_self]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_erase] at hj
          dsimp only [f]; rw [Function.update_of_ne hj.1]
      rw [hlift, hprod, mul_assoc]
  rw [hbody, ← Finset.sum_mul]
  have heig_ci : (∑ b : α i, U i (c i) b * ψ i b) = E i * ψ i (c i) := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (heig i) (c i)
  rw [heig_ci, mul_assoc, Finset.mul_prod_erase Finset.univ (fun j ↦ ψ j (c j)) (Finset.mem_univ i)]

private lemma sum_elim_bogoliubovGroundVec_dotProduct (ϑ₁ ϑ₂ : ℝ) :
    star (Sum.elim (bogoliubovGroundVec ϑ₁) (0 : Fin 2 → ℂ)) ⬝ᵥ
      Sum.elim (bogoliubovGroundVec ϑ₂) (0 : Fin 2 → ℂ) =
      (Real.cos ((ϑ₁ - ϑ₂) / 2) : ℂ) := by
  simp only [Fintype.sum_sum_type, dotProduct, Fin.sum_univ_two, Fin.isValue, Sum.elim_inl,
    Sum.elim_inr, Pi.star_apply, Pi.zero_apply, mul_zero, add_zero, bogoliubovGroundVec_apply,
    ↓reduceIte, one_ne_zero, Complex.star_def, Complex.conj_ofReal, map_neg, neg_mul, mul_neg,
    neg_neg]
  norm_cast; rw [sub_div, Real.cos_sub]

private lemma fromBlocks_pos_mulVec_sum_elim_zero {dp dn : Type*} [Fintype dp] [Fintype dn]
    (A : Matrix dp dp ℂ) (B : Matrix dn dn ℂ) (v : dp → ℂ) (c : ℂ) (hv : A *ᵥ v = c • v) :
    Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim v (0 : dn → ℂ) = c • Sum.elim v (0 : dn → ℂ) := by
  ext (a | b)
  · simpa [Matrix.mulVec, dotProduct] using congr_fun hv a
  · simp [Matrix.mulVec, dotProduct]

/-- Embedding of `isingPosGroundState m g` into the mode-graded positive-parity sector space
`EuclideanSpace ℂ (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2))`, supported
on configurations where every mode `j : Fin m` lies in the even block `Sum.inl (x j)`. -/
def isingPosSectorGroundVec (m : ℕ) (g : ℝ) :
    EuclideanSpace ℂ (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)) :=
  WithLp.toLp 2 fun c ↦
    ∏ j : Fin m,
      Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g)) 0 (c j)

/-- Definitional expansion of `isingPosSectorGroundVec`. -/
theorem isingPosSectorGroundVec_def (m : ℕ) (g : ℝ) :
    isingPosSectorGroundVec m g = WithLp.toLp 2 fun c ↦
      ∏ j : Fin m,
        Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g)) 0 (c j) := by rfl

/-- On all-even pair configurations `fun j ↦ Sum.inl (x j)`, `isingPosSectorGroundVec` agrees with
`isingPosGroundState m g x`. -/
@[simp]
theorem isingPosSectorGroundVec_apply_inl (m : ℕ) (g : ℝ) (x : Fin m → Fin 2) :
    isingPosSectorGroundVec m g (fun j ↦ Sum.inl (x j)) = isingPosGroundState m g x := by
  simp only [isingPosSectorGroundVec_def, WithLp.ofLp_toLp, Sum.elim_inl, isingPosGroundState_def,
    bcsProductState_apply_eq_prod_bogoliubovGroundVec]

/-- On any configuration where some mode `j` lies in the odd block `Sum.inr`,
`isingPosSectorGroundVec` vanishes. -/
theorem isingPosSectorGroundVec_apply_eq_zero_of_isRight {m : ℕ} {g : ℝ}
    {c : ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)} {j : Fin m}
    (hj : (c j).isRight) : isingPosSectorGroundVec m g c = 0 := by
  rw [isingPosSectorGroundVec_def, WithLp.ofLp_toLp]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hcj : c j with a | b
  · rw [hcj] at hj; simp at hj
  · rfl

/-- Inner product of `isingPosSectorGroundVec` at fields `g₁` and `g₂`. -/
theorem inner_isingPosSectorGroundVec (m : ℕ) (g₁ g₂ : ℝ) :
    ⟪isingPosSectorGroundVec m g₁, isingPosSectorGroundVec m g₂⟫_ℂ =
      (isingPosGroundOverlap m g₁ g₂ : ℂ) := by
  rw [isingPosSectorGroundVec_def, isingPosSectorGroundVec_def, inner_toLp_pi_prod,
    isingPosGroundOverlap_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ sum_elim_bogoliubovGroundVec_dotProduct _ _

/-- `isingPosSectorGroundVec m g` has unit norm. -/
@[simp]
theorem norm_isingPosSectorGroundVec (m : ℕ) (g : ℝ) : ‖isingPosSectorGroundVec m g‖ = 1 := by
  have hin : (‖isingPosSectorGroundVec m g‖ : ℂ) ^ 2 =
      ⟪isingPosSectorGroundVec m g, isingPosSectorGroundVec m g⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  have hsq : ‖isingPosSectorGroundVec m g‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]; push_cast
    rw [hin, inner_isingPosSectorGroundVec, isingPosGroundOverlap_self, Complex.ofReal_one]
  nlinarith [norm_nonneg (isingPosSectorGroundVec m g)]

/-- `isingPosSectorGroundVec m g` lies in the `+1` eigenspace of `posParityProj`. -/
@[simp]
theorem posParityProj_mulVec_isingPosSectorGroundVec (m : ℕ) (g : ℝ) :
    posParityProj *ᵥ (isingPosSectorGroundVec m g).ofLp = (isingPosSectorGroundVec m g).ofLp := by
  ext c
  rw [posParityProj_def, Matrix.mulVec_diagonal, isingPosSectorGroundVec_def, WithLp.ofLp_toLp]
  have hsign := configParitySign_mul_prod_of_mode_sign
    (fun j : Fin m ↦ Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g)) 0)
    (fun _ ↦ 1) (fun j u ↦ by rcases u with a | b <;> simp) c
  rw [Finset.prod_const_one, one_mul] at hsign
  linear_combination (1 / 2 : ℂ) * hsign

/-- Overlap fidelity of `isingPosSectorGroundVec` at `g₁, g₂` equals `isingPosGroundOverlap`. -/
@[simp]
theorem pureStateOverlapFidelity_isingPosSectorGroundVec (m : ℕ) (g₁ g₂ : ℝ) :
    pureStateOverlapFidelity (isingPosSectorGroundVec m g₁) (isingPosSectorGroundVec m g₂) =
      isingPosGroundOverlap m g₁ g₂ := by
  have hnonneg : 0 ≤ isingPosGroundOverlap m g₁ g₂ := by
    rw [← pureStateOverlapFidelity_isingPosGroundState]
    exact pureStateOverlapFidelity_nonneg _ _
  rw [pureStateOverlapFidelity_def, inner_isingPosSectorGroundVec, Complex.norm_real,
    Real.norm_of_nonneg hnonneg]

/-- `isingPosSectorGroundVec m g` is an exact eigenvector of `xyPosSectorHamiltonian m 1 g` with
ground-state eigenvalue `posGroundEnergy m 1 g`. -/
theorem xyPosSectorHamiltonian_mulVec_isingPosSectorGroundVec (m : ℕ) (g : ℝ) :
    xyPosSectorHamiltonian m 1 g *ᵥ (isingPosSectorGroundVec m g).ofLp =
      (posGroundEnergy m 1 g : ℂ) • (isingPosSectorGroundVec m g).ofLp := by
  rw [xyPosSectorHamiltonian_def, isingPosSectorGroundVec_def, WithLp.ofLp_toLp]
  have hmode (j : Fin m) : xyModeHamiltonian 1 g (posMomentum m j) *ᵥ
      Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g)) 0 =
      ((-2 * xyModeEnergy 1 g (posMomentum m j) : ℝ) : ℂ) •
        Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g)) 0 := by
    rw [xyModeHamiltonian_def, parityModeMatrix_def,
      isingBogoliubovAngle_eq_xyBogoliubovAngle (posMomentum_mem_Ioo m j) g]
    exact fromBlocks_pos_mulVec_sum_elim_zero _ _ _ _
      (xyModeHamiltonianPosBlock_mulVec_bogoliubovGroundVec
        (cos_xyBogoliubovAngle_mul_xyModeEnergy 1 g _)
        (sin_xyBogoliubovAngle_mul_xyModeEnergy 1 g _))
  rw [multiKroneckerSum_mulVec_prod _ _ _ hmode]
  congr 1; rw [posGroundEnergy_def]; push_cast; rw [Finset.mul_sum]

/-- Single-mode components of `isingNegSectorGroundVec`: interior pair modes in
`bogoliubovGroundVec` on the even block, boundary mode $0$ (`Sum.inr false`) in the odd occupied
state `Sum.inr 0`, and boundary mode $\pi$ (`Sum.inr true`) in the even vacuum state `Sum.inl 0`. -/
def negSectorModeGroundVec (m : ℕ) (g : ℝ) :
    ∀ i : NegModeIdx m, NegModeDim m i ⊕ NegModeDim m i → ℂ
  | Sum.inl j =>
      Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (negMomentum m j) g)) (0 : Fin 2 → ℂ)
  | Sum.inr false => Sum.elim (0 : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (1 : ℂ))
  | Sum.inr true => Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (0 : Fin 1 → ℂ)

@[simp, grind =]
theorem negSectorModeGroundVec_inl (m : ℕ) (g : ℝ) (j : Fin (m - 1)) :
    negSectorModeGroundVec m g (Sum.inl j) =
      Sum.elim (bogoliubovGroundVec (isingBogoliubovAngle (negMomentum m j) g))
        (0 : Fin 2 → ℂ) := by rfl

@[simp, grind =]
theorem negSectorModeGroundVec_inr_false (m : ℕ) (g : ℝ) :
    negSectorModeGroundVec m g (Sum.inr false) =
      Sum.elim (0 : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) := by rfl

@[simp, grind =]
theorem negSectorModeGroundVec_inr_true (m : ℕ) (g : ℝ) :
    negSectorModeGroundVec m g (Sum.inr true) =
      Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (0 : Fin 1 → ℂ) := by rfl

/-- Embedding of `isingNegGroundState m g` into the mode-graded negative-parity sector space
`EuclideanSpace ℂ (ParityTensorIdx (NegModeDim m) (NegModeDim m))`. -/
def isingNegSectorGroundVec (m : ℕ) (g : ℝ) :
    EuclideanSpace ℂ (ParityTensorIdx (NegModeDim m) (NegModeDim m)) :=
  WithLp.toLp 2 fun c ↦ ∏ i : NegModeIdx m, negSectorModeGroundVec m g i (c i)

/-- Definitional expansion of `isingNegSectorGroundVec`. -/
theorem isingNegSectorGroundVec_def (m : ℕ) (g : ℝ) :
    isingNegSectorGroundVec m g =
      WithLp.toLp 2 fun c ↦ ∏ i : NegModeIdx m, negSectorModeGroundVec m g i (c i) := by rfl

/-- Canonical basis lift mapping an interior pair configuration `x : Fin (m - 1) → Fin 2` to the
negative-parity sector configuration with `Sum.inl (x j)` on interior modes, odd `Sum.inr 0` at
momentum $0$, and even `Sum.inl 0` at momentum $\pi$. -/
def negSectorBasisConfig (m : ℕ) (x : Fin (m - 1) → Fin 2) :
    ParityTensorIdx (NegModeDim m) (NegModeDim m)
  | Sum.inl j => Sum.inl (x j)
  | Sum.inr false => Sum.inr 0
  | Sum.inr true => Sum.inl 0

/-- On `negSectorBasisConfig m x`, `isingNegSectorGroundVec m g` equals the amplitude
`isingNegGroundState m g (1, 0, x)`. -/
@[simp]
theorem isingNegSectorGroundVec_apply_negSectorBasisConfig (m : ℕ) (g : ℝ)
    (x : Fin (m - 1) → Fin 2) :
    isingNegSectorGroundVec m g (negSectorBasisConfig m x) =
      isingNegGroundState m g (1, 0, x) := by
  rw [isingNegSectorGroundVec_def, WithLp.ofLp_toLp, Fintype.prod_sum_type, Fintype.prod_bool]
  simp [negSectorBasisConfig, isingNegGroundState_def]

/-- Inner product of `isingNegSectorGroundVec` at fields `g₁` and `g₂`. -/
theorem inner_isingNegSectorGroundVec (m : ℕ) (g₁ g₂ : ℝ) :
    ⟪isingNegSectorGroundVec m g₁, isingNegSectorGroundVec m g₂⟫_ℂ =
      (isingNegGroundOverlap m g₁ g₂ : ℂ) := by
  rw [isingNegSectorGroundVec_def, isingNegSectorGroundVec_def, inner_toLp_pi_prod,
    Fintype.prod_sum_type, Fintype.prod_bool, isingNegGroundOverlap_def, Complex.ofReal_prod]
  have hb0 : star (negSectorModeGroundVec m g₁ (Sum.inr false)) ⬝ᵥ
      negSectorModeGroundVec m g₂ (Sum.inr false) = 1 := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hbpi : star (negSectorModeGroundVec m g₁ (Sum.inr true)) ⬝ᵥ
      negSectorModeGroundVec m g₂ (Sum.inr true) = 1 := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hb0, hbpi, mul_one, mul_one]
  exact Finset.prod_congr rfl fun j _ ↦ sum_elim_bogoliubovGroundVec_dotProduct _ _

/-- `isingNegSectorGroundVec m g` has unit norm. -/
@[simp]
theorem norm_isingNegSectorGroundVec (m : ℕ) (g : ℝ) : ‖isingNegSectorGroundVec m g‖ = 1 := by
  have hin : (‖isingNegSectorGroundVec m g‖ : ℂ) ^ 2 =
      ⟪isingNegSectorGroundVec m g, isingNegSectorGroundVec m g⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  have hsq : ‖isingNegSectorGroundVec m g‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]; push_cast
    rw [hin, inner_isingNegSectorGroundVec, isingNegGroundOverlap_self, Complex.ofReal_one]
  nlinarith [norm_nonneg (isingNegSectorGroundVec m g)]

/-- `isingNegSectorGroundVec m g` lies in the `+1` eigenspace of `negParityProj` (negative total
parity). -/
@[simp]
theorem negParityProj_mulVec_isingNegSectorGroundVec (m : ℕ) (g : ℝ) :
    negParityProj *ᵥ (isingNegSectorGroundVec m g).ofLp = (isingNegSectorGroundVec m g).ofLp := by
  ext c
  rw [negParityProj_def, Matrix.mulVec_diagonal, isingNegSectorGroundVec_def, WithLp.ofLp_toLp]
  let s : NegModeIdx m → ℂ := fun i ↦ match i with
    | Sum.inl _ => 1
    | Sum.inr false => -1
    | Sum.inr true => 1
  have hsign := configParitySign_mul_prod_of_mode_sign (negSectorModeGroundVec m g) s
    (fun i u ↦ by rcases i with j | (_ | _) <;> rcases u with a | b <;> simp [s]) c
  have hsprod : (∏ i : NegModeIdx m, s i) = -1 := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]; simp [s]
  rw [hsprod] at hsign
  linear_combination -(1 / 2 : ℂ) * hsign

/-- Overlap fidelity of `isingNegSectorGroundVec` at `g₁, g₂` equals `isingNegGroundOverlap`. -/
@[simp]
theorem pureStateOverlapFidelity_isingNegSectorGroundVec (m : ℕ) (g₁ g₂ : ℝ) :
    pureStateOverlapFidelity (isingNegSectorGroundVec m g₁) (isingNegSectorGroundVec m g₂) =
      isingNegGroundOverlap m g₁ g₂ := by
  have hnonneg : 0 ≤ isingNegGroundOverlap m g₁ g₂ := by
    rw [← pureStateOverlapFidelity_isingNegGroundState]
    exact pureStateOverlapFidelity_nonneg _ _
  rw [pureStateOverlapFidelity_def, inner_isingNegSectorGroundVec, Complex.norm_real,
    Real.norm_of_nonneg hnonneg]

/-- `isingNegSectorGroundVec m g` is an exact eigenvector of `xyNegSectorHamiltonian m 1 g` with
ground-state eigenvalue `negGroundEnergy m 1 g` for all `g : ℝ`. -/
theorem xyNegSectorHamiltonian_mulVec_isingNegSectorGroundVec (m : ℕ) (g : ℝ) :
    xyNegSectorHamiltonian m 1 g *ᵥ (isingNegSectorGroundVec m g).ofLp =
      (negGroundEnergy m 1 g : ℂ) • (isingNegSectorGroundVec m g).ofLp := by
  rw [xyNegSectorHamiltonian_def, isingNegSectorGroundVec_def, WithLp.ofLp_toLp]
  let E : NegModeIdx m → ℂ := fun i ↦ match i with
    | Sum.inl j => ((-2 * xyModeEnergy 1 g (negMomentum m j) : ℝ) : ℂ)
    | Sum.inr false => ((g - 1 : ℝ) : ℂ)
    | Sum.inr true => ((-1 - g : ℝ) : ℂ)
  have hmode (i : NegModeIdx m) :
      Matrix.fromBlocks (xyNegModeHamPosBlock m 1 g i) 0 0 (xyNegModeHamNegBlock m g i) *ᵥ
          negSectorModeGroundVec m g i =
        E i • negSectorModeGroundVec m g i := by
    rcases i with j | (_ | _)
    · rw [xyNegModeHamPosBlock_inl, xyNegModeHamNegBlock_inl, negSectorModeGroundVec_inl,
        isingBogoliubovAngle_eq_xyBogoliubovAngle (negMomentum_mem_Ioo m j) g]
      exact fromBlocks_pos_mulVec_sum_elim_zero _ _ _ _
        (xyModeHamiltonianPosBlock_mulVec_bogoliubovGroundVec
          (cos_xyBogoliubovAngle_mul_xyModeEnergy 1 g _)
          (sin_xyBogoliubovAngle_mul_xyModeEnergy 1 g _))
    · ext (a | b)
      · fin_cases a; simp [E, Matrix.mulVec, dotProduct]
      · fin_cases b; simp [E, Matrix.mulVec, dotProduct]
    · ext (a | b)
      · fin_cases a; simp [E, Matrix.mulVec, dotProduct]
      · fin_cases b; simp [E, Matrix.mulVec, dotProduct]
  rw [multiKroneckerSum_mulVec_prod _ _ _ hmode]
  congr 1; rw [Fintype.sum_sum_type, Fintype.sum_bool, negGroundEnergy_def]
  simp only [E]; push_cast; rw [Finset.mul_sum]; ring

end IsingGroundStates

end Papers.arxiv_2105_05055
