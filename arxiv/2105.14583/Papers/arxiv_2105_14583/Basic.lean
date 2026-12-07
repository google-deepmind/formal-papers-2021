module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Groß, "A Note On The Randomized
   Kaczmarz Method With A Partially Weighted Selection Step", arXiv:2105.14583,
   https://arxiv.org/abs/2105.14583. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Foundations for Standardized Kaczmarz Iterations

This module formalizes the foundational objects, equations, and one-step Euclidean error identities
from Section 1 and Appendix A of Jürgen Groß,
*A Note On The Randomized Kaczmarz Method With A Partially Weighted Selection Step*
(`arXiv:2105.14583`):

1. **Consistent linear systems & standardized matrices** (`IsConsistentSystem`,
   `IsFullColumnRank`, `rowNormal`, `IsStandardized`, `frobeniusNormSq`, `classicalRKProb`):
   models `A x = b` (`(E1)`) over `EuclideanSpace 𝕜 (Fin n)` (`[RCLike 𝕜]`, specializing to `ℂ`
   and `ℝ`), where `rowNormal A i` is the conjugate-transpose of row `i` so that
   `⟪rowNormal A i, z⟫_𝕜 = (A.mulVec z.ofLp) i`, bridges `frobeniusNormSq A` to Mathlib's
   Frobenius norm (`‖A‖ ^ 2`), proves `frobeniusNormSq A = m` when `A` is standardized, and shows
   that the Strohmer–Vershynin probabilities `‖rowNormal A i‖ ^ 2 / frobeniusNormSq A` reduce to
   `1 / m`.
2. **General, cyclic, and standardized Kaczmarz steps** (`kaczmarzStepGen`, `kaczmarzStepStd`,
   `cyclicRowIndex`, `cyclicKaczmarzIterate`, `kaczmarzTrajectory`): formalizes `(E2)`, cyclic
   ART indexing `(k mod m) + 1` (0-indexed `k % m`), reduction of `kaczmarzStepGen` to
   `kaczmarzStepStd` for standardized matrices, and a bridge to `Matrix.kaczmarzStep` over `ℝ`.
3. **Residuals & Euclidean norm-squared identities** (`residualVec`, `residualEntry`,
   `norm_residualEntry_eq_norm_inner_error`, `norm_sq_kaczmarzStepStd_sub_eq`,
   `residualEntry_kaczmarzStepStd_self_eq_zero`, `norm_sq_kaczmarzTrajectory_sub_antitone`):
   proves `‖b i - ⟪rowNormal A i, x_k⟫_𝕜‖ = ‖⟪rowNormal A i, x_k - x⟫_𝕜‖`, the exact
   Pythagorean drop `‖x_{k+1} - x‖ ^ 2 = ‖x_k - x‖ ^ 2 - ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2`,
   post-update zero residual `r_{k+1}(i) = 0`, and trajectory error monotonicity.

## Main declarations

- `IsConsistentSystem`, `IsFullColumnRank`, `rowNormal`, `IsStandardized`, `frobeniusNormSq`,
  `frobeniusNormSq_eq_frobenius_norm_sq`, `classicalRKProb`,
  `classicalRKProb_eq_inv_of_isStandardized`.
- `kaczmarzStepGen`, `kaczmarzStepStd`, `cyclicRowIndex`, `cyclicKaczmarzIterate`,
  `kaczmarzTrajectory`.
- `residualVec`, `residualEntry`, `norm_residualEntry_eq_norm_inner_error`,
  `norm_sq_kaczmarzStepStd_sub_eq`, `norm_sq_kaczmarzStepStd_sub_le`,
  `residualEntry_kaczmarzStepStd_self_eq_zero`, `norm_sq_kaczmarzTrajectory_sub_antitone`.

## Source correspondence

- `Kaczmarz.tex` (`arXiv:2105.14583`):
  - Section 1, `(E1)`: `IsConsistentSystem`, `IsFullColumnRank`,
    `injective_mulVec_of_isFullColumnRank`.
  - Section 1, `(E2)` & cyclic ART: `kaczmarzStepGen`, `cyclicRowIndex`,
    `cyclicKaczmarzIterate`.
  - Section 1, standardized matrices: `rowNormal`, `IsStandardized`,
    `frobeniusNormSq`, `frobeniusNormSq_eq_frobenius_norm_sq`,
    `frobeniusNormSq_eq_card_of_isStandardized`, `classicalRKProb`,
    `classicalRKProb_eq_inv_of_isStandardized`, `kaczmarzStepGen_eq_kaczmarzStepStd`.
  - Section 2, `(E3)`: `residualVec`, `residualEntry`,
    `residualEntry_eq_residualVec`.
  - Section 3, Remark on `r_{k+1}(i) = 0`:
    `residualEntry_kaczmarzStepStd_self_eq_zero`.
  - Appendix A, residual-error and norm-squared drop identities:
    `norm_residualEntry_eq_norm_inner_error`, `norm_sq_kaczmarzStepStd_sub_eq`,
    `norm_sq_kaczmarzStepStd_sub_le`, `norm_sq_kaczmarzTrajectory_sub_antitone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14583

open scoped InnerProductSpace

section LinearSystem

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Consistency of the linear system `A x = b` in `EuclideanSpace 𝕜 (Fin n)`. -/
@[expose] def IsConsistentSystem (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) : Prop :=
  ∃ x : EuclideanSpace 𝕜 (Fin n), A.mulVec x.ofLp = b

/-- Characterization of `IsConsistentSystem A b`. -/
theorem isConsistentSystem_iff (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) :
    IsConsistentSystem A b ↔ ∃ x : EuclideanSpace 𝕜 (Fin n), A.mulVec x.ofLp = b :=
  Iff.rfl

/-- Full column rank `rank(A) = n` of a matrix `A ∈ 𝕜^{m × n}`. -/
@[expose] def IsFullColumnRank (A : Matrix (Fin m) (Fin n) 𝕜) : Prop :=
  A.rank = n

/-- Characterization of `IsFullColumnRank A` as `A.rank = n`. -/
theorem isFullColumnRank_iff (A : Matrix (Fin m) (Fin n) 𝕜) :
    IsFullColumnRank A ↔ A.rank = n :=
  Iff.rfl

/-- Full column rank implies injectivity of `x ↦ A.mulVec x.ofLp` on `EuclideanSpace 𝕜 (Fin n)`. -/
theorem injective_mulVec_of_isFullColumnRank {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsFullColumnRank A) :
    Function.Injective (fun x : EuclideanSpace 𝕜 (Fin n) ↦ A.mulVec x.ofLp) := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simp only [Module.finrank_pi, Fintype.card_fin] at hdim
    have hrank : Module.finrank 𝕜 (LinearMap.range A.mulVecLin) = n := hA
    have hker_dim : Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker_dim
  intro x y hxy
  dsimp only at hxy
  have hdiff : x.ofLp - y.ofLp ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hxy, sub_self]
  rw [hker, Submodule.mem_bot, sub_eq_zero] at hdiff
  exact WithLp.ofLp_injective 2 hdiff

/-- Uniqueness of the solution to a consistent full-column-rank linear system `A x = b`. -/
theorem unique_solution_of_isFullColumnRank {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsFullColumnRank A) {b : Fin m → 𝕜} {x₁ x₂ : EuclideanSpace 𝕜 (Fin n)}
    (hx₁ : A.mulVec x₁.ofLp = b) (hx₂ : A.mulVec x₂.ofLp = b) :
    x₁ = x₂ :=
  injective_mulVec_of_isFullColumnRank hA (hx₁.trans hx₂.symm)

/-- The `i`-th row of `A` viewed as a column vector `a_i ∈ EuclideanSpace 𝕜 (Fin n)` via conjugate
transposition so that the Hermitian inner product `⟪a_i, z⟫_𝕜` equals `(A z)_i`. -/
@[expose] noncomputable def rowNormal (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (star (A i))

/-- Definitional formula for `rowNormal`. -/
theorem rowNormal_def (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    rowNormal A i = WithLp.toLp 2 (star (A i)) :=
  rfl

/-- Coordinate evaluation of `rowNormal A i`. -/
@[simp, grind =]
theorem rowNormal_ofLp_apply (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    (rowNormal A i).ofLp j = star (A i j) :=
  rfl

/-- Over `ℝ`, `rowNormal A i` is directly `WithLp.toLp 2 (A i)`. -/
theorem rowNormal_real_eq (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNormal A i = WithLp.toLp 2 (A i) := by
  ext j; simp

/-- Fundamental inner-product identity `⟪a_i, z⟫_𝕜 = (A z)_i`. -/
@[simp, grind =]
theorem inner_rowNormal_eq_mulVec (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m)
    (z : EuclideanSpace 𝕜 (Fin n)) :
    ⟪rowNormal A i, z⟫_𝕜 = (A.mulVec z.ofLp) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, rowNormal_def, WithLp.ofLp_toLp, star_star,
    dotProduct_comm]
  rfl

/-- A matrix `A` is *standardized* if every row has unit Euclidean norm (`‖a_i‖_2 = 1`). -/
@[expose] def IsStandardized (A : Matrix (Fin m) (Fin n) 𝕜) : Prop :=
  ∀ i : Fin m, ‖rowNormal A i‖ = 1

/-- Characterization of `IsStandardized A`. -/
theorem isStandardized_iff (A : Matrix (Fin m) (Fin n) 𝕜) :
    IsStandardized A ↔ ∀ i : Fin m, ‖rowNormal A i‖ = 1 :=
  Iff.rfl

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i=1}^m ‖a_i‖_2^2`. -/
@[expose] noncomputable def frobeniusNormSq (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ i : Fin m, ‖rowNormal A i‖ ^ 2

/-- Definitional formula for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    frobeniusNormSq A = ∑ i : Fin m, ‖rowNormal A i‖ ^ 2 :=
  rfl

/-- Bridge showing `frobeniusNormSq A` coincides with the squared Mathlib Frobenius norm
`‖A‖ ^ 2`. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq (A : Matrix (Fin m) (Fin n) 𝕜) :
    frobeniusNormSq A =
      @Norm.norm (Matrix (Fin m) (Fin n) 𝕜)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm A ^ 2 := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin m) (n := Fin n) (α := 𝕜)
  have hnorm : ‖A‖ = (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Matrix.frobenius_norm_def A
  have hrow (i : Fin m) : ‖rowNormal A i‖ ^ 2 = ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [rowNormal_def, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [frobeniusNormSq_def, hnorm]
  simp_rw [hrow, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt hsum_nn).symm

/-- For a standardized matrix `A ∈ 𝕜^{m × n}`, `‖A‖_F^2 = m`. -/
theorem frobeniusNormSq_eq_card_of_isStandardized {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsStandardized A) :
    frobeniusNormSq A = (m : ℝ) := by
  simp [frobeniusNormSq_def, hA _]

/-- Classical Strohmer–Vershynin row selection probability `‖a_i‖_2^2 / ‖A‖_F^2`. -/
@[expose] noncomputable def classicalRKProb (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) : ℝ :=
  ‖rowNormal A i‖ ^ 2 / frobeniusNormSq A

/-- Definitional formula for `classicalRKProb`. -/
theorem classicalRKProb_def (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    classicalRKProb A i = ‖rowNormal A i‖ ^ 2 / frobeniusNormSq A :=
  rfl

/-- For a standardized matrix `A`, the classical randomized Kaczmarz probability reduces to
`1 / m`. -/
theorem classicalRKProb_eq_inv_of_isStandardized {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsStandardized A) (i : Fin m) :
    classicalRKProb A i = 1 / (m : ℝ) := by
  rw [classicalRKProb_def, hA i, one_pow, frobeniusNormSq_eq_card_of_isStandardized hA]

end LinearSystem

section KaczmarzSteps

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Residual vector `r = b - A x_k`. -/
@[expose] noncomputable def residualVec (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) : Fin m → 𝕜 :=
  b - A.mulVec x.ofLp

/-- Definitional formula for `residualVec`. -/
theorem residualVec_def (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    residualVec A b x = b - A.mulVec x.ofLp :=
  rfl

/-- Individual residual entry `r_k(i) := b_i - ⟪a_i, x_k⟫_𝕜`. -/
@[expose] noncomputable def residualEntry (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) : 𝕜 :=
  b i - ⟪rowNormal A i, x⟫_𝕜

/-- Definitional formula for `residualEntry`. -/
theorem residualEntry_def (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    residualEntry A b x i = b i - ⟪rowNormal A i, x⟫_𝕜 :=
  rfl

/-- `residualEntry A b x i` equals the `i`-th entry of `residualVec A b x`. -/
@[simp, grind =]
theorem residualEntry_eq_residualVec (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    residualEntry A b x i = residualVec A b x i := by
  simp [residualEntry_def, residualVec_def]

/-- When `A x = b`, `residualEntry A b x_k i = - ⟪a_i, x_k - x⟫_𝕜`. -/
theorem residualEntry_eq_neg_inner_error {A : Matrix (Fin m) (Fin n) 𝕜} {b : Fin m → 𝕜}
    {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    residualEntry A b x_k i = - ⟪rowNormal A i, x_k - x⟫_𝕜 := by
  have hbi : b i = ⟪rowNormal A i, x⟫_𝕜 := by
    rw [inner_rowNormal_eq_mulVec, hx]
  rw [residualEntry_def, hbi, inner_sub_right, neg_sub]

/-- Residual-error norm identity: `‖b_i - ⟪a_i, x_k⟫_𝕜‖ = ‖⟪a_i, x_k - x⟫_𝕜‖`. -/
theorem norm_residualEntry_eq_norm_inner_error {A : Matrix (Fin m) (Fin n) 𝕜} {b : Fin m → 𝕜}
    {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    ‖residualEntry A b x_k i‖ = ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ := by
  rw [residualEntry_eq_neg_inner_error hx x_k i, norm_neg]

/-- General Kaczmarz row-action update:
`x_{k+1} = x_k + ((b_i - ⟪a_i, x_k⟫_𝕜) / ‖a_i‖_2^2) • a_i`. -/
@[expose] noncomputable def kaczmarzStepGen (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) : EuclideanSpace 𝕜 (Fin n) :=
  x + ((residualEntry A b x i) / ((‖rowNormal A i‖ ^ 2 : ℝ) : 𝕜)) • rowNormal A i

/-- Definitional formula for `kaczmarzStepGen`. -/
theorem kaczmarzStepGen_def (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    kaczmarzStepGen A b x i =
      x + ((residualEntry A b x i) / ((‖rowNormal A i‖ ^ 2 : ℝ) : 𝕜)) • rowNormal A i :=
  rfl

/-- Standardized Kaczmarz row-action update: `x_{k+1} = x_k + r_k(i) • a_i`. -/
@[expose] noncomputable def kaczmarzStepStd (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) : EuclideanSpace 𝕜 (Fin n) :=
  x + (residualEntry A b x i) • rowNormal A i

/-- Definitional formula for `kaczmarzStepStd`. -/
theorem kaczmarzStepStd_def (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    kaczmarzStepStd A b x i = x + (residualEntry A b x i) • rowNormal A i :=
  rfl

/-- For a standardized matrix `A`, `kaczmarzStepGen` coincides with `kaczmarzStepStd`. -/
theorem kaczmarzStepGen_eq_kaczmarzStepStd {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsStandardized A) (b : Fin m → 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    kaczmarzStepGen A b x i = kaczmarzStepStd A b x i := by
  simp [kaczmarzStepGen_def, kaczmarzStepStd_def, hA i]

/-- Over `ℝ`, `kaczmarzStepGen` coincides with `Matrix.kaczmarzStep`. -/
theorem kaczmarzStepGen_real_eq_matrix_kaczmarzStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (kaczmarzStepGen A b x i).ofLp = Matrix.kaczmarzStep (A i) (b i) x.ofLp := by
  ext j
  have hnorm : ‖rowNormal A i‖ ^ 2 = A i ⬝ᵥ A i := by
    rw [← real_inner_self_eq_norm_sq, rowNormal_real_eq, EuclideanSpace.inner_toLp_toLp,
      star_trivial]
  have hres : residualEntry A b x i = -(A i ⬝ᵥ x.ofLp - b i) := by
    rw [residualEntry_def, inner_rowNormal_eq_mulVec]
    change b i - A i ⬝ᵥ x.ofLp = -(A i ⬝ᵥ x.ofLp - b i)
    ring
  simp only [kaczmarzStepGen_def, Matrix.kaczmarzStep_def, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rowNormal_ofLp_apply, star_trivial,
    hnorm, hres, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- Cyclic Kaczmarz / ART row index `i = (k mod m) + 1` (0-indexed `k % m`). -/
@[expose] def cyclicRowIndex (m : ℕ) [NeZero m] (k : ℕ) : Fin m :=
  ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩

/-- Definitional formula for `cyclicRowIndex`. -/
theorem cyclicRowIndex_def (m : ℕ) [NeZero m] (k : ℕ) :
    (cyclicRowIndex m k : ℕ) = k % m :=
  rfl

/-- Deterministic cyclic Kaczmarz / ART iterate sequence starting from `x₀`. -/
@[expose] noncomputable def cyclicKaczmarzIterate (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    [NeZero m] (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → EuclideanSpace 𝕜 (Fin n)
  | 0 => x₀
  | k + 1 => kaczmarzStepGen A b (cyclicKaczmarzIterate A b x₀ k) (cyclicRowIndex m k)

/-- Zero-step evaluation of `cyclicKaczmarzIterate`. -/
@[simp, grind =]
theorem cyclicKaczmarzIterate_zero (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    [NeZero m] (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    cyclicKaczmarzIterate A b x₀ 0 = x₀ :=
  rfl

/-- Successor step of `cyclicKaczmarzIterate`. -/
@[simp, grind =]
theorem cyclicKaczmarzIterate_succ (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    [NeZero m] (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    cyclicKaczmarzIterate A b x₀ (k + 1) =
      kaczmarzStepGen A b (cyclicKaczmarzIterate A b x₀ k) (cyclicRowIndex m k) :=
  rfl

/-- Exact error-vector propagation for a standardized Kaczmarz step:
`x_{k+1} - x = (x_k - x) - ⟪a_i, x_k - x⟫_𝕜 • a_i`. -/
theorem kaczmarzStepStd_sub_eq {A : Matrix (Fin m) (Fin n) 𝕜} {b : Fin m → 𝕜}
    {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    kaczmarzStepStd A b x_k i - x =
      (x_k - x) - ⟪rowNormal A i, x_k - x⟫_𝕜 • rowNormal A i := by
  rw [kaczmarzStepStd_def, residualEntry_eq_neg_inner_error hx x_k i, neg_smul, ← sub_eq_add_neg]
  abel

/-- Norm-squared reduction identity for standardized Kaczmarz:
`‖x_{k+1} - x‖_2^2 = ‖x_k - x‖_2^2 - ‖⟪a_i, x_k - x⟫_𝕜‖^2`. -/
theorem norm_sq_kaczmarzStepStd_sub_eq {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    ‖kaczmarzStepStd A b x_k i - x‖ ^ 2 =
      ‖x_k - x‖ ^ 2 - ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2 := by
  let d := x_k - x
  let c := ⟪rowNormal A i, d⟫_𝕜
  have hdiff : kaczmarzStepStd A b x_k i - x = d - c • rowNormal A i :=
    kaczmarzStepStd_sub_eq hx x_k i
  have hinner : ⟪d, c • rowNormal A i⟫_𝕜 = c * star c := by
    rw [inner_smul_right]
    have hconj : ⟪d, rowNormal A i⟫_𝕜 = star c := (inner_conj_symm d (rowNormal A i)).symm
    rw [hconj]
  have hre : RCLike.re ⟪d, c • rowNormal A i⟫_𝕜 = ‖c‖ ^ 2 := by
    rw [hinner, mul_comm, show star c * c = starRingEnd 𝕜 c * c from rfl, RCLike.conj_mul]
    norm_cast
  rw [hdiff, norm_sub_sq (𝕜 := 𝕜), hre, norm_smul, hA i, mul_one]
  ring

/-- Every standardized Kaczmarz step is monotonically non-increasing in squared Euclidean error. -/
theorem norm_sq_kaczmarzStepStd_sub_le {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    ‖kaczmarzStepStd A b x_k i - x‖ ^ 2 ≤ ‖x_k - x‖ ^ 2 := by
  rw [norm_sq_kaczmarzStepStd_sub_eq hA hx x_k i]
  exact sub_le_self _ (sq_nonneg _)

/-- Selecting row `i` at step `k` annihilates its next residual `r_{k+1}(i) = 0`. -/
theorem residualEntry_kaczmarzStepStd_self_eq_zero {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsStandardized A) (b : Fin m → 𝕜) (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    residualEntry A b (kaczmarzStepStd A b x_k i) i = 0 := by
  rw [residualEntry_def, kaczmarzStepStd_def, inner_add_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hA i]
  simp [residualVec_def]

/-- Deterministic trajectory of standardized Kaczmarz updates along a row-selection sequence
`ω : ℕ → Fin m`. -/
@[expose] noncomputable def kaczmarzTrajectory (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (ω : ℕ → Fin m) : ℕ → EuclideanSpace 𝕜 (Fin n)
  | 0 => x₀
  | k + 1 => kaczmarzStepStd A b (kaczmarzTrajectory A b x₀ ω k) (ω k)

/-- Zero-step evaluation of `kaczmarzTrajectory`. -/
@[simp, grind =]
theorem kaczmarzTrajectory_zero (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (ω : ℕ → Fin m) :
    kaczmarzTrajectory A b x₀ ω 0 = x₀ :=
  rfl

/-- Successor step of `kaczmarzTrajectory`. -/
@[simp, grind =]
theorem kaczmarzTrajectory_succ (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (ω : ℕ → Fin m) (k : ℕ) :
    kaczmarzTrajectory A b x₀ ω (k + 1) =
      kaczmarzStepStd A b (kaczmarzTrajectory A b x₀ ω k) (ω k) :=
  rfl

/-- Along any row-selection sequence `ω`, the squared error `‖x_k(ω) - x‖^2` is monotonically
non-increasing in `k`. -/
theorem norm_sq_kaczmarzTrajectory_sub_antitone {A : Matrix (Fin m) (Fin n) 𝕜}
    (hA : IsStandardized A) {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : A.mulVec x.ofLp = b) (x₀ : EuclideanSpace 𝕜 (Fin n)) (ω : ℕ → Fin m) :
    Antitone (fun k ↦ ‖kaczmarzTrajectory A b x₀ ω k - x‖ ^ 2) :=
  antitone_nat_of_succ_le fun k ↦ norm_sq_kaczmarzStepStd_sub_le hA hx _ (ω k)

end KaczmarzSteps

end Papers.arxiv_2105_14583
