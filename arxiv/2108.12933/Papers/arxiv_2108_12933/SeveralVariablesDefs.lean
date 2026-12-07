module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multivariate Weak Local Uniform Differentiability: Core Definitions

This module establishes the foundational definitions and basic algebraic and topological
infrastructure for multivariate calculus over an ordered field `𝒩` under standard Lean axioms,
following Sections 2 and 3 of Khodr Shamseddine, *On the analyticity of $\mathrm{WLUD}^\infty$
functions of one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field*, `arXiv:2108.12933v2`.

## Main declarations

* `Nonarchimedean.maxNorm`, `Nonarchimedean.maxBall`: maximum coordinate norm and open balls on
  `Fin n → 𝒩`, with openness and product-neighborhood basis characterizations.
* `Nonarchimedean.truncCoords`, `Nonarchimedean.tailCoords`, `Nonarchimedean.joinCoords`,
  `Nonarchimedean.truncLinearMap`, `Nonarchimedean.tailLinearMap`, `Nonarchimedean.joinLinearMap`:
  coordinate-splitting projections, pairings, and linear maps.
* `Nonarchimedean.HasPartialDerivAt`, `Nonarchimedean.IsPartialDiffAt`,
  `Nonarchimedean.partialDeriv`, `Nonarchimedean.HasFrechetDerivAt`,
  `Nonarchimedean.IsFrechetDiffAt`, `Nonarchimedean.frechetDeriv`,
  `Nonarchimedean.HasScalarFrechetDerivAt`, `Nonarchimedean.IsScalarFrechetDiffAt`,
  `Nonarchimedean.scalarFrechetDeriv`, `Nonarchimedean.gradVec`: partial and Fréchet derivatives.
* `Nonarchimedean.jacobianMatrix`, `Nonarchimedean.jacobianDet`,
  `Nonarchimedean.tailJacobianMatrix`, `Nonarchimedean.tailJacobianDet`: full and
  trailing-variable Jacobian matrices and determinants.
* `Nonarchimedean.iterPartialDeriv`, `Nonarchimedean.dirIterDeriv`,
  `Nonarchimedean.HasMvIterDiffOn`, `Nonarchimedean.HasMvIterDiffInftyOn`,
  `Nonarchimedean.mvTaylorPoly`: iterated partial derivatives, directional differential operators,
  and multivariate Taylor polynomials.
* `Nonarchimedean.IsWLUDMapAt`, `Nonarchimedean.IsWLUDMapOn`, `Nonarchimedean.IsWLUDMvAt`,
  `Nonarchimedean.IsWLUDMvOn`, `Nonarchimedean.IsWLUDMvOrderWithRadiusAt`,
  `Nonarchimedean.IsWLUDMvOrderAt`, `Nonarchimedean.IsWLUDMvOrderOn`,
  `Nonarchimedean.IsWLUDMvInftyAt`, `Nonarchimedean.IsWLUDMvInftyOn`: multivariate weak local
  uniform differentiability of first, finite, and infinite order.

## Source correspondence

* Section 2, Notation 1 (Jacobian matrix and determinant): `Nonarchimedean.jacobianMatrix`,
  `Nonarchimedean.jacobianDet`.
* Section 2, Definition ``: `Nonarchimedean.IsWLUDMapAt`,
  `Nonarchimedean.IsWLUDMapOn`.
* Section 2, Notation 2 (coordinate truncation and trailing Jacobian determinant):
  `Nonarchimedean.truncCoords`, `Nonarchimedean.tailCoords`, `Nonarchimedean.joinCoords`,
  `Nonarchimedean.tailJacobianMatrix`, `Nonarchimedean.tailJacobianDet`.
* Section 3, Definitions ``, ``, ``:
  `Nonarchimedean.IsWLUDMvAt`, `Nonarchimedean.IsWLUDMvOn`,
  `Nonarchimedean.IsWLUDMvOrderWithRadiusAt`, `Nonarchimedean.IsWLUDMvOrderAt`,
  `Nonarchimedean.IsWLUDMvOrderOn`, `Nonarchimedean.IsWLUDMvInftyAt`,
  `Nonarchimedean.IsWLUDMvInftyOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

/-! ### Maximum norm and open balls on `Fin n → 𝒩` -/

section MaxNormDefs

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

/-- Maximum coordinate norm `|v| = max_{i} |v_i|` on `Fin n → 𝒩` (with `0` for `n = 0`). -/
def maxNorm {n : ℕ} (v : Fin n → 𝒩) : 𝒩 :=
  (Finset.univ : Finset (Fin n)).fold max 0 (fun i ↦ |v i|)

/-- Unfolding lemma for `maxNorm`. -/
theorem maxNorm_def {n : ℕ} (v : Fin n → 𝒩) :
    maxNorm v = (Finset.univ : Finset (Fin n)).fold max 0 (fun i ↦ |v i|) :=
  rfl

@[simp, grind =]
theorem maxNorm_neg {n : ℕ} (v : Fin n → 𝒩) : maxNorm (-v) = maxNorm v := by
  simp only [maxNorm_def, Pi.neg_apply, abs_neg]

/-- Symmetry of distance induced by `maxNorm`. -/
theorem maxNorm_sub_comm {n : ℕ} (u v : Fin n → 𝒩) :
    maxNorm (u - v) = maxNorm (v - u) := by
  rw [← maxNorm_neg (u - v), neg_sub]

/-- `maxNorm` is bounded above by a nonnegative `B` iff every coordinate absolute value is. -/
theorem maxNorm_le_iff {n : ℕ} {v : Fin n → 𝒩} {B : 𝒩} (hB : 0 ≤ B) :
    maxNorm v ≤ B ↔ ∀ i, |v i| ≤ B := by
  rw [maxNorm_def, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hB, fun i _ ↦ h i⟩⟩

/-- `maxNorm` is strictly below a positive `δ` iff every coordinate absolute value is. -/
theorem maxNorm_lt_iff {n : ℕ} {v : Fin n → 𝒩} {δ : 𝒩} (hδ : 0 < δ) :
    maxNorm v < δ ↔ ∀ i, |v i| < δ := by
  rw [maxNorm_def, Finset.fold_max_lt]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hδ, fun i _ ↦ h i⟩⟩

/-- `maxNorm` is always nonnegative. -/
theorem maxNorm_nonneg {n : ℕ} (v : Fin n → 𝒩) : 0 ≤ maxNorm v := by
  rw [maxNorm_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every coordinate absolute value is bounded by `maxNorm`. -/
theorem abs_apply_le_maxNorm {n : ℕ} (v : Fin n → 𝒩) (i : Fin n) :
    |v i| ≤ maxNorm v := by
  rw [maxNorm_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

/-- Open ball of radius `δ` centered at `x₀` in `(Fin n → 𝒩, maxNorm)`. -/
def maxBall {n : ℕ} (x₀ : Fin n → 𝒩) (δ : 𝒩) : Set (Fin n → 𝒩) :=
  {t | maxNorm (t - x₀) < δ}

/-- Unfolding lemma for `maxBall`. -/
theorem maxBall_def {n : ℕ} (x₀ : Fin n → 𝒩) (δ : 𝒩) :
    maxBall x₀ δ = {t | maxNorm (t - x₀) < δ} :=
  rfl

@[simp, grind =]
theorem mem_maxBall_iff {n : ℕ} {x₀ t : Fin n → 𝒩} {δ : 𝒩} :
    t ∈ maxBall x₀ δ ↔ maxNorm (t - x₀) < δ :=
  Iff.rfl

/-- Monotonicity of `maxBall` in the radius. -/
theorem maxBall_subset_maxBall {n : ℕ} {x₀ : Fin n → 𝒩} {δ₁ δ₂ : 𝒩} (h : δ₁ ≤ δ₂) :
    maxBall x₀ δ₁ ⊆ maxBall x₀ δ₂ :=
  fun _ ht ↦ lt_of_lt_of_le ht h

end MaxNormDefs

section MaxNormOrdered

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

@[simp, grind =]
theorem maxNorm_zero {n : ℕ} : maxNorm (0 : Fin n → 𝒩) = 0 :=
  le_antisymm ((maxNorm_le_iff le_rfl).mpr fun _ ↦ by simp) (maxNorm_nonneg 0)

@[simp, grind =]
theorem maxNorm_eq_zero_iff {n : ℕ} {v : Fin n → 𝒩} :
    maxNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp ?_, fun h ↦ h ▸ maxNorm_zero⟩
  exact le_antisymm ((maxNorm_le_iff le_rfl).mp h.le i) (abs_nonneg (v i))

/-- Scalar homogeneity of `maxNorm`. -/
theorem maxNorm_smul {n : ℕ} (c : 𝒩) (v : Fin n → 𝒩) :
    maxNorm (c • v) = |c| * maxNorm v := by
  apply le_antisymm
  · rw [maxNorm_le_iff (mul_nonneg (abs_nonneg c) (maxNorm_nonneg v))]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_maxNorm v i) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      have hv_le : maxNorm v ≤ |c|⁻¹ * maxNorm (c • v) := by
        rw [maxNorm_le_iff (mul_nonneg (inv_nonneg.mpr hc_pos.le) (maxNorm_nonneg _))]
        intro i
        have hi := abs_apply_le_maxNorm (c • v) i
        rw [Pi.smul_apply, smul_eq_mul, abs_mul] at hi
        exact (le_inv_mul_iff₀ hc_pos).mpr hi
      calc
        |c| * maxNorm v ≤ |c| * (|c|⁻¹ * maxNorm (c • v)) :=
          mul_le_mul_of_nonneg_left hv_le hc_pos.le
        _ = maxNorm (c • v) := mul_inv_cancel_left₀ hc_pos.ne' _

/-- Triangle inequality for `maxNorm`. -/
theorem maxNorm_add_le {n : ℕ} (u v : Fin n → 𝒩) :
    maxNorm (u + v) ≤ maxNorm u + maxNorm v := by
  rw [maxNorm_le_iff (add_nonneg (maxNorm_nonneg u) (maxNorm_nonneg v))]
  intro i
  exact (abs_add_le (u i) (v i)).trans
    (add_le_add (abs_apply_le_maxNorm u i) (abs_apply_le_maxNorm v i))

/-- Triangle inequality for differences under `maxNorm`. -/
theorem maxNorm_sub_le {n : ℕ} (u v w : Fin n → 𝒩) :
    maxNorm (u - w) ≤ maxNorm (u - v) + maxNorm (v - w) := by
  rw [(sub_add_sub_cancel u v w).symm]
  exact maxNorm_add_le (u - v) (v - w)

/-- Norm of a single coordinate vector `Pi.single i c`. -/
theorem maxNorm_piSingle {n : ℕ} (i : Fin n) (c : 𝒩) :
    maxNorm (Pi.single i c) = |c| := by
  apply le_antisymm
  · rw [maxNorm_le_iff (abs_nonneg c)]
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]
  · simpa using abs_apply_le_maxNorm (Pi.single i c) i

@[simp, grind =]
theorem maxNorm_fin_one (v : Fin 1 → 𝒩) : maxNorm v = |v 0| := by
  apply le_antisymm
  · rw [maxNorm_le_iff (abs_nonneg (v 0))]
    intro i
    rw [Fin.eq_zero i]
  · exact abs_apply_le_maxNorm v 0

/-- Operator bound for `Matrix.mulVec` with respect to `maxNorm`. -/
theorem maxNorm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) 𝒩) (v : Fin n → 𝒩) :
    maxNorm (M.mulVec v) ≤ (∑ i, ∑ j, |M i j|) * maxNorm v := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [maxNorm_le_iff (mul_nonneg hsum_nonneg (maxNorm_nonneg v))]
  intro i₀
  calc
    |M.mulVec v i₀| = |∑ j : Fin n, M i₀ j * v j| := rfl
    _ ≤ ∑ j : Fin n, |M i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |M i₀ j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j : Fin n, |M i₀ j| * maxNorm v :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_maxNorm v j) (abs_nonneg _)
    _ = (∑ j : Fin n, |M i₀ j|) * maxNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i : Fin m, ∑ j : Fin n, |M i j|) * maxNorm v := by
      refine mul_le_mul_of_nonneg_right ?_ (maxNorm_nonneg v)
      exact Finset.single_le_sum
        (f := fun i : Fin m ↦ ∑ j : Fin n, |M i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i₀)

/-- The center `x₀` belongs to `maxBall x₀ δ` whenever `0 < δ`. -/
theorem self_mem_maxBall {n : ℕ} (x₀ : Fin n → 𝒩) {δ : 𝒩} (hδ : 0 < δ) :
    x₀ ∈ maxBall x₀ δ := by
  simpa [mem_maxBall_iff] using hδ

end MaxNormOrdered

section MaxBallTopology

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Every `maxBall` is open in the product order topology on `Fin n → 𝒩` (including `δ ≤ 0`). -/
theorem isOpen_maxBall {n : ℕ} (x₀ : Fin n → 𝒩) (δ : 𝒩) :
    IsOpen (maxBall x₀ δ) := by
  by_cases hδ : 0 < δ
  · have h_eq : maxBall x₀ δ =
        Set.pi Set.univ (fun i : Fin n ↦ Set.Ioo (x₀ i - δ) (x₀ i + δ)) := by
      ext t
      rw [mem_maxBall_iff, maxNorm_lt_iff hδ, Set.mem_univ_pi]
      refine forall_congr' fun i ↦ ?_
      rw [Pi.sub_apply, abs_sub_lt_iff, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [h_eq]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  · have h_empty : maxBall x₀ δ = ∅ := by
      ext t
      simp only [mem_maxBall_iff, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (le_of_not_gt hδ).trans (maxNorm_nonneg (t - x₀))
    rw [h_empty]
    exact isOpen_empty

/-- Neighborhoods in the product topology on `Fin n → 𝒩` are characterized by `maxBall`s. -/
theorem mem_nhds_pi_iff_exists_maxBall {n : ℕ} {x₀ : Fin n → 𝒩} {U : Set (Fin n → 𝒩)} :
    U ∈ nhds x₀ ↔ ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U := by
  constructor
  · intro hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    rcases hU with ⟨I, t, ht, htU⟩
    have hex : ∀ i : Fin n, ∃ δᵢ : 𝒩, 0 < δᵢ ∧
        ∀ y : 𝒩, |y - x₀ i| < δᵢ → y ∈ t i := by
      intro i
      rcases mem_nhds_iff_exists_Ioo_subset.mp (ht i) with ⟨l, u, ⟨hl, hu⟩, hlu⟩
      refine ⟨min (x₀ i - l) (u - x₀ i), lt_min (sub_pos.mpr hl) (sub_pos.mpr hu), ?_⟩
      intro y hy
      apply hlu
      rw [abs_sub_lt_iff] at hy
      have hmin₁ : min (x₀ i - l) (u - x₀ i) ≤ x₀ i - l := min_le_left _ _
      have hmin₂ : min (x₀ i - l) (u - x₀ i) ≤ u - x₀ i := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    choose δᵢ hδᵢ_pos hδᵢ_mem using hex
    let δ : 𝒩 := (Finset.univ : Finset (Fin n)).fold min 1 δᵢ
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_fold_min]
      exact ⟨zero_lt_one, fun i _ ↦ hδᵢ_pos i⟩
    refine ⟨δ, hδ_pos, fun y hy ↦ htU fun i _ ↦ hδᵢ_mem i (y i) ?_⟩
    have hle : δ ≤ δᵢ i := by
      rw [Finset.fold_min_le]
      exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩
    exact ((abs_apply_le_maxNorm (y - x₀) i).trans_lt hy).trans_le hle
  · rintro ⟨δ, hδ, hsub⟩
    exact Filter.mem_of_superset
      ((isOpen_maxBall x₀ δ).mem_nhds (self_mem_maxBall x₀ hδ)) hsub

end MaxBallTopology

/-! ### Partial derivatives, Fréchet derivatives, Jacobians, and coordinate splittings -/

section CoordSplittingPure

/-- Truncation `t̂ = (t₁, ..., t_{n-m})` onto the first `n - m` coordinates. -/
def truncCoords {𝒩 : Type*} {n m : ℕ} (t : Fin n → 𝒩) : Fin (n - m) → 𝒩 :=
  fun i ↦ t ⟨i.1, by omega⟩

/-- Unfolding lemma for `truncCoords`. -/
theorem truncCoords_def {𝒩 : Type*} {n m : ℕ} (t : Fin n → 𝒩) :
    truncCoords (m := m) t = fun i ↦ t ⟨i.1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem truncCoords_apply {𝒩 : Type*} {n m : ℕ} (t : Fin n → 𝒩) (i : Fin (n - m)) :
    truncCoords (m := m) t i = t ⟨i.1, by omega⟩ :=
  rfl

/-- Tail projection `(t_{n-m+1}, ..., tₙ)` onto the last `m` coordinates for `m ≤ n`. -/
def tailCoords {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n) (t : Fin n → 𝒩) : Fin m → 𝒩 :=
  fun j ↦ t ⟨n - m + j.1, by omega⟩

/-- Unfolding lemma for `tailCoords`. -/
theorem tailCoords_def {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n) (t : Fin n → 𝒩) :
    tailCoords hmn t = fun j ↦ t ⟨n - m + j.1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem tailCoords_apply {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n) (t : Fin n → 𝒩) (j : Fin m) :
    tailCoords hmn t j = t ⟨n - m + j.1, by omega⟩ :=
  rfl

/-- Concatenation `(u, v) ∈ 𝒩^{n-m} × 𝒩^m → 𝒩^n` for `m ≤ n`. -/
def joinCoords {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n) (u : Fin (n - m) → 𝒩) (v : Fin m → 𝒩) :
    Fin n → 𝒩 :=
  fun i ↦ if h : i.1 < n - m then u ⟨i.1, h⟩ else v ⟨i.1 - (n - m), by omega⟩

/-- Unfolding lemma for `joinCoords`. -/
theorem joinCoords_def {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n)
    (u : Fin (n - m) → 𝒩) (v : Fin m → 𝒩) :
    joinCoords hmn u v =
      fun i ↦ if h : i.1 < n - m then u ⟨i.1, h⟩ else v ⟨i.1 - (n - m), by omega⟩ :=
  rfl

@[simp, grind =]
theorem truncCoords_joinCoords {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n) (u : Fin (n - m) → 𝒩)
    (v : Fin m → 𝒩) :
    truncCoords (m := m) (joinCoords hmn u v) = u := by
  ext i
  simp [joinCoords_def, i.2]

@[simp, grind =]
theorem tailCoords_joinCoords {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n) (u : Fin (n - m) → 𝒩)
    (v : Fin m → 𝒩) :
    tailCoords hmn (joinCoords hmn u v) = v := by
  ext j
  have hnot : ¬ (n - m + j.1 < n - m) := by omega
  simp [joinCoords_def, hnot]

@[simp, grind =]
theorem joinCoords_truncCoords_tailCoords {𝒩 : Type*} {n m : ℕ} (hmn : m ≤ n)
    (t : Fin n → 𝒩) :
    joinCoords hmn (truncCoords (m := m) t) (tailCoords hmn t) = t := by
  ext i
  by_cases hi : i.1 < n - m
  · simp [joinCoords_def, hi]
  · have h_eq : (⟨n - m + (i.1 - (n - m)), by omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; omega)
    simp [joinCoords_def, hi, h_eq]
end CoordSplittingPure

section DerivativeDefs

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

/-- `f` has `j`-th partial derivative `d` at `x₀` if perturbations along coordinate `j` are
approximated linearly by `d * t` to arbitrary positive accuracy. -/
def HasPartialDerivAt {n : ℕ} (j : Fin n) (f : (Fin n → 𝒩) → 𝒩) (d : 𝒩)
    (x₀ : Fin n → 𝒩) : Prop :=
  ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
    ∀ t : 𝒩, |t| < δ →
      |f (Function.update x₀ j (x₀ j + t)) - f x₀ - d * t| ≤ ε * |t|

/-- Unfolding lemma for `HasPartialDerivAt`. -/
theorem hasPartialDerivAt_def {n : ℕ} (j : Fin n) (f : (Fin n → 𝒩) → 𝒩) (d : 𝒩)
    (x₀ : Fin n → 𝒩) :
    HasPartialDerivAt j f d x₀ ↔
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
        ∀ t : 𝒩, |t| < δ →
          |f (Function.update x₀ j (x₀ j + t)) - f x₀ - d * t| ≤ ε * |t| :=
  Iff.rfl

/-- `f` is partially differentiable with respect to coordinate `j` at `x₀`. -/
def IsPartialDiffAt {n : ℕ} (j : Fin n) (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) : Prop :=
  ∃ d : 𝒩, HasPartialDerivAt j f d x₀

/-- Unfolding lemma for `IsPartialDiffAt`. -/
theorem isPartialDiffAt_def {n : ℕ} (j : Fin n) (f : (Fin n → 𝒩) → 𝒩)
    (x₀ : Fin n → 𝒩) :
    IsPartialDiffAt j f x₀ ↔ ∃ d : 𝒩, HasPartialDerivAt j f d x₀ :=
  Iff.rfl

/-- The `j`-th partial derivative of `f` at `x₀` (taking value `0` when not partially
differentiable). -/
noncomputable def partialDeriv {n : ℕ} (j : Fin n) (f : (Fin n → 𝒩) → 𝒩)
    (x₀ : Fin n → 𝒩) : 𝒩 :=
  @dite 𝒩 (IsPartialDiffAt j f x₀) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Unfolding lemma for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (j : Fin n) (f : (Fin n → 𝒩) → 𝒩)
    (x₀ : Fin n → 𝒩) :
    partialDeriv j f x₀ =
      @dite 𝒩 (IsPartialDiffAt j f x₀) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- Witnessing `HasPartialDerivAt` implies `IsPartialDiffAt`. -/
theorem HasPartialDerivAt.isPartialDiffAt {n : ℕ} {j : Fin n} {f : (Fin n → 𝒩) → 𝒩}
    {d : 𝒩} {x₀ : Fin n → 𝒩} (h : HasPartialDerivAt j f d x₀) :
    IsPartialDiffAt j f x₀ :=
  ⟨d, h⟩

/-- If `f` is partially differentiable at `x₀`, `partialDeriv` satisfies `HasPartialDerivAt`. -/
theorem IsPartialDiffAt.hasPartialDerivAt {n : ℕ} {j : Fin n} {f : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (h : IsPartialDiffAt j f x₀) :
    HasPartialDerivAt j f (partialDeriv j f x₀) x₀ := by
  classical
  simp only [partialDeriv_def, h, ↓reduceDIte]
  exact h.choose_spec

/-- Negation rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.neg {n : ℕ} {j : Fin n} {f : (Fin n → 𝒩) → 𝒩}
    {df : 𝒩} {x₀ : Fin n → 𝒩} (hf : HasPartialDerivAt j f df x₀) :
    HasPartialDerivAt j (fun x ↦ -f x) (-df) x₀ := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have h_id : -f (Function.update x₀ j (x₀ j + t)) - -f x₀ - -df * t =
      -(f (Function.update x₀ j (x₀ j + t)) - f x₀ - df * t) := by ring
  rw [h_id, abs_neg]
  exact hb t ht

/-- Vector-valued Fréchet derivative `L` of `g : (Fin n → 𝒩) → (Fin m → 𝒩)` at `x₀` with
respect to `maxNorm`. -/
def HasFrechetDerivAt {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)) (x₀ : Fin n → 𝒩) : Prop :=
  ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
    ∀ x : Fin n → 𝒩, maxNorm (x - x₀) < δ →
      maxNorm (g x - g x₀ - L (x - x₀)) ≤ ε * maxNorm (x - x₀)

/-- Unfolding lemma for `HasFrechetDerivAt`. -/
theorem hasFrechetDerivAt_def {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)) (x₀ : Fin n → 𝒩) :
    HasFrechetDerivAt g L x₀ ↔
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
        ∀ x : Fin n → 𝒩, maxNorm (x - x₀) < δ →
          maxNorm (g x - g x₀ - L (x - x₀)) ≤ ε * maxNorm (x - x₀) :=
  Iff.rfl

/-- `g` is Fréchet differentiable at `x₀`. -/
def IsFrechetDiffAt {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩)) (x₀ : Fin n → 𝒩) : Prop :=
  ∃ L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩), HasFrechetDerivAt g L x₀

/-- Unfolding lemma for `IsFrechetDiffAt`. -/
theorem isFrechetDiffAt_def {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (x₀ : Fin n → 𝒩) :
    IsFrechetDiffAt g x₀ ↔
      ∃ L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩), HasFrechetDerivAt g L x₀ :=
  Iff.rfl

/-- The Fréchet derivative of `g` at `x₀` (`0` when not Fréchet differentiable). -/
noncomputable def frechetDeriv {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (x₀ : Fin n → 𝒩) : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩) :=
  @dite _ (IsFrechetDiffAt g x₀) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Unfolding lemma for `frechetDeriv`. -/
theorem frechetDeriv_def {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (x₀ : Fin n → 𝒩) :
    frechetDeriv g x₀ =
      @dite _ (IsFrechetDiffAt g x₀) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- Witnessing `HasFrechetDerivAt` implies `IsFrechetDiffAt`. -/
theorem HasFrechetDerivAt.isFrechetDiffAt {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {x₀ : Fin n → 𝒩} (h : HasFrechetDerivAt g L x₀) :
    IsFrechetDiffAt g x₀ :=
  ⟨L, h⟩

/-- `frechetDeriv` satisfies `HasFrechetDerivAt` when differentiable. -/
theorem IsFrechetDiffAt.hasFrechetDerivAt {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {x₀ : Fin n → 𝒩} (h : IsFrechetDiffAt g x₀) :
    HasFrechetDerivAt g (frechetDeriv g x₀) x₀ := by
  classical
  simp only [frechetDeriv_def, h, ↓reduceDIte]
  exact h.choose_spec

/-- Scalar-valued Fréchet derivative `L` of `f : (Fin n → 𝒩) → 𝒩` at `x₀`. -/
def HasScalarFrechetDerivAt {n : ℕ} (f : (Fin n → 𝒩) → 𝒩)
    (L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩) (x₀ : Fin n → 𝒩) : Prop :=
  ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
    ∀ x : Fin n → 𝒩, maxNorm (x - x₀) < δ →
      |f x - f x₀ - L (x - x₀)| ≤ ε * maxNorm (x - x₀)

/-- Unfolding lemma for `HasScalarFrechetDerivAt`. -/
theorem hasScalarFrechetDerivAt_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩)
    (L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩) (x₀ : Fin n → 𝒩) :
    HasScalarFrechetDerivAt f L x₀ ↔
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
        ∀ x : Fin n → 𝒩, maxNorm (x - x₀) < δ →
          |f x - f x₀ - L (x - x₀)| ≤ ε * maxNorm (x - x₀) :=
  Iff.rfl

/-- `f` is scalar Fréchet differentiable at `x₀`. -/
def IsScalarFrechetDiffAt {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) : Prop :=
  ∃ L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩, HasScalarFrechetDerivAt f L x₀

/-- Unfolding lemma for `IsScalarFrechetDiffAt`. -/
theorem isScalarFrechetDiffAt_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) :
    IsScalarFrechetDiffAt f x₀ ↔
      ∃ L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩, HasScalarFrechetDerivAt f L x₀ :=
  Iff.rfl

/-- The scalar Fréchet derivative of `f` at `x₀` (`0` when not scalar Fréchet differentiable). -/
noncomputable def scalarFrechetDeriv {n : ℕ} (f : (Fin n → 𝒩) → 𝒩)
    (x₀ : Fin n → 𝒩) : (Fin n → 𝒩) →ₗ[𝒩] 𝒩 :=
  @dite _ (IsScalarFrechetDiffAt f x₀) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Unfolding lemma for `scalarFrechetDeriv`. -/
theorem scalarFrechetDeriv_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) :
    scalarFrechetDeriv f x₀ =
      @dite _ (IsScalarFrechetDiffAt f x₀) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- Witnessing `HasScalarFrechetDerivAt` implies `IsScalarFrechetDiffAt`. -/
theorem HasScalarFrechetDerivAt.isScalarFrechetDiffAt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩} (h : HasScalarFrechetDerivAt f L x₀) :
    IsScalarFrechetDiffAt f x₀ :=
  ⟨L, h⟩

/-- `scalarFrechetDeriv` satisfies `HasScalarFrechetDerivAt` when differentiable. -/
theorem IsScalarFrechetDiffAt.hasScalarFrechetDerivAt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (h : IsScalarFrechetDiffAt f x₀) :
    HasScalarFrechetDerivAt f (scalarFrechetDeriv f x₀) x₀ := by
  classical
  simp only [scalarFrechetDeriv_def, h, ↓reduceDIte]
  exact h.choose_spec

/-- Gradient vector `∇f(x₀) = (∂f/∂x₁(x₀), ..., ∂f/∂xₙ(x₀))` of a scalar function. -/
noncomputable def gradVec {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) :
    Fin n → 𝒩 :=
  fun j ↦ partialDeriv j f x₀

/-- Unfolding lemma for `gradVec`. -/
theorem gradVec_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) :
    gradVec f x₀ = fun j ↦ partialDeriv j f x₀ :=
  rfl

@[simp, grind =]
theorem gradVec_apply {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (x₀ : Fin n → 𝒩) (j : Fin n) :
    gradVec f x₀ j = partialDeriv j f x₀ :=
  rfl

/-- The `m × n` Jacobian matrix `Df(x₀)` with entries `∂fᵢ/∂xⱼ(x₀)`. -/
noncomputable def jacobianMatrix {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (x₀ : Fin n → 𝒩) : Matrix (Fin m) (Fin n) 𝒩 :=
  Matrix.of fun i j ↦ partialDeriv j (fun x ↦ g x i) x₀

/-- Unfolding lemma for `jacobianMatrix`. -/
theorem jacobianMatrix_def {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (x₀ : Fin n → 𝒩) :
    jacobianMatrix g x₀ = Matrix.of fun i j ↦ partialDeriv j (fun x ↦ g x i) x₀ :=
  rfl

@[simp, grind =]
theorem jacobianMatrix_apply {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (x₀ : Fin n → 𝒩) (i : Fin m) (j : Fin n) :
    jacobianMatrix g x₀ i j = partialDeriv j (fun x ↦ g x i) x₀ :=
  rfl

/-- The Jacobian determinant `Jg(x₀) = det(Dg(x₀))` of a self-map on `Fin n → 𝒩`. -/
noncomputable def jacobianDet {n : ℕ} (g : (Fin n → 𝒩) → (Fin n → 𝒩))
    (x₀ : Fin n → 𝒩) : 𝒩 :=
  (jacobianMatrix g x₀).det

/-- Unfolding lemma for `jacobianDet`. -/
theorem jacobianDet_def {n : ℕ} (g : (Fin n → 𝒩) → (Fin n → 𝒩))
    (x₀ : Fin n → 𝒩) :
    jacobianDet g x₀ = (jacobianMatrix g x₀).det :=
  rfl

/-- Trailing `m × m` Jacobian matrix `∂(Φ₁, ..., Φₘ)/∂(t_{n-m+1}, ..., tₙ)` for `m ≤ n`. -/
noncomputable def tailJacobianMatrix {n m : ℕ} (hmn : m ≤ n)
    (Φ : (Fin n → 𝒩) → (Fin m → 𝒩)) (t : Fin n → 𝒩) : Matrix (Fin m) (Fin m) 𝒩 :=
  Matrix.of fun i j ↦ partialDeriv ⟨n - m + j.1, by omega⟩ (fun x ↦ Φ x i) t

/-- Unfolding lemma for `tailJacobianMatrix`. -/
theorem tailJacobianMatrix_def {n m : ℕ} (hmn : m ≤ n)
    (Φ : (Fin n → 𝒩) → (Fin m → 𝒩)) (t : Fin n → 𝒩) :
    tailJacobianMatrix hmn Φ t =
      Matrix.of fun i j ↦ partialDeriv ⟨n - m + j.1, by omega⟩ (fun x ↦ Φ x i) t :=
  rfl

@[simp, grind =]
theorem tailJacobianMatrix_apply {n m : ℕ} (hmn : m ≤ n)
    (Φ : (Fin n → 𝒩) → (Fin m → 𝒩)) (t : Fin n → 𝒩) (i j : Fin m) :
    tailJacobianMatrix hmn Φ t i j =
      partialDeriv ⟨n - m + j.1, by omega⟩ (fun x ↦ Φ x i) t :=
  rfl

/-- Trailing Jacobian determinant `J̃Φ(t) = det(∂(Φ₁, ..., Φₘ)/∂(t_{n-m+1}, ..., tₙ))`. -/
noncomputable def tailJacobianDet {n m : ℕ} (hmn : m ≤ n)
    (Φ : (Fin n → 𝒩) → (Fin m → 𝒩)) (t : Fin n → 𝒩) : 𝒩 :=
  (tailJacobianMatrix hmn Φ t).det

/-- Unfolding lemma for `tailJacobianDet`. -/
theorem tailJacobianDet_def {n m : ℕ} (hmn : m ≤ n)
    (Φ : (Fin n → 𝒩) → (Fin m → 𝒩)) (t : Fin n → 𝒩) :
    tailJacobianDet hmn Φ t = (tailJacobianMatrix hmn Φ t).det :=
  rfl

end DerivativeDefs

section CoordLinearMaps

variable {𝒩 : Type*} [Field 𝒩]

/-- Linear map packaging `truncCoords`. -/
def truncLinearMap (n m : ℕ) : (Fin n → 𝒩) →ₗ[𝒩] (Fin (n - m) → 𝒩) where
  toFun := truncCoords (m := m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem truncLinearMap_apply {n m : ℕ} (v : Fin n → 𝒩) :
    truncLinearMap n m v = truncCoords (m := m) v :=
  rfl

/-- Linear map packaging `tailCoords`. -/
def tailLinearMap {n m : ℕ} (hmn : m ≤ n) : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩) where
  toFun := tailCoords hmn
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem tailLinearMap_apply {n m : ℕ} (hmn : m ≤ n) (v : Fin n → 𝒩) :
    tailLinearMap hmn v = tailCoords hmn v :=
  rfl

/-- Linear map packaging `joinCoords` on the product `(Fin (n - m) → 𝒩) × (Fin m → 𝒩)`. -/
def joinLinearMap {n m : ℕ} (hmn : m ≤ n) :
    ((Fin (n - m) → 𝒩) × (Fin m → 𝒩)) →ₗ[𝒩] (Fin n → 𝒩) where
  toFun p := joinCoords hmn p.1 p.2
  map_add' p q := by
    ext i
    by_cases hi : i.1 < n - m <;> simp [joinCoords_def, hi]
  map_smul' c p := by
    ext i
    by_cases hi : i.1 < n - m <;> simp [joinCoords_def, hi]

@[simp, grind =]
theorem joinLinearMap_apply {n m : ℕ} (hmn : m ≤ n) (p : (Fin (n - m) → 𝒩) × (Fin m → 𝒩)) :
    joinLinearMap hmn p = joinCoords hmn p.1 p.2 :=
  rfl

end CoordLinearMaps


/-! ### Iterated partial derivatives, directional operators, and WLUD classes -/

section IteratedPartial

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

/-- Iterated partial derivative along a tuple of coordinate indices `l : Fin j → Fin n`. -/
noncomputable def iterPartialDeriv {n : ℕ} :
    ∀ {j : ℕ}, (Fin j → Fin n) → ((Fin n → 𝒩) → 𝒩) → ((Fin n → 𝒩) → 𝒩)
  | 0, _, f => f
  | j + 1, l, f => partialDeriv (l 0) (iterPartialDeriv (fun r : Fin j ↦ l r.succ) f)

@[simp, grind =]
theorem iterPartialDeriv_zero {n : ℕ} (l : Fin 0 → Fin n) (f : (Fin n → 𝒩) → 𝒩) :
    iterPartialDeriv l f = f :=
  rfl

/-- Recursive step equation for `iterPartialDeriv`. -/
theorem iterPartialDeriv_succ {n j : ℕ} (l : Fin (j + 1) → Fin n) (f : (Fin n → 𝒩) → 𝒩) :
    iterPartialDeriv l f = partialDeriv (l 0) (iterPartialDeriv (fun r : Fin j ↦ l r.succ) f) :=
  rfl

/-- Directional `j`-th iterated derivative `[(v · ∇)^j] f (ξ)`. -/
noncomputable def dirIterDeriv {n : ℕ} (j : ℕ) (f : (Fin n → 𝒩) → 𝒩) (ξ v : Fin n → 𝒩) : 𝒩 :=
  ∑ l : Fin j → Fin n, iterPartialDeriv l f ξ * ∏ m : Fin j, v (l m)

/-- Unfolding lemma for `dirIterDeriv`. -/
theorem dirIterDeriv_def {n : ℕ} (j : ℕ) (f : (Fin n → 𝒩) → 𝒩) (ξ v : Fin n → 𝒩) :
    dirIterDeriv j f ξ v =
      ∑ l : Fin j → Fin n, iterPartialDeriv l f ξ * ∏ m : Fin j, v (l m) :=
  rfl

/-- `f` is `k`-times scalar Fréchet and partially differentiable on `Ω`. -/
def HasMvIterDiffOn {n : ℕ} : ℕ → ((Fin n → 𝒩) → 𝒩) → Set (Fin n → 𝒩) → Prop
  | 0, _, _ => True
  | k + 1, f, Ω =>
    (∀ x ∈ Ω, IsScalarFrechetDiffAt f x) ∧ ∀ l : Fin n, HasMvIterDiffOn k (partialDeriv l f) Ω

/-- Base case of `HasMvIterDiffOn`. -/
@[simp, grind =]
theorem hasMvIterDiffOn_zero {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) :
    HasMvIterDiffOn 0 f Ω ↔ True :=
  Iff.rfl

/-- Inductive step of `HasMvIterDiffOn`. -/
theorem hasMvIterDiffOn_succ {n k : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) :
    HasMvIterDiffOn (k + 1) f Ω ↔
      (∀ x ∈ Ω, IsScalarFrechetDiffAt f x) ∧
        ∀ l : Fin n, HasMvIterDiffOn k (partialDeriv l f) Ω :=
  Iff.rfl

/-- Infinitely many times multivariate differentiable on `Ω`. -/
def HasMvIterDiffInftyOn {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) : Prop :=
  ∀ k : ℕ, HasMvIterDiffOn k f Ω

/-- Unfolding lemma for `HasMvIterDiffInftyOn`. -/
theorem hasMvIterDiffInftyOn_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) :
    HasMvIterDiffInftyOn f Ω ↔ ∀ k : ℕ, HasMvIterDiffOn k f Ω :=
  Iff.rfl

/-- Multivariate Taylor polynomial of degree `k` centered at `ξ` evaluated at `η`. -/
noncomputable def mvTaylorPoly {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩)
    (ξ η : Fin n → 𝒩) : 𝒩 :=
  f ξ + ∑ j ∈ Finset.Icc 1 k, (1 / (j.factorial : 𝒩)) * dirIterDeriv j f ξ (η - ξ)

/-- Unfolding lemma for `mvTaylorPoly`. -/
theorem mvTaylorPoly_def {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩) (ξ η : Fin n → 𝒩) :
    mvTaylorPoly k f ξ η =
      f ξ + ∑ j ∈ Finset.Icc 1 k, (1 / (j.factorial : 𝒩)) * dirIterDeriv j f ξ (η - ξ) :=
  rfl

@[simp, grind =]
theorem dirIterDeriv_zero {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (ξ v : Fin n → 𝒩) :
    dirIterDeriv 0 f ξ v = f ξ := by
  simp [dirIterDeriv_def]

end IteratedPartial

section IteratedPartialMono

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

/-- If `f` is `HasMvIterDiffOn k`, it is `HasMvIterDiffOn j` for all `j ≤ k`. -/
theorem HasMvIterDiffOn.mono_order {n : ℕ} {k j : ℕ} (hjk : j ≤ k)
    {f : (Fin n → 𝒩) → 𝒩} {Ω : Set (Fin n → 𝒩)} (hf : HasMvIterDiffOn k f Ω) :
    HasMvIterDiffOn j f Ω := by
  induction k generalizing j f with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    exact trivial
  | succ k ih =>
    cases j with
    | zero => exact trivial
    | succ j =>
      rw [hasMvIterDiffOn_succ] at hf ⊢
      exact ⟨hf.1, fun l ↦ ih (Nat.succ_le_succ_iff.mp hjk) (hf.2 l)⟩

/-- Monotonicity of `HasMvIterDiffOn` with respect to domain inclusion. -/
theorem HasMvIterDiffOn.mono_set {n k : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω₁ Ω₂ : Set (Fin n → 𝒩)} (hf : HasMvIterDiffOn k f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    HasMvIterDiffOn k f Ω₁ := by
  induction k generalizing f with
  | zero => exact trivial
  | succ k ih =>
    rw [hasMvIterDiffOn_succ] at hf ⊢
    exact ⟨fun x hx ↦ hf.1 x (hsub hx), fun l ↦ ih (hf.2 l)⟩

end IteratedPartialMono

/-! ### Weak local uniform differentiability definitions and core properties -/

section WLUDDefs

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [TopologicalSpace 𝒩]

/-- Definition `` at a point `x₀ ∈ Ω`: vector-valued WLUD map
`g : (Fin n → 𝒩) → (Fin m → 𝒩)`. -/
def IsWLUDMapAt {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩)) (Ω : Set (Fin n → 𝒩))
    (x₀ : Fin n → 𝒩) : Prop :=
  IsOpen Ω ∧ x₀ ∈ Ω ∧
    ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      (∀ x ∈ U, IsFrechetDiffAt g x) ∧
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
        ∀ x ∈ maxBall x₀ δ, ∀ y ∈ maxBall x₀ δ,
          maxNorm (g y - g x - frechetDeriv g x (y - x)) ≤ ε * maxNorm (y - x)

/-- Unfolding lemma for `IsWLUDMapAt`. -/
theorem isWLUDMapAt_def {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) :
    IsWLUDMapAt g Ω x₀ ↔
      IsOpen Ω ∧ x₀ ∈ Ω ∧
        ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
          (∀ x ∈ U, IsFrechetDiffAt g x) ∧
          ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
            ∀ x ∈ maxBall x₀ δ, ∀ y ∈ maxBall x₀ δ,
              maxNorm (g y - g x - frechetDeriv g x (y - x)) ≤ ε * maxNorm (y - x) :=
  Iff.rfl

/-- `g` is WLUD on `Ω` if it is WLUD at every point of `Ω`. -/
def IsWLUDMapOn {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (Ω : Set (Fin n → 𝒩)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMapAt g Ω x

/-- Unfolding lemma for `IsWLUDMapOn`. -/
theorem isWLUDMapOn_def {n m : ℕ} (g : (Fin n → 𝒩) → (Fin m → 𝒩))
    (Ω : Set (Fin n → 𝒩)) :
    IsWLUDMapOn g Ω ↔ IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMapAt g Ω x :=
  Iff.rfl

/-- `IsWLUDMapOn` implies `IsOpen Ω`. -/
theorem IsWLUDMapOn.isOpen {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} (hg : IsWLUDMapOn g Ω) : IsOpen Ω :=
  hg.1

/-- Definition `` at a point `x₀ ∈ Ω`: scalar-valued WLUD function. -/
def IsWLUDMvAt {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩))
    (x₀ : Fin n → 𝒩) : Prop :=
  IsOpen Ω ∧ x₀ ∈ Ω ∧
    ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      (∀ x ∈ U, IsScalarFrechetDiffAt f x) ∧
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
        ∀ x ∈ maxBall x₀ δ, ∀ y ∈ maxBall x₀ δ,
          |f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)| ≤ ε * maxNorm (y - x)

/-- Unfolding lemma for `IsWLUDMvAt`. -/
theorem isWLUDMvAt_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩)
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) :
    IsWLUDMvAt f Ω x₀ ↔
      IsOpen Ω ∧ x₀ ∈ Ω ∧
        ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
          (∀ x ∈ U, IsScalarFrechetDiffAt f x) ∧
          ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
            ∀ x ∈ maxBall x₀ δ, ∀ y ∈ maxBall x₀ δ,
              |f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)| ≤ ε * maxNorm (y - x) :=
  Iff.rfl

/-- Scalar WLUD on `Ω`. -/
def IsWLUDMvOn {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMvAt f Ω x

/-- Unfolding lemma for `IsWLUDMvOn`. -/
theorem isWLUDMvOn_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) :
    IsWLUDMvOn f Ω ↔ IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMvAt f Ω x :=
  Iff.rfl

/-- `IsWLUDMvOn` implies `IsOpen Ω`. -/
theorem IsWLUDMvOn.isOpen {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} (hf : IsWLUDMvOn f Ω) : IsOpen Ω :=
  hf.1

/-- `WLUD^k` with explicit uniformity radius `δ` for accuracy `ε`. -/
def IsWLUDMvOrderWithRadiusAt {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩)
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) (ε δ : 𝒩) : Prop :=
  IsOpen Ω ∧ x₀ ∈ Ω ∧ 0 < δ ∧ maxBall x₀ δ ⊆ Ω ∧
    HasMvIterDiffOn k f (maxBall x₀ δ) ∧
    ∀ ξ ∈ maxBall x₀ δ, ∀ η ∈ maxBall x₀ δ,
      |f η - mvTaylorPoly k f ξ η| ≤ ε * maxNorm (η - ξ) ^ k

/-- Unfolding lemma for `IsWLUDMvOrderWithRadiusAt`. -/
theorem isWLUDMvOrderWithRadiusAt_def {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩)
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) (ε δ : 𝒩) :
    IsWLUDMvOrderWithRadiusAt k f Ω x₀ ε δ ↔
      IsOpen Ω ∧ x₀ ∈ Ω ∧ 0 < δ ∧ maxBall x₀ δ ⊆ Ω ∧
        HasMvIterDiffOn k f (maxBall x₀ δ) ∧
        ∀ ξ ∈ maxBall x₀ δ, ∀ η ∈ maxBall x₀ δ,
          |f η - mvTaylorPoly k f ξ η| ≤ ε * maxNorm (η - ξ) ^ k :=
  Iff.rfl

/-- Definition `` at a point `x₀ ∈ Ω`. -/
def IsWLUDMvOrderAt {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩)
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) : Prop :=
  IsOpen Ω ∧ x₀ ∈ Ω ∧
    ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧ HasMvIterDiffOn k f U ∧
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
        ∀ ξ ∈ maxBall x₀ δ, ∀ η ∈ maxBall x₀ δ,
          |f η - mvTaylorPoly k f ξ η| ≤ ε * maxNorm (η - ξ) ^ k

/-- Unfolding lemma for `IsWLUDMvOrderAt`. -/
theorem isWLUDMvOrderAt_def {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩)
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) :
    IsWLUDMvOrderAt k f Ω x₀ ↔
      IsOpen Ω ∧ x₀ ∈ Ω ∧
        ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧ HasMvIterDiffOn k f U ∧
          ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
            ∀ ξ ∈ maxBall x₀ δ, ∀ η ∈ maxBall x₀ δ,
              |f η - mvTaylorPoly k f ξ η| ≤ ε * maxNorm (η - ξ) ^ k :=
  Iff.rfl

/-- Definition `` on an open set `Ω`. -/
def IsWLUDMvOrderOn {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMvOrderAt k f Ω x

/-- Unfolding lemma for `IsWLUDMvOrderOn`. -/
theorem isWLUDMvOrderOn_def {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) :
    IsWLUDMvOrderOn k f Ω ↔ IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMvOrderAt k f Ω x :=
  Iff.rfl

/-- `IsWLUDMvOrderOn` implies `IsOpen Ω`. -/
theorem IsWLUDMvOrderOn.isOpen {n : ℕ} {k : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} (hf : IsWLUDMvOrderOn k f Ω) : IsOpen Ω :=
  hf.1

/-- Definition `` at a point `x₀ ∈ Ω`. -/
def IsWLUDMvInftyAt {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩))
    (x₀ : Fin n → 𝒩) : Prop :=
  ∀ k : ℕ, IsWLUDMvOrderAt k f Ω x₀

/-- Unfolding lemma for `IsWLUDMvInftyAt`. -/
theorem isWLUDMvInftyAt_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩)
    (Ω : Set (Fin n → 𝒩)) (x₀ : Fin n → 𝒩) :
    IsWLUDMvInftyAt f Ω x₀ ↔ ∀ k : ℕ, IsWLUDMvOrderAt k f Ω x₀ :=
  Iff.rfl

/-- Definition `` on an open set `Ω`. -/
def IsWLUDMvInftyOn {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMvInftyAt f Ω x

/-- Unfolding lemma for `IsWLUDMvInftyOn`. -/
theorem isWLUDMvInftyOn_def {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (Ω : Set (Fin n → 𝒩)) :
    IsWLUDMvInftyOn f Ω ↔ IsOpen Ω ∧ ∀ x ∈ Ω, IsWLUDMvInftyAt f Ω x :=
  Iff.rfl

/-- `IsWLUDMvInftyOn` implies `IsOpen Ω`. -/
theorem IsWLUDMvInftyOn.isOpen {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} (hf : IsWLUDMvInftyOn f Ω) : IsOpen Ω :=
  hf.1

/-- `IsWLUDMvOrderWithRadiusAt` yields `IsWLUDMvOrderAt` if it holds for every `ε > 0`. -/
theorem isWLUDMvOrderAt_of_forall_radius {n : ℕ} {k : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (h : ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧ HasMvIterDiffOn k f U ∧
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ maxBall x₀ δ ⊆ U ∧
        ∀ ξ ∈ maxBall x₀ δ, ∀ η ∈ maxBall x₀ δ,
          |f η - mvTaylorPoly k f ξ η| ≤ ε * maxNorm (η - ξ) ^ k) :
    IsWLUDMvOrderAt k f Ω x₀ :=
  ⟨hΩ, hx₀, h⟩

/-- Every `IsWLUDMvOrderAt` gives a witnessing radius for any `ε > 0`. -/
theorem IsWLUDMvOrderAt.exists_withRadius {n : ℕ} {k : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMvOrderAt k f Ω x₀) {ε : 𝒩} (hε : 0 < ε) :
    ∃ δ : 𝒩, IsWLUDMvOrderWithRadiusAt k f Ω x₀ ε δ := by
  rcases hf with ⟨hΩ, hx₀, U, _, _, hUΩ, hdiff, hε_all⟩
  rcases hε_all ε hε with ⟨δ, hδ, hball, hbound⟩
  exact ⟨δ, hΩ, hx₀, hδ, hball.trans hUΩ, hdiff.mono_set hball, hbound⟩

/-- Monotonicity of `IsWLUDMvOrderAt` with respect to domain inclusion. -/
theorem IsWLUDMvOrderAt.mono_set {n k : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω₁ Ω₂ : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMvOrderAt k f Ω₁ x₀) (hΩ₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsWLUDMvOrderAt k f Ω₂ x₀ := by
  rcases hf with ⟨_, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
  exact ⟨hΩ₂, hsub hx₀, U, hU, hxU, hUΩ.trans hsub, hdiff, hb⟩

end WLUDDefs


end Nonarchimedean

end Papers.arxiv_2108_12933
