module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2101_09043.Discretization
public import Papers.arxiv_2101_09043.Homotopy1D
public import Papers.arxiv_2101_09043.Homotopy2DJacobian
public import Papers.arxiv_2101_09043.Homotopy2DFlags
public import Papers.arxiv_2101_09043.Homotopy2DFlagRank
public import Papers.arxiv_2101_09043.Homotopy2DZeroRowRank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09043.HypersurfaceCodimension

/-!
# 2D Homotopy Regularity and Random Pentadiagonal Homotopy

This module formalizes Section 3.2.1 Theorem 3.15 and Section 3.2.2 (random pentadiagonal
homotopy and Lemma 3.16) of Xuping Zhang and Haimei Huo, *Homotopy Methods for
Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.09043».nonposOffDiagParam2D`, `Papers.«arxiv-2101.09043».negOffDiagParam2D`,
  `Papers.«arxiv-2101.09043».literalPosOrthantParam2D`,
  `Papers.«arxiv-2101.09043».mem_nonposOffDiagParam2D_iff_forall_mesh_adj_neg`:
  the sharp off-diagonal parameter cone `ℝ^(2mn - m) \ U₂` with nonpositive tridiagonal
  off-diagonal entries, its open interior, its mesh-independent neighbor-negativity
  characterization, and the literal positive orthant `(ℝ⁺)^(2mn - m)` written in the source text.
* `Papers.«arxiv-2101.09043».linearIndependent_zeroRows_homotopyOp2D`,
  `Papers.«arxiv-2101.09043».isRegularValue_extHomotopy2D`,
  `Papers.«arxiv-2101.09043».ae_isRegularValue_homotopy2D`,
  `Papers.«arxiv-2101.09043».homotopy2D_solution_bounds`,
  `Papers.«arxiv-2101.09043».homotopy2D_zeroSet_bounded`: Theorem 3.15, establishing row full rank
  of `M(R⁰, :)`, almost-sure regularity of `0` on `t ∈ [0, 1)` for `m ≥ n ≥ 6`, and a priori
  boundedness of homotopy paths.
* `Papers.«arxiv-2101.09043».exists_pos_adj_entry_compl_literalPosOrthantParam2D`,
  `Papers.«arxiv-2101.09043».exists_not_surjective_fderiv_extHomotopy2D_compl_literalPosOrthant`,
  `Papers.«arxiv-2101.09043».not_forall_isRegularValue_extHomotopy2D_compl_literalPosOrthant`:
  counterexamples showing that under the literal positive-orthant definition `U₂ = (ℝ⁺)^(2mn - m)`
  both off-diagonal negativity of `(1 - t) A(K) + D` and submersion of `extHomotopy2D` (as well as
  row full rank of `M(R⁰, :)`) fail on `ℝ^(2mn - m) \ (U₁ ∪ U₂)`.
* `Papers.«arxiv-2101.09043».PentadiagParam2D`, `Papers.«arxiv-2101.09043».randomPentadiag2D`,
  `Papers.«arxiv-2101.09043».pentadiagHomotopy2D`,
  `Papers.«arxiv-2101.09043».extPentadiagHomotopy2D`,
  `Papers.«arxiv-2101.09043».pentadiagDiscriminantPoly2D`,
  `Papers.«arxiv-2101.09043».multipleEigenvalueSetPentadiag2D`,
  `Papers.«arxiv-2101.09043».nonposOffDiagPentadiagParam2D`,
  `Papers.«arxiv-2101.09043».literalPosOrthantPentadiagParam2D`,
  `Papers.«arxiv-2101.09043».mem_nonposOffDiagPentadiagParam2D_iff_forall_mesh_adj_neg`,
  `Papers.«arxiv-2101.09043».ae_simpleEigenvalues_randomPentadiag2D`,
  `Papers.«arxiv-2101.09043».dimH_multipleEigenvalueSetPentadiag2D_le`,
  `Papers.«arxiv-2101.09043».ringKrullDim_quotient_pentadiagDiscriminantPoly2D_add_one_eq`,
  `Papers.«arxiv-2101.09043».ae_isRegularValue_pentadiagHomotopy2D`,
  `Papers.«arxiv-2101.09043».pentadiagHomotopy2D_zeroSet_bounded`,
  `Papers.«arxiv-2101.09043».exists_pos_adj_entry_compl_literalPosOrthantPentadiagParam2D`,
  `exists_not_surjective_fderiv_extPentadiagHomotopy2D_compl_literalPosOrthant`,
  `not_forall_isRegularValue_extPentadiagHomotopy2D_compl_literalPosOrthant`:
  Section 3.2.2 random pentadiagonal perturbation, Lemma 3.16 (closed, nowhere dense,
  measure-zero discriminant hypersurface of Hausdorff dimension at most `3mn - m - n - 1` and
  Krull codimension `1`), almost-sure regularity and boundedness on `nonposOffDiagPentadiagParam2D`,
  and counterexamples under the literal positive orthant `\overline{U}₂ = (ℝ⁺)^(3mn - m - n)`.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Theorem 3.15 (`nonlinear_eigenvalue_problem.tex:1199-1206`): `nonposOffDiagParam2D`,
    `negOffDiagParam2D`, `literalPosOrthantParam2D`,
    `mem_nonposOffDiagParam2D_iff_forall_mesh_adj_neg`,
    `linearIndependent_zeroRows_homotopyOp2D`, `isRegularValue_extHomotopy2D`,
    `ae_isRegularValue_homotopy2D`, `homotopy2D_solution_bounds`, `homotopy2D_zeroSet_bounded`,
    `exists_pos_adj_entry_compl_literalPosOrthantParam2D`,
    `exists_not_surjective_fderiv_extHomotopy2D_compl_literalPosOrthant`,
    `not_forall_isRegularValue_extHomotopy2D_compl_literalPosOrthant`
  * Section 3.2.2 & Lemma 3.16: `PentadiagParam2D`, `randomPentadiag2D`, `pentadiagHomotopy2D`,
    `extPentadiagHomotopy2D`, `pentadiagDiscriminantPoly2D`,
    `pentadiagDiscriminantPoly2D_ne_zero`, `multipleEigenvalueSetPentadiag2D`,
    `isClosed_multipleEigenvalueSetPentadiag2D`, `ae_simpleEigenvalues_randomPentadiag2D`,
    `dimH_multipleEigenvalueSetPentadiag2D_le`, `dense_compl_multipleEigenvalueSetPentadiag2D`,
    `interior_multipleEigenvalueSetPentadiag2D`, `isNowhereDense_multipleEigenvalueSetPentadiag2D`,
    `not_isUnit_pentadiagDiscriminantPoly2D`,
    `ringKrullDim_quotient_pentadiagDiscriminantPoly2D_add_one_le`,
    `ringKrullDim_quotient_pentadiagDiscriminantPoly2D_add_one_eq`,
    `nonposOffDiagPentadiagParam2D`, `literalPosOrthantPentadiagParam2D`,
    `mem_nonposOffDiagPentadiagParam2D_iff_forall_mesh_adj_neg`,
    `ae_isRegularValue_pentadiagHomotopy2D`, `pentadiagHomotopy2D_zeroSet_bounded`,
    `exists_pos_adj_entry_compl_literalPosOrthantPentadiagParam2D`,
    `exists_not_surjective_fderiv_extPentadiagHomotopy2D_compl_literalPosOrthant`,
    `not_forall_isRegularValue_extPentadiagHomotopy2D_compl_literalPosOrthant`

## Formalization notes

* In Section 3.2.1 (`nonlinear_eigenvalue_problem.tex:651, 692, 1201`, `arXiv:2101.09043v1`) and
  Section 3.2.2 (`nonlinear_eigenvalue_problem.tex:1396`), the prose defines `U₂ = (ℝ⁺)^(2mn - m)`
  and `\overline{U}₂ = (ℝ⁺)^(3mn - m - n)` and claims that for `K ∉ U₁ ∪ U₂` (respectively
  `\overline{K} ∉ \overline{U}₁ ∪ \overline{U}₂`), all nonzero off-diagonal entries of
  `(1 - t) A(K) + D` are negative and `0` is a regular value of `\tilde{H}` on `t ∈ [0, 1)`.
  However, the complement of the positive orthant `(ℝ⁺)^N` only forces at least one coordinate of
  `K` to be `≤ 0`, leaving off-diagonal coordinates free to be arbitrarily large and positive.
  Consequently, both off-diagonal negativity (`exists_pos_adj_entry_compl_literalPosOrthantParam2D`,
  `exists_pos_adj_entry_compl_literalPosOrthantPentadiagParam2D`) and submersion of `\tilde{H}` on
  `t ∈ [0, 1)` (`exists_not_surjective_fderiv_extHomotopy2D_compl_literalPosOrthant`,
  `exists_not_surjective_fderiv_extPentadiagHomotopy2D_compl_literalPosOrthant`) fail under the
  literal positive-orthant definitions. Replacing `ℝ^N \ U₂` by the cone of nonpositive
  off-diagonal parameters `nonposOffDiagParam2D` (`U₂ = {K | ∃ i j, a_{j,j+1}^{(i)} > 0}`) and
  `nonposOffDiagPentadiagParam2D` (`\overline{U}₂ = {\overline{K} | (∃ i j, a_{j,j+1}^{(i)} > 0) ∨
  (∃ i j, b_j^{(i)} > 0)}`), characterized as the exact mesh-independent neighbor-negativity
  cones (`mem_nonposOffDiagParam2D_iff_forall_mesh_adj_neg`,
  `mem_nonposOffDiagPentadiagParam2D_iff_forall_mesh_adj_neg`), restores all proofs and conclusions
  of Theorem 3.15 and Section 3.2.2 (`README.md#formalization-notes`).
-/

public section

open Function Matrix Module Set MeasureTheory WithLp
open scoped BigOperators ContDiff ENNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_09043

/-! ### 1. Off-Diagonal Parameter Cone `ℝ^(2mn - m) \ U₂` -/

section ParameterCone

/-- Parameter domain `ℝ^(2mn - m) \ U₂` of block-tridiagonal parameter vectors whose off-diagonal
entries `a_{j, j+1}^{(i)}` are all nonpositive. -/
def nonposOffDiagParam2D (m n : ℕ) : Set (TridiagParam2D m n) :=
  {K | ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0}

theorem mem_nonposOffDiagParam2D_iff {m n : ℕ} (K : TridiagParam2D m n) :
    K ∈ nonposOffDiagParam2D m n ↔
      ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0 :=
  Iff.rfl

/-- Open interior of `nonposOffDiagParam2D m n` where all off-diagonal entries `a_{j, j+1}^{(i)}`
are strictly negative. -/
def negOffDiagParam2D (m n : ℕ) : Set (TridiagParam2D m n) :=
  {K | ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) < 0}

theorem mem_negOffDiagParam2D_iff {m n : ℕ} (K : TridiagParam2D m n) :
    K ∈ negOffDiagParam2D m n ↔
      ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) < 0 :=
  Iff.rfl

theorem nonempty_negOffDiagParam2D (m n : ℕ) : (negOffDiagParam2D m n).Nonempty :=
  ⟨fun _ ↦ -1, fun _ _ _ ↦ by norm_num⟩

/-- `negOffDiagParam2D m n` is contained in `nonposOffDiagParam2D m n`. -/
theorem negOffDiagParam2D_subset_nonposOffDiagParam2D (m n : ℕ) :
    negOffDiagParam2D m n ⊆ nonposOffDiagParam2D m n :=
  fun _ hK i j hj ↦ (hK i j hj).le

/-- `negOffDiagParam2D m n` is open in `TridiagParam2D m n`. -/
theorem isOpen_negOffDiagParam2D (m n : ℕ) : IsOpen (negOffDiagParam2D m n) := by
  have : Finite (Fin m × {j : ℕ // 2 * j + 1 < 2 * n - 1}) :=
    Finite.of_injective
      (fun p : Fin m × {j : ℕ // 2 * j + 1 < 2 * n - 1} ↦
        (p.1, (⟨p.2.1, by have := p.2.2; omega⟩ : Fin (2 * n - 1))))
      (fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext h.1 (Subtype.ext h.2))
  have heq : negOffDiagParam2D m n =
      ⋂ (p : Fin m × {j : ℕ // 2 * j + 1 < 2 * n - 1}),
        {K : TridiagParam2D m n | K (p.1, ⟨2 * p.2.1 + 1, p.2.2⟩) < 0} := by
    ext K
    simp only [mem_negOffDiagParam2D_iff, mem_iInter, mem_ofPred_eq, Prod.forall, Subtype.forall]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply _) continuous_const

/-- The boundary `nonposOffDiagParam2D m n \ negOffDiagParam2D m n` has Lebesgue measure zero. -/
theorem volume_nonposOffDiagParam2D_diff_negOffDiagParam2D (m n : ℕ) :
    volume (nonposOffDiagParam2D m n \ negOffDiagParam2D m n) = 0 := by
  refine measure_mono_null (fun K ⟨hnonpos, hneg⟩ ↦ ?_)
    (measure_iUnion_null fun p : Fin m × Fin (2 * n - 1) ↦
      MvPolynomial.volume_setOfPred_eval_eq_zero
        (MvPolynomial.X p : MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ) (MvPolynomial.X_ne_zero p))
  simp only [mem_negOffDiagParam2D_iff, not_forall, not_lt] at hneg
  obtain ⟨i, j, hj, hge⟩ := hneg
  refine mem_iUnion.mpr ⟨(i, ⟨2 * j + 1, hj⟩), ?_⟩
  simp only [mem_ofPred_eq, MvPolynomial.eval_X]
  exact le_antisymm (hnonpos i j hj) hge

/-- Literal positive orthant `(ℝ⁺)^(2mn - m)` written for `U₂` in `arXiv:2101.09043v1`. -/
def literalPosOrthantParam2D (m n : ℕ) : Set (TridiagParam2D m n) :=
  {K | ∀ p, 0 < K p}

theorem mem_literalPosOrthantParam2D_iff {m n : ℕ} (K : TridiagParam2D m n) :
    K ∈ literalPosOrthantParam2D m n ↔ ∀ p, 0 < K p :=
  Iff.rfl

/-- Sharp mesh-independent characterization of `nonposOffDiagParam2D m n`: `K` has nonpositive
tridiagonal off-diagonal entries if and only if for all nonzero mesh sizes `h₁, h₂ ≠ 0`,
potentials `v`, shifts `lam`, and `t ∈ [0, 1)`, every 4-neighbor entry of
`homotopyOp2D (stiffness2D h₁ h₂ v) K lam t` is strictly negative. -/
theorem mem_nonposOffDiagParam2D_iff_forall_mesh_adj_neg {m n : ℕ} (K : TridiagParam2D m n) :
    K ∈ nonposOffDiagParam2D m n ↔
      ∀ (h₁ h₂ : ℝ), h₁ ≠ 0 → h₂ ≠ 0 → ∀ (v : Fin m × Fin n → ℝ) (lam t : ℝ),
        t ∈ Set.Ico 0 1 → ∀ p q : Fin m × Fin n, GridAdj p q →
          homotopyOp2D (stiffness2D h₁ h₂ v) K lam t p q < 0 := by
  refine ⟨fun hK h₁ h₂ hh₁ hh₂ v lam t ht p q hadj ↦
    homotopyOp2D_stiffness2D_adj_neg hh₁ hh₂ v hK lam ht.2 p q hadj, fun hall i j hj ↦ ?_⟩
  by_contra hpos
  push Not at hpos
  have h2K : 0 < 2 * K (i, ⟨2 * j + 1, hj⟩) := by linarith
  let h₂ : ℝ := 1 / Real.sqrt (2 * K (i, ⟨2 * j + 1, hj⟩))
  have hh₂_ne : h₂ ≠ 0 := (one_div_pos.mpr (Real.sqrt_pos.mpr h2K)).ne'
  let p : Fin m × Fin n := (i, ⟨j, by omega⟩)
  let q : Fin m × Fin n := (i, ⟨j + 1, by omega⟩)
  have hadj : GridAdj p q := (gridAdj_iff_cases p q).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hlt := hall 1 h₂ one_ne_zero hh₂_ne 0 0 0 ⟨le_rfl, zero_lt_one⟩ p q hadj
  rw [homotopyOp2D_stiffness2D_vert_super 1 h₂ 0 K 0 0 i ⟨j, by omega⟩ ⟨j + 1, by omega⟩ rfl] at hlt
  have hsq : h₂ ^ 2 = 1 / (2 * K (i, ⟨2 * j + 1, hj⟩)) := by
    dsimp [h₂]; rw [div_pow, one_pow, Real.sq_sqrt h2K.le]
  rw [hsq] at hlt
  have heq : (1 - (0 : ℝ)) * K (i, ⟨2 * j + 1, hj⟩) -
      1 / (2 * (1 / (2 * K (i, ⟨2 * j + 1, hj⟩)))) = 0 := by
    field_simp [hpos.ne']; ring
  linarith

/-- For all `1 ≤ m`, `2 ≤ n`, and `h₁, h₂ ≠ 0`, there exists `K ∉ multipleEigenvalueSet2D D ∪
literalPosOrthantParam2D m n` (`D = stiffness2D h₁ h₂ v`) for which the vertical-neighbor entry
`((1 - 0) • randomBlockTridiag2D K + D) ((0, 0), (0, 1))` is strictly positive. -/
theorem exists_pos_adj_entry_compl_literalPosOrthantParam2D {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {h₁ h₂ : ℝ} (_hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) :
    ∃ K : TridiagParam2D m n,
      K ∉ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) ∪ literalPosOrthantParam2D m n ∧
      0 < ((1 - (0 : ℝ)) • randomBlockTridiag2D K + stiffness2D h₁ h₂ v)
        (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  let idx0 : Fin m × Fin (2 * n - 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let idx1 : Fin m × Fin (2 * n - 1) := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let W : Set (TridiagParam2D m n) := {K | 1 / h₂ ^ 2 < K idx1 ∧ K idx0 < 0}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_apply idx1)).inter
      (isOpen_lt (continuous_apply idx0) continuous_const)
  have hW_ne : W.Nonempty := by
    refine ⟨fun ic ↦ if ic = idx0 then -1 else 1 / h₂ ^ 2 + 1, ?_⟩
    have hne10 : idx1 ≠ idx0 := fun h ↦ by simp [idx0, idx1, Fin.ext_iff] at h
    simp only [W, Set.mem_ofPred_eq, hne10, ↓reduceIte]
    exact ⟨by linarith, by norm_num⟩
  have hW_pos : 0 < volume W := hW_open.measure_pos volume hW_ne
  have hdiff_ne : (W \ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v)).Nonempty := by
    by_contra hempty
    have hsub : W ⊆ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) :=
      Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty)
    exact hW_pos.ne' (measure_mono_null hsub
      (volume_multipleEigenvalueSet2D_eq_zero (stiffness2D h₁ h₂ v)))
  obtain ⟨K, ⟨hK1, hK0⟩, hK_mult⟩ := hdiff_ne
  refine ⟨K, fun hmem ↦ ?_, ?_⟩
  · rcases hmem with hm1 | hm2
    · exact hK_mult hm1
    · exact (lt_irrefl (0 : ℝ)) ((hm2 idx0).trans hK0)
  · have hop := homotopyOp2D_stiffness2D_vert_super h₁ h₂ v K 0 0 ⟨0, by omega⟩
      ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    simp only [homotopyOp2D_def, Matrix.sub_apply, zero_smul, Matrix.zero_apply, sub_zero] at hop ⊢
    rw [hop]
    have hh2 : 0 < h₂ ^ 2 := sq_pos_of_ne_zero hh₂
    have hhalf : 1 / (2 * h₂ ^ 2) < 1 / h₂ ^ 2 :=
      div_lt_div_of_pos_left one_pos hh2 (by linarith)
    change 0 < 1 * K idx1 - 1 / (2 * h₂ ^ 2)
    linarith

end ParameterCone

/-! ### 2. Theorem 3.15: 2D Block-Tridiagonal Homotopy Regularity and Boundedness -/

section Theorem315

/-- **Theorem 3.15 (row full rank of `M(R⁰, :)`)**: for `6 ≤ n ≤ m`, `h₁ ≠ 0`, `h₂ ≠ 0`,
`K ∈ ℝ^(2mn - m) \ U₂`, and `t < 1`, at any nonzero solution `φ` of the 2D homotopy system,
the zero rows `M(R⁰, :)` of `M = (1 - t) A(K) + D - λ I` are linearly independent. -/
theorem linearIndependent_zeroRows_homotopyOp2D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ)
    {K : TridiagParam2D m n} (hK : K ∈ nonposOffDiagParam2D m n) (lam : ℝ) {t : ℝ} (ht : t < 1)
    (φ : Fin m × Fin n → ℝ) (hφne : φ ≠ 0)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0) :
    LinearIndependent ℝ
      (fun r : zeroRowSet (paramJac2D φ) ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).linearIndependent_zeroRows hn6 hnm hφne

private lemma exists_hasFDerivAt_linPerturbHomotopy2D {m n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (A : P →ₗ[ℝ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β h₁ h₂ : ℝ)
    (φ : Fin m × Fin n → ℝ) (lam t : ℝ) (K : P) :
    ∃ L : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] (Fin m × Fin n → ℝ) × ℝ,
      HasFDerivAt
        (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
          ((1 - z.1.2.2) • (A z.2 *ᵥ z.1.1) + D *ᵥ z.1.1 +
            (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1,
            (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1.1 z.1.1))) L ((φ, lam, t), K) ∧
      ∀ d : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P,
        L d =
          (((1 - t) • A K + D + (3 * t * β) • Matrix.diagonal (fun p ↦ φ p ^ 2) -
              lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) *ᵥ d.1.1 -
            d.1.2.1 • φ + d.1.2.2 • (β • vecCube φ - A K *ᵥ φ) +
            (1 - t) • (A d.2 *ᵥ φ), -dotProduct φ d.1.1) := by
  let πφ : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] (Fin m × Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin m × Fin n → ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ ((Fin m × Fin n → ℝ) × ℝ × ℝ) P)
  let πlam : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin m × Fin n → ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin m × Fin n → ℝ) × ℝ × ℝ) P))
  let πt : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin m × Fin n → ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin m × Fin n → ℝ) × ℝ × ℝ) P))
  let πK : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] P :=
    ContinuousLinearMap.snd ℝ ((Fin m × Fin n → ℝ) × ℝ × ℝ) P
  let h_p : ∀ p : Fin m × Fin n, HasFDerivAt
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦ z.1.1 p)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin n ↦ ℝ) p).comp πφ)
      ((φ, lam, t), K) := fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin n ↦ ℝ) p).hasFDerivAt.comp
      ((φ, lam, t), K) πφ.hasFDerivAt
  let fA (p q : Fin m × Fin n) : P →ₗ[ℝ] ℝ :=
    { toFun := fun K' ↦ A K' p q, map_add' := fun _ _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  let hA (p q : Fin m × Fin n) : HasFDerivAt
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦ A z.2 p q)
      ((fA p q).toContinuousLinearMap.comp πK) ((φ, lam, t), K) :=
    (fA p q).toContinuousLinearMap.hasFDerivAt.comp ((φ, lam, t), K) πK.hasFDerivAt
  have hf1 : ∀ p : Fin m × Fin n, ∃ L₁ : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] ℝ,
      HasFDerivAt (fun z ↦ ((1 - z.1.2.2) • (A z.2 *ᵥ z.1.1) + D *ᵥ z.1.1 +
        (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1) p) L₁ ((φ, lam, t), K) ∧
      ∀ d, L₁ d = (((1 - t) • A K + D + (3 * t * β) • Matrix.diagonal (fun q ↦ φ q ^ 2) -
            lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) *ᵥ d.1.1 -
          d.1.2.1 • φ + d.1.2.2 • (β • vecCube φ - A K *ᵥ φ) +
          (1 - t) • (A d.2 *ᵥ φ)) p := by
    intro p
    rw [show (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
        ((1 - z.1.2.2) • (A z.2 *ᵥ z.1.1) + D *ᵥ z.1.1 +
          (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1) p) =
        fun z ↦ (1 - z.1.2.2) * (∑ q, A z.2 p q * z.1.1 q) + (∑ q, D p q * z.1.1 q) +
          (z.1.2.2 * β) * (z.1.1 p * (z.1.1 p * z.1.1 p)) - z.1.2.1 * z.1.1 p from by
      ext z; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
        dotProduct, vecCube_apply]; ring]
    have h1 := ((hasFDerivAt_const (1 : ℝ) _).sub πt.hasFDerivAt).mul
      (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hA p q).mul (h_p q))
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (h_p q).const_mul (D p q)
    have h3 := (πt.hasFDerivAt.mul_const β).mul ((h_p p).mul ((h_p p).mul (h_p p)))
    refine ⟨_, ((h1.add h2).add h3).sub (πlam.hasFDerivAt.mul (h_p p)), fun d ↦ ?_⟩
    simp only [sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', fA, LinearMap.coe_mk,
      AddHom.coe_mk, zero_apply, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, vecCube_apply,
      smul_eq_mul, mulVec, dotProduct, πφ, πlam, πt, πK, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Finset.mul_sum, Finset.sum_add_distrib]
    rw [show ∑ i, 3 * t * β * (Matrix.diagonal (fun q ↦ φ q ^ 2) p i * d.1.1 i) =
        3 * t * β * φ p ^ 2 * d.1.1 p by simp [Matrix.diagonal_apply]; ring,
      show (∑ i, φ i * A d.2 p i) = ∑ i, A d.2 p i * φ i from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    simp only [← Finset.mul_sum]; ring
  choose L₁ hL₁ hL₁_apply using hf1
  have hf2 : ∃ L₂ : (((Fin m × Fin n → ℝ) × ℝ × ℝ) × P) →L[ℝ] ℝ,
      HasFDerivAt (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
        (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1.1 z.1.1)) L₂ ((φ, lam, t), K) ∧
      ∀ d : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P, L₂ d = -dotProduct φ d.1.1 := by
    rw [show (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
        (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1.1 z.1.1)) =
        fun z ↦ (1 / 2 : ℝ) * (1 / (h₁ * h₂) - ∑ p, z.1.1 p * z.1.1 p) from by
      ext z; simp [dotProduct]]
    refine ⟨_, ((hasFDerivAt_const (1 / (h₁ * h₂)) _).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ (h_p p).mul (h_p p))).const_mul _,
      fun d ↦ ?_⟩
    simp only [smul_apply, sub_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, πφ, ContinuousLinearMap.coe_fst', zero_apply, smul_eq_mul,
      dotProduct]
    simp only [zero_sub, mul_neg, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
  obtain ⟨L₂, hL₂, hL₂_apply⟩ := hf2
  refine ⟨(ContinuousLinearMap.pi L₁).prod L₂, (hasFDerivAt_pi.mpr hL₁).prodMk hL₂, fun d ↦ ?_⟩
  exact Prod.ext (funext fun p ↦ by simp [hL₁_apply]) (by simp [hL₂_apply])

private lemma contDiff_linPerturbHomotopy2D {m n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (A : P →ₗ[ℝ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β h₁ h₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω)
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
        ((1 - z.1.2.2) • (A z.2 *ᵥ z.1.1) + D *ᵥ z.1.1 +
          (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1,
          (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1.1 z.1.1))) := by
  have ht : ContDiff ℝ ⊤ (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦ z.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hlam : ContDiff ℝ ⊤ (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦ z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hφ (p : Fin m × Fin n) :
      ContDiff ℝ ⊤ (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦ z.1.1 p) :=
    (contDiff_apply ℝ (fun _ : Fin m × Fin n ↦ ℝ) p).comp (contDiff_fst.comp contDiff_fst)
  let fA (p q : Fin m × Fin n) : P →ₗ[ℝ] ℝ :=
    { toFun := fun K' ↦ A K' p q, map_add' := fun _ _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  refine ContDiff.prodMk (contDiff_pi.mpr fun p ↦ ?_)
    (contDiff_const.mul (contDiff_const.sub (ContDiff.sum fun p _ ↦ (hφ p).mul (hφ p))))
  exact ((((contDiff_const.sub ht).mul (ContDiff.sum fun q _ ↦
    ((fA p q).toContinuousLinearMap.contDiff.comp contDiff_snd).mul (hφ q))).add
    (ContDiff.sum fun q _ ↦ contDiff_const.mul (hφ q))).add
    ((ht.mul contDiff_const).mul ((hφ p).pow 3))).sub (hlam.mul (hφ p))

private lemma isRegularValue_linPerturbHomotopy2D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (A : P →ₗ[ℝ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (injK : TridiagParam2D m n → P)
    (hinjK : ∀ (φ : Fin m × Fin n → ℝ) (dK : TridiagParam2D m n),
      A (injK dK) *ᵥ φ = paramJac2D φ *ᵥ dK)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (β : ℝ) (v : Fin m × Fin n → ℝ)
    {φ : Fin m × Fin n → ℝ} {lam t : ℝ} {K : P} (ht : t < 1)
    (_hz1 : (1 - t) • (A K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ + (t * β) • vecCube φ - lam • φ = 0)
    (hz2 : (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ) = 0)
    (hSt : IsStencilOp ((1 - t) • A K + stiffness2D h₁ h₂ v -
      lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) φ) :
    Surjective (fderiv ℝ
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
        ((1 - z.1.2.2) • (A z.2 *ᵥ z.1.1) + stiffness2D h₁ h₂ v *ᵥ z.1.1 +
          (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1,
          (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1.1 z.1.1))) ((φ, lam, t), K)) := by
  classical
  obtain ⟨L, hL, hL_apply⟩ :=
    exists_hasFDerivAt_linPerturbHomotopy2D A (stiffness2D h₁ h₂ v) β h₁ h₂ φ lam t K
  rw [hL.fderiv]
  have hφ_norm : dotProduct φ φ ≠ 0 := by
    have hsub : 1 / (h₁ * h₂) - dotProduct φ φ = 0 :=
      (mul_eq_zero.mp hz2).resolve_left (by norm_num)
    rw [show dotProduct φ φ = 1 / (h₁ * h₂) from (sub_eq_zero.mp hsub).symm]
    exact one_div_ne_zero (mul_ne_zero hh₁ hh₂)
  have hφne : φ ≠ 0 := fun h0 ↦ hφ_norm (by simp [h0])
  let M := (1 - t) • A K + stiffness2D h₁ h₂ v -
    lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
  have hMφ : ∀ p ∈ zeroRowSet (paramJac2D φ), (M *ᵥ φ) p = 0 := fun p hp ↦
    hSt.mulVec_zero_at_zero p ((mem_zeroRowsOfSet_iff φ univ p).mp ⟨trivial, hp⟩).2.1
  have hli0 := hSt.linearIndependent_zeroRows hn6 hnm hφne
  intro ⟨w, r⟩
  obtain ⟨dφ, hdφ⟩ :=
    surjective_bordered_zeroRows hli0 hMφ hφ_norm (fun p : zeroRowSet (paramJac2D φ) ↦ w p.1, r)
  simp only [Prod.mk.injEq] at hdφ; rcases hdφ with ⟨hdφ_row, hdφ_norm⟩
  let J := (1 - t) • A K + stiffness2D h₁ h₂ v +
    (3 * t * β) • Matrix.diagonal (fun p ↦ φ p ^ 2) -
    lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  let y : nonzeroRowSet (paramJac2D φ) → ℝ := fun p ↦ (1 - t)⁻¹ * (w p.1 - (J *ᵥ dφ) p.1)
  obtain ⟨dK, hdK⟩ := surjective_dotProduct_rows_of_linearIndependent
    (fun p : nonzeroRowSet (paramJac2D φ) ↦ paramJac2D φ p.1)
    (linearIndependent_nonzeroRows_paramJac2D φ) y
  refine ⟨((dφ, 0, 0), injK dK), ?_⟩
  rw [hL_apply]
  refine Prod.ext (funext fun p ↦ ?_) hdφ_norm
  simp only [zero_smul, sub_zero, add_zero, hinjK, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp0 : p ∈ zeroRowSet (paramJac2D φ)
  · have hφp : φ p = 0 := ((mem_zeroRowsOfSet_iff φ univ p).mp ⟨trivial, hp0⟩).2.1
    have hBp : (paramJac2D φ *ᵥ dK) p = 0 := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun c _ ↦ by rw [(mem_zeroRowSet_iff _ _).mp hp0 c, zero_mul]
    have hJp : (J *ᵥ dφ) p = (M *ᵥ dφ) p := by
      simp only [J, M, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_diagonal, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hφp]
      ring
    rw [hBp, mul_zero, add_zero, hJp]; exact congrFun hdφ_row ⟨p, hp0⟩
  · have hp_nz : p ∈ nonzeroRowSet (paramJac2D φ) := by rwa [← compl_zeroRowSet_eq_nonzeroRowSet]
    have hBp : (paramJac2D φ *ᵥ dK) p = y ⟨p, hp_nz⟩ := congrFun hdK ⟨p, hp_nz⟩
    rw [hBp]; dsimp only [y, J]; field_simp [ht1]; ring

private lemma not_surjective_fderiv_linPerturbHomotopy2D_of_col0_sum_zero {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (A : P →ₗ[ℝ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β h₁ h₂ : ℝ)
    (φ : Fin m × Fin n → ℝ) (lam t : ℝ) (K : P)
    (hφ0 : ∀ i : Fin m, φ (i, ⟨0, hn⟩) = 0)
    (hAφ0 : ∀ (K' : P) (i : Fin m), (A K' *ᵥ φ) (i, ⟨0, hn⟩) = 0)
    (hrow0 : ∀ q : Fin m × Fin n,
      ∑ i : Fin m, ((1 - t) • A K + D -
        lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) (i, ⟨0, hn⟩) q = 0) :
    ¬ Surjective (fderiv ℝ
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × P ↦
        ((1 - z.1.2.2) • (A z.2 *ᵥ z.1.1) + D *ᵥ z.1.1 +
          (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1,
          (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1.1 z.1.1))) ((φ, lam, t), K)) := by
  obtain ⟨L, hL, hL_apply⟩ := exists_hasFDerivAt_linPerturbHomotopy2D A D β h₁ h₂ φ lam t K
  rw [hL.fderiv]
  intro hsurj
  let p00 : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  obtain ⟨d, hd⟩ := hsurj (Pi.single p00 1, 0)
  have hsum_L : ∑ i : Fin m, (L d).1 (i, ⟨0, hn⟩) = 0 := by
    rw [hL_apply]
    have hterm : ∀ i : Fin m,
        (((1 - t) • A K + D + (3 * t * β) • Matrix.diagonal (fun p ↦ φ p ^ 2) -
            lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) *ᵥ d.1.1 -
          d.1.2.1 • φ + d.1.2.2 • (β • vecCube φ - A K *ᵥ φ) +
          (1 - t) • (A d.2 *ᵥ φ)) (i, ⟨0, hn⟩) =
        (((1 - t) • A K + D - lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) *ᵥ
          d.1.1) (i, ⟨0, hn⟩) := fun i ↦ by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecCube_apply,
        hφ0 i, hAφ0 K i, hAφ0 d.2 i]
      ring
    simp_rw [hterm]
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [← Finset.sum_mul, hrow0 q, zero_mul]
  have hsum_rhs : ∑ i : Fin m, (Pi.single p00 (1 : ℝ) : Fin m × Fin n → ℝ) (i, ⟨0, hn⟩) = 1 := by
    have hpt : ∀ i : Fin m, (Pi.single p00 (1 : ℝ) : Fin m × Fin n → ℝ) (i, ⟨0, hn⟩) =
        if i = ⟨0, hm⟩ then 1 else 0 := fun i ↦ by
      by_cases hi : i = ⟨0, hm⟩
      · subst hi; simp [p00]
      · have hnep : (i, ⟨0, hn⟩) ≠ p00 := fun h ↦ hi (congrArg Prod.fst h)
        simp only [Pi.single_eq_of_ne hnep, hi, ↓reduceIte]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [congrArg Prod.fst hd] at hsum_L
  dsimp only at hsum_L
  linarith

private def randomBlockTridiag2DLin (m n : ℕ) :
    TridiagParam2D m n →ₗ[ℝ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ where
  toFun := randomBlockTridiag2D
  map_add' K₁ K₂ := by
    ext p q
    simp only [randomBlockTridiag2D_apply, tridiagBlock1D_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c K := by
    ext p q
    simp only [randomBlockTridiag2D_apply, tridiagBlock1D_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The parameter-extended 2D homotopy `extHomotopy2D` is `C^⊤` on the entire ambient space. -/
theorem contDiff_extHomotopy2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β h₁ h₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω)
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × TridiagParam2D m n ↦
        extHomotopy2D D β h₁ h₂ z.1.1 z.1.2.1 z.1.2.2 z.2) :=
  contDiff_linPerturbHomotopy2D (randomBlockTridiag2DLin m n) D β h₁ h₂

/-- **Theorem 3.15 (submersion of `extHomotopy2D` on `t < 1`)**: for `6 ≤ n ≤ m`, `h₁ ≠ 0`,
`h₂ ≠ 0`, and `K ∈ nonposOffDiagParam2D m n`, `0` is a regular value of
`extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂` on `t < 1`. -/
theorem isRegularValue_extHomotopy2D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (β : ℝ) (v : Fin m × Fin n → ℝ)
    {φ : Fin m × Fin n → ℝ} {lam t : ℝ} {K : TridiagParam2D m n}
    (hK : K ∈ nonposOffDiagParam2D m n) (ht : t < 1)
    (hz : extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ φ lam t K = 0) :
    Surjective (fderiv ℝ
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × TridiagParam2D m n ↦
        extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z.1.1 z.1.2.1 z.1.2.2 z.2)
      ((φ, lam, t), K)) := by
  rw [extHomotopy2D_def, homotopy2D_def, Prod.mk_eq_zero] at hz
  exact isRegularValue_linPerturbHomotopy2D hn6 hnm (randomBlockTridiag2DLin m n) id
    (fun φ' dK ↦ (paramJac2D_mulVec φ' dK).symm) hh₁ hh₂ β v ht hz.1 hz.2
    (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hz.1)

/-- **Theorem 3.15(i)**: for `6 ≤ n ≤ m`, `0 < h₁`, `0 < h₂`, `β : ℝ`, and `v : Fin m × Fin n → ℝ`,
for almost every `K ∈ nonposOffDiagParam2D m n \ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v)`,
`0` is a regular value of `homotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ K` on `t ∈ [0, 1)`. -/
theorem ae_isRegularValue_homotopy2D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (β : ℝ) (v : Fin m × Fin n → ℝ) :
    volume {K ∈ nonposOffDiagParam2D m n \ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) |
      ¬ ∀ (φ : Fin m × Fin n → ℝ) (lam t : ℝ), t ∈ Set.Ico 0 1 →
        homotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ K φ lam t = 0 →
        Surjective (fderiv ℝ (fun z : (Fin m × Fin n → ℝ) × ℝ × ℝ ↦
          homotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ K z.1 z.2.1 z.2.2) (φ, lam, t))} = 0 := by
  let M : Set ((Fin m × Fin n → ℝ) × ℝ × ℝ) := {z | z.2.2 < 1}
  let P : Set (TridiagParam2D m n) :=
    negOffDiagParam2D m n \ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v)
  have hM : IsOpen M := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hP : IsOpen P :=
    (isOpen_negOffDiagParam2D m n).sdiff (isClosed_multipleEigenvalueSet2D (stiffness2D h₁ h₂ v))
  have hSard := parametrized_sard_ae hM hP
    (f := fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × TridiagParam2D m n ↦
      extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z.1.1 z.1.2.1 z.1.2.2 z.2)
    (k := (⊤ : ℕ∞ω)) le_top (contDiff_extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂).contDiffOn
    (y := 0) fun z hz h0 ↦ isRegularValue_extHomotopy2D hn6 hnm hh₁.ne' hh₂.ne' β v
      (negOffDiagParam2D_subset_nonposOffDiagParam2D m n hz.2.1) hz.1 h0
  have hcomb : volume (({K ∈ P | ¬ ∀ x ∈ M,
      extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ x.1 x.2.1 x.2.2 K = 0 →
      Surjective (fderiv ℝ (fun x' ↦
        extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ x'.1 x'.2.1 x'.2.2 K) x)}) ∪
      (nonposOffDiagParam2D m n \ negOffDiagParam2D m n)) = 0 :=
    measure_union_null hSard (volume_nonposOffDiagParam2D_diff_negOffDiagParam2D m n)
  refine measure_mono_null (fun K ⟨⟨hK_nonpos, hK_mult⟩, hnot⟩ ↦ ?_) hcomb
  by_cases hK_neg : K ∈ negOffDiagParam2D m n
  · exact Or.inl ⟨⟨hK_neg, hK_mult⟩, fun hall ↦ hnot fun φ lam t ht h0 ↦ hall (φ, lam, t) ht.2 h0⟩
  · exact Or.inr ⟨hK_nonpos, hK_neg⟩

private lemma sum_sq_sq_le_dotProduct_sq_2D {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    ∑ i : ι, (φ i ^ 2) ^ 2 ≤ (dotProduct φ φ) ^ 2 := by
  classical
  simp only [dotProduct]
  have hsq : ∀ i : ι, (φ i ^ 2) ^ 2 = (φ i * φ i) ^ 2 := fun i ↦ by ring
  simp_rw [hsq]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ φ a * φ a := mul_self_nonneg (φ a)
    have hs0 : 0 ≤ ∑ i ∈ s, φ i * φ i := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (φ i)
    nlinarith

private lemma general_homotopy2D_bounds {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (A D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β : ℝ)
    {φ : Fin m × Fin n → ℝ} {lam t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (h1 : (1 - t) • (A *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ = 0)
    (h2 : (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ) = 0) :
    dotProduct φ φ = 1 / (h₁ * h₂) ∧
      ‖φ‖ ≤ 1 / Real.sqrt (h₁ * h₂) ∧
      |lam| ≤ ‖A‖ + ‖D‖ + |β| / (h₁ * h₂) := by
  have hh : 0 < h₁ * h₂ := mul_pos hh₁ hh₂
  have hdot : dotProduct φ φ = 1 / (h₁ * h₂) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).symm
  have hφ_norm : ‖φ‖ ≤ 1 / Real.sqrt (h₁ * h₂) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro p
    have hsq_le : φ p ^ 2 ≤ 1 / (h₁ * h₂) := hdot ▸ by
      rw [show φ p ^ 2 = φ p * φ p from sq (φ p)]
      exact Finset.single_le_sum (fun q _ ↦ mul_self_nonneg (φ q)) (Finset.mem_univ p)
    simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one,
      Real.sqrt_one] using Real.sqrt_le_sqrt hsq_le
  have hquad : ∀ M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ,
      |dotProduct φ (M *ᵥ φ)| ≤ ‖M‖ * (1 / (h₁ * h₂)) := fun M ↦ by
    let x : EuclideanSpace ℝ (Fin m × Fin n) := toLp 2 φ
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m × Fin n) M
    have hx_norm : ‖x‖ ^ 2 = 1 / (h₁ * h₂) := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [x, dotProduct, sq] using hdot
    rw [show dotProduct φ (M *ᵥ φ) = inner ℝ x (L x) from by
      simpa [x, L] using (Matrix.inner_toEuclideanCLM (n := Fin m × Fin n) M x x).symm]
    calc |inner ℝ x (L x)| ≤ ‖x‖ * ‖L x‖ := abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (‖L‖ * ‖x‖) := by gcongr; exact L.le_opNorm x
      _ = ‖M‖ * (1 / (h₁ * h₂)) := by
          dsimp only [L]; rw [Matrix.cstar_norm_def, mul_left_comm, ← sq, hx_norm]
  have hcub : |dotProduct φ (vecCube φ)| ≤ (1 / (h₁ * h₂)) ^ 2 := by
    rw [show dotProduct φ (vecCube φ) = ∑ p : Fin m × Fin n, (φ p ^ 2) ^ 2 from by
      simp only [dotProduct, vecCube_apply]; exact Finset.sum_congr rfl fun p _ ↦ by ring,
      abs_of_nonneg (Finset.sum_nonneg fun p _ ↦ sq_nonneg (φ p ^ 2))]
    exact (sum_sq_sq_le_dotProduct_sq_2D φ).trans_eq (by rw [hdot])
  have hlam_eq : lam = (h₁ * h₂) * ((1 - t) * dotProduct φ (A *ᵥ φ) +
      dotProduct φ (D *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ)) := by
    have hdot1 : dotProduct φ ((1 - t) • (A *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ) = 0 :=
      by rw [h1, dotProduct_zero]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot] at hdot1
    have hmul : lam * (1 / (h₁ * h₂)) = (1 - t) * dotProduct φ (A *ᵥ φ) +
        dotProduct φ (D *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ) := by linarith
    calc lam = (h₁ * h₂) * (lam * (1 / (h₁ * h₂))) := by field_simp [hh.ne']
      _ = _ := by rw [hmul]
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hlam_bound : |lam| ≤ ‖A‖ + ‖D‖ + |β| / (h₁ * h₂) := by
    rw [hlam_eq, abs_mul, abs_of_pos hh]
    have htri : |(1 - t) * dotProduct φ (A *ᵥ φ) + dotProduct φ (D *ᵥ φ) +
        (t * β) * dotProduct φ (vecCube φ)| ≤
        (1 - t) * |dotProduct φ (A *ᵥ φ)| + |dotProduct φ (D *ᵥ φ)| +
          (t * |β|) * |dotProduct φ (vecCube φ)| := by
      simpa only [abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht.1] using
        (abs_add_le ((1 - t) * dotProduct φ (A *ᵥ φ) + dotProduct φ (D *ᵥ φ))
          ((t * β) * dotProduct φ (vecCube φ))).trans (add_le_add_left (abs_add_le _ _) _)
    have hb1 := mul_le_mul_of_nonneg_left (hquad A) ht0
    have hb2 := hquad D
    have hb3 := mul_le_mul_of_nonneg_left hcub (mul_nonneg ht.1 (abs_nonneg β))
    have hsum_b : |(1 - t) * dotProduct φ (A *ᵥ φ) + dotProduct φ (D *ᵥ φ) +
        (t * β) * dotProduct φ (vecCube φ)| ≤ (1 - t) * (‖A‖ * (1 / (h₁ * h₂))) +
          ‖D‖ * (1 / (h₁ * h₂)) + (t * |β|) * (1 / (h₁ * h₂)) ^ 2 := by linarith
    calc (h₁ * h₂) * |(1 - t) * dotProduct φ (A *ᵥ φ) + dotProduct φ (D *ᵥ φ) +
          (t * β) * dotProduct φ (vecCube φ)|
        ≤ (h₁ * h₂) * ((1 - t) * (‖A‖ * (1 / (h₁ * h₂))) + ‖D‖ * (1 / (h₁ * h₂)) +
            (t * |β|) * (1 / (h₁ * h₂)) ^ 2) := mul_le_mul_of_nonneg_left hsum_b hh.le
      _ = (1 - t) * ‖A‖ + ‖D‖ + (t * |β|) / (h₁ * h₂) := by field_simp [hh.ne']
      _ ≤ 1 * ‖A‖ + ‖D‖ + (1 * |β|) / (h₁ * h₂) := by
          gcongr <;> [linarith [ht.1]; exact ht.2.le]
      _ = ‖A‖ + ‖D‖ + |β| / (h₁ * h₂) := by ring
  exact ⟨hdot, hφ_norm, hlam_bound⟩

/-- **Theorem 3.15(ii) (a priori norm bounds)**: every solution `(φ, lam, t)` with `t ∈ [0, 1)`
of `homotopy2D D β h₁ h₂ K φ lam t = 0` satisfies `φ ⬝ᵥ φ = 1 / (h₁ * h₂)`,
`‖φ‖ ≤ 1 / √(h₁ * h₂)`, and `|lam| ≤ ‖randomBlockTridiag2D K‖ + ‖D‖ + |β| / (h₁ * h₂)`. -/
theorem homotopy2D_solution_bounds {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β : ℝ) (K : TridiagParam2D m n)
    {φ : Fin m × Fin n → ℝ} {lam t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (h0 : homotopy2D D β h₁ h₂ K φ lam t = 0) :
    dotProduct φ φ = 1 / (h₁ * h₂) ∧
      ‖φ‖ ≤ 1 / Real.sqrt (h₁ * h₂) ∧
      |lam| ≤ ‖randomBlockTridiag2D K‖ + ‖D‖ + |β| / (h₁ * h₂) := by
  rw [homotopy2D_def, Prod.mk_eq_zero] at h0
  exact general_homotopy2D_bounds hh₁ hh₂ (randomBlockTridiag2D K) D β ht h0.1 h0.2

private lemma general_homotopy2D_zeroSet_bounded {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (A D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β : ℝ) :
    Bornology.IsBounded
      {z : (Fin m × Fin n → ℝ) × ℝ × ℝ | z.2.2 ∈ Set.Ico 0 1 ∧
        ((1 - z.2.2) • (A *ᵥ z.1) + D *ᵥ z.1 + (z.2.2 * β) • vecCube z.1 - z.2.1 • z.1,
          (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct z.1 z.1)) = 0} := by
  let R : ℝ := max (1 / Real.sqrt (h₁ * h₂)) (max (‖A‖ + ‖D‖ + |β| / (h₁ * h₂)) 1)
  refine (Metric.isBounded_iff_subset_closedBall (0 : (Fin m × Fin n → ℝ) × ℝ × ℝ)).mpr ⟨R, ?_⟩
  rintro ⟨φ, lam, t⟩ ⟨ht, h0⟩
  rw [Prod.mk_eq_zero] at h0
  obtain ⟨_, hφ, hlam⟩ := general_homotopy2D_bounds hh₁ hh₂ A D β ht h0.1 h0.2
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  refine max_le (hφ.trans (le_max_left _ _)) (max_le ?_ ?_)
  · exact (Real.norm_eq_abs lam ▸ hlam).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    exact (Real.norm_eq_abs t ▸ ht_abs).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Theorem 3.15(ii) (boundedness of 2D homotopy paths)**: for `0 < h₁`, `0 < h₂`, `β : ℝ`,
`D`, and `K`, the zero set `{(φ, λ, t) ∈ ℝ^(mn) × ℝ × [0, 1) | H(φ, λ, t) = 0}` is bounded. -/
theorem homotopy2D_zeroSet_bounded {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β : ℝ) (K : TridiagParam2D m n) :
    Bornology.IsBounded
      {z : (Fin m × Fin n → ℝ) × ℝ × ℝ |
        z.2.2 ∈ Set.Ico 0 1 ∧ homotopy2D D β h₁ h₂ K z.1 z.2.1 z.2.2 = 0} :=
  general_homotopy2D_zeroSet_bounded hh₁ hh₂ (randomBlockTridiag2D K) D β

/-- For all `6 ≤ n ≤ m`, `0 < h₁`, `0 < h₂`, `β : ℝ`, and `v : Fin m × Fin n → ℝ`, there exists
`K ∉ multipleEigenvalueSet2D D ∪ literalPosOrthantParam2D m n` (`D = stiffness2D h₁ h₂ v`) and a
homotopy zero `(φ, lam, t)` with `t ∈ [0, 1)` at which `M(R⁰, :)` is linearly dependent and
`fderiv ℝ extHomotopy2D` is not surjective. -/
theorem exists_not_surjective_fderiv_extHomotopy2D_compl_literalPosOrthant {m n : ℕ}
    (hn6 : 6 ≤ n) (hnm : n ≤ m) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (β : ℝ)
    (v : Fin m × Fin n → ℝ) :
    ∃ (K : TridiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam t : ℝ),
      K ∉ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) ∪ literalPosOrthantParam2D m n ∧
      t ∈ Set.Ico 0 1 ∧
      extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ φ lam t K = 0 ∧
      ¬ LinearIndependent ℝ
        (fun r : zeroRowSet (paramJac2D φ) ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) ∧
      ¬ Surjective (fderiv ℝ
        (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × TridiagParam2D m n ↦
          extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z.1.1 z.1.2.1 z.1.2.2 z.2)
        ((φ, lam, t), K)) := by
  obtain ⟨K, φ, t, hK_mult, hK5, ht, hhom, hφ01, hrow0, hnli⟩ :=
    exists_cex_col0_dependent_tridiagParam2D hn6 hnm hh₁ hh₂ β v
  refine ⟨K, φ, 0, t, fun hmem ↦ ?_, ht, hhom, hnli, ?_⟩
  · rcases hmem with hm1 | hm2
    · exact hK_mult hm1
    · exact (lt_irrefl (0 : ℝ)) ((hm2 _).trans hK5)
  · refine not_surjective_fderiv_linPerturbHomotopy2D_of_col0_sum_zero (by omega) (by omega)
      (randomBlockTridiag2DLin m n) (stiffness2D h₁ h₂ v) β h₁ h₂ φ 0 t K
      (fun i ↦ hφ01 i ⟨0, by omega⟩ (Nat.zero_le _)) (fun K' i ↦ ?_) hrow0
    change (randomBlockTridiag2D K' *ᵥ φ) (i, ⟨0, by omega⟩) = 0
    rw [randomBlockTridiag2D_mulVec_apply]
    simp [hφ01 i ⟨0, by omega⟩ (Nat.zero_le _), hφ01 i ⟨1, by omega⟩ le_rfl]

/-- Disproof of universal `0`-regularity of `extHomotopy2D` on `t ∈ [0, 1)` over the literal
positive-orthant complement `ℝ^(2mn - m) \ (U₁ ∪ (ℝ⁺)^(2mn - m))` in `arXiv:2101.09043v1`. -/
theorem not_forall_isRegularValue_extHomotopy2D_compl_literalPosOrthant :
    ¬ ∀ (m n : ℕ), 6 ≤ n → n ≤ m → ∀ (h₁ h₂ β : ℝ), 0 < h₁ → 0 < h₂ → 0 < β →
      ∀ (v : Fin m × Fin n → ℝ), (∀ p, 0 ≤ v p) →
      ∀ (K : TridiagParam2D m n),
        K ∉ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) ∪ literalPosOrthantParam2D m n →
      ∀ (φ : Fin m × Fin n → ℝ) (lam t : ℝ), t ∈ Set.Ico 0 1 →
        extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ φ lam t K = 0 →
        Surjective (fderiv ℝ
          (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × TridiagParam2D m n ↦
            extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z.1.1 z.1.2.1 z.1.2.2 z.2)
          ((φ, lam, t), K)) := by
  intro hall
  obtain ⟨K, φ, lam, t, hK, ht, hz, _, hnsurj⟩ :=
    exists_not_surjective_fderiv_extHomotopy2D_compl_literalPosOrthant
      (le_refl 6) (le_refl 6) zero_lt_one zero_lt_one 1 0
  exact hnsurj (hall 6 6 le_rfl le_rfl 1 1 1 zero_lt_one zero_lt_one zero_lt_one 0
    (fun _ ↦ le_rfl) K hK φ lam t ht hz)

end Theorem315

/-! ### 4. Section 3.2.2: Random Pentadiagonal Homotopy and Lemma 3.16 -/

section Pentadiagonal322

/-- Parameter space `ℝ^(2mn - m) × ℝ^((m - 1)n)` for the random symmetric pentadiagonal matrix
`\overline{A}(\overline{K})` with tridiagonal diagonal blocks `A_i` and diagonal off-diagonal
blocks `\overline{A}_i` (Section 3.2.2). -/
abbrev PentadiagParam2D (m n : ℕ) := TridiagParam2D m n × (Fin (m - 1) × Fin n → ℝ)

/-- Random symmetric pentadiagonal matrix `\overline{A}(\overline{K}) ∈ ℝ^{mn × mn}` obtained by
adding block-superdiagonal and block-subdiagonal diagonal blocks `\overline{A}_i = diag(b_1^{(i)},
..., b_n^{(i)})` to `randomBlockTridiag2D K.1`. -/
@[expose] def randomPentadiag2D {m n : ℕ} (K : PentadiagParam2D m n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  randomBlockTridiag2D K.1 + Matrix.of fun p q ↦
    if p.2 = q.2 then
      if h1 : p.1.1 + 1 = q.1.1 then K.2 (⟨p.1.1, by omega⟩, p.2)
      else if h2 : q.1.1 + 1 = p.1.1 then K.2 (⟨q.1.1, by omega⟩, p.2)
      else 0
    else 0

@[simp, grind =]
theorem randomPentadiag2D_apply {m n : ℕ} (K : PentadiagParam2D m n) (p q : Fin m × Fin n) :
    randomPentadiag2D K p q = randomBlockTridiag2D K.1 p q +
      if p.2 = q.2 then
        if h1 : p.1.1 + 1 = q.1.1 then K.2 (⟨p.1.1, by omega⟩, p.2)
        else if h2 : q.1.1 + 1 = p.1.1 then K.2 (⟨q.1.1, by omega⟩, p.2)
        else 0
      else 0 := rfl

/-- `randomPentadiag2D K` is symmetric for every `K : PentadiagParam2D m n`. -/
theorem isSymm_randomPentadiag2D {m n : ℕ} (K : PentadiagParam2D m n) :
    (randomPentadiag2D K).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, randomPentadiag2D_apply]
  have hsym : randomBlockTridiag2D K.1 q p = randomBlockTridiag2D K.1 p q :=
    congrFun (congrFun (isSymm_randomBlockTridiag2D K.1) p) q
  rw [hsym]
  congr 1; by_cases hp2 : p.2 = q.2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp2.symm).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim), hp2]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp2 h.symm).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]

/-- On the block-tridiagonal subspace `(dK, 0)`,
`randomPentadiag2D (dK, 0) *ᵥ φ = paramJac2D φ *ᵥ dK`. -/
theorem randomPentadiag2D_inl_mulVec {m n : ℕ} (φ : Fin m × Fin n → ℝ) (dK : TridiagParam2D m n) :
    randomPentadiag2D (dK, 0) *ᵥ φ = paramJac2D φ *ᵥ dK := by
  have hmat : randomPentadiag2D (dK, 0) = randomBlockTridiag2D dK := by
    ext p q; simp only [randomPentadiag2D_apply, Pi.zero_apply]; split_ifs <;> ring
  rw [hmat, paramJac2D_mulVec]

/-- Two-dimensional homotopy map with random pentadiagonal matrix `\overline{A}(\overline{K})`. -/
@[expose] noncomputable def pentadiagHomotopy2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (K : PentadiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) :
    (Fin m × Fin n → ℝ) × ℝ :=
  ((1 - t) • (randomPentadiag2D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ,
    (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ))

theorem pentadiagHomotopy2D_def {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (K : PentadiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) :
    pentadiagHomotopy2D D β h₁ h₂ K φ lam t =
      ((1 - t) • (randomPentadiag2D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ,
        (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ)) := rfl

/-- Parameter-extended pentadiagonal homotopy map `\tilde{H}(\varphi, \lambda, t, \overline{K})`. -/
@[expose] noncomputable def extPentadiagHomotopy2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × PentadiagParam2D m n) :
    (Fin m × Fin n → ℝ) × ℝ :=
  pentadiagHomotopy2D D β h₁ h₂ z.2 z.1.1 z.1.2.1 z.1.2.2

@[simp, grind =]
theorem extPentadiagHomotopy2D_apply {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × PentadiagParam2D m n) :
    extPentadiagHomotopy2D D β h₁ h₂ z =
      pentadiagHomotopy2D D β h₁ h₂ z.2 z.1.1 z.1.2.1 z.1.2.2 := rfl

/-- Symbolic pentadiagonal matrix `\overline{A}(\overline{K})` over `MvPolynomial`. -/
@[expose] noncomputable def universalPentadiag2D (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n)
      (MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ) :=
  (universalBlockTridiag2D m n).map (MvPolynomial.rename Sum.inl) +
    Matrix.of fun p q ↦
      if p.2 = q.2 then
        if h1 : p.1.1 + 1 = q.1.1 then MvPolynomial.X (Sum.inr (⟨p.1.1, by omega⟩, p.2))
        else if h2 : q.1.1 + 1 = p.1.1 then MvPolynomial.X (Sum.inr (⟨q.1.1, by omega⟩, p.2))
        else 0
      else 0

theorem universalPentadiag2D_def (m n : ℕ) :
    universalPentadiag2D m n =
      (universalBlockTridiag2D m n).map (MvPolynomial.rename Sum.inl) +
        Matrix.of fun p q ↦
          if p.2 = q.2 then
            if h1 : p.1.1 + 1 = q.1.1 then MvPolynomial.X (Sum.inr (⟨p.1.1, by omega⟩, p.2))
            else if h2 : q.1.1 + 1 = p.1.1 then MvPolynomial.X (Sum.inr (⟨q.1.1, by omega⟩, p.2))
            else 0
          else 0 := rfl

@[simp, grind =]
theorem universalPentadiag2D_apply (m n : ℕ) (p q : Fin m × Fin n) :
    universalPentadiag2D m n p q =
      MvPolynomial.rename Sum.inl (universalBlockTridiag2D m n p q) +
        (if p.2 = q.2 then
          if h1 : p.1.1 + 1 = q.1.1 then MvPolynomial.X (Sum.inr (⟨p.1.1, by omega⟩, p.2))
          else if h2 : q.1.1 + 1 = p.1.1 then MvPolynomial.X (Sum.inr (⟨q.1.1, by omega⟩, p.2))
          else 0
        else 0) := rfl

/-- Discriminant polynomial `\overline{R}(\overline{K}) = discr(det(x I - (\overline{A} + D)))`
in `MvPolynomial`. -/
@[expose] noncomputable def pentadiagDiscriminantPoly2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ :=
  (universalPentadiag2D m n + D.map MvPolynomial.C).charpoly.discr

theorem pentadiagDiscriminantPoly2D_def {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    pentadiagDiscriminantPoly2D D =
      (universalPentadiag2D m n + D.map MvPolynomial.C).charpoly.discr := rfl

/-- Evaluating `pentadiagDiscriminantPoly2D D` at `(K₁, K₂)` yields
`(randomPentadiag2D (K₁, K₂) + D).charpoly.discr`. -/
theorem eval_pentadiagDiscriminantPoly2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (K : PentadiagParam2D m n) :
    MvPolynomial.eval (Sum.elim K.1 K.2) (pentadiagDiscriminantPoly2D D) =
      (randomPentadiag2D K + D).charpoly.discr := by
  have hmat : (universalPentadiag2D m n + D.map MvPolynomial.C).map
      (MvPolynomial.eval (Sum.elim K.1 K.2)) = randomPentadiag2D K + D := by
    ext p q
    simp only [Matrix.map_apply, Matrix.add_apply, universalPentadiag2D,
      universalBlockTridiag2D_apply, randomPentadiag2D_apply, randomBlockTridiag2D_apply,
      tridiagBlock1D_apply, Matrix.of_apply, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_rename]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hchar : ((universalPentadiag2D m n + D.map MvPolynomial.C).map
      (MvPolynomial.eval (Sum.elim K.1 K.2))).charpoly =
      (universalPentadiag2D m n + D.map MvPolynomial.C).charpoly.map
        (MvPolynomial.eval (Sum.elim K.1 K.2)) := by
    simp only [Matrix.charpoly, Matrix.charmatrix_map]
    exact (RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.eval (Sum.elim K.1 K.2))) _).symm
  rw [pentadiagDiscriminantPoly2D,
    ringHom_map_discr_of_monic (MvPolynomial.eval (Sum.elim K.1 K.2))
      (universalPentadiag2D m n + D.map MvPolynomial.C).charpoly_monic,
    ← hchar, hmat]

private lemma map_pentadiagDiscriminantPoly2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X
      (0 : Fin (m - 1) × Fin n → MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ)))
      (pentadiagDiscriminantPoly2D D) = charpolyDiscriminantPoly2D D := by
  let φ : MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ →+*
      MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ :=
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X
      (0 : Fin (m - 1) × Fin n → MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ))).toRingHom
  have hmat : (universalPentadiag2D m n + D.map MvPolynomial.C).map φ =
      universalBlockTridiag2D m n + D.map MvPolynomial.C := by
    ext p q
    have h1 : φ (MvPolynomial.rename Sum.inl (universalBlockTridiag2D m n p q)) =
        universalBlockTridiag2D m n p q := by
      simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
      change MvPolynomial.aeval MvPolynomial.X (universalBlockTridiag2D m n p q) = _
      exact MvPolynomial.aeval_X_left_apply _
    have h3 : φ (if p.2 = q.2 then
        if h1 : p.1.1 + 1 = q.1.1 then MvPolynomial.X (Sum.inr (⟨p.1.1, by omega⟩, p.2))
        else if h2 : q.1.1 + 1 = p.1.1 then MvPolynomial.X (Sum.inr (⟨q.1.1, by omega⟩, p.2))
        else 0 else 0) = 0 := by split_ifs <;> simp [φ]
    simp only [Matrix.map_apply, Matrix.add_apply, universalPentadiag2D, Matrix.of_apply,
      map_add, h1, h3, add_zero]; simp [φ]
  have hchar : ((universalPentadiag2D m n + D.map MvPolynomial.C).map φ).charpoly =
      (universalPentadiag2D m n + D.map MvPolynomial.C).charpoly.map φ := by
    simp only [Matrix.charpoly, Matrix.charmatrix_map]
    exact (RingHom.map_det (Polynomial.mapRingHom φ) _).symm
  change φ (pentadiagDiscriminantPoly2D D) = charpolyDiscriminantPoly2D D
  rw [pentadiagDiscriminantPoly2D, ringHom_map_discr_of_monic φ
    (universalPentadiag2D m n + D.map MvPolynomial.C).charpoly_monic, ← hchar, hmat]; rfl

/-- The pentadiagonal discriminant polynomial `pentadiagDiscriminantPoly2D D` is nonzero. -/
theorem pentadiagDiscriminantPoly2D_ne_zero {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    pentadiagDiscriminantPoly2D D ≠ 0 :=
  fun h0 ↦ charpolyDiscriminantPoly2D_ne_zero D
    (by rw [← map_pentadiagDiscriminantPoly2D D, h0, map_zero])

/-- Exceptional parameter set `\overline{U}₁` where `\overline{A}(\overline{K}) + D` fails to
have simple eigenvalues. -/
def multipleEigenvalueSetPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) : Set (PentadiagParam2D m n) :=
  {K | ¬ HasSimpleEigenvalues (randomPentadiag2D K + D)}

theorem mem_multipleEigenvalueSetPentadiag2D_iff {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (K : PentadiagParam2D m n) :
    K ∈ multipleEigenvalueSetPentadiag2D D ↔
      ¬ HasSimpleEigenvalues (randomPentadiag2D K + D) := Iff.rfl

/-- `multipleEigenvalueSetPentadiag2D D` coincides with the zero locus of
`pentadiagDiscriminantPoly2D D`. -/
theorem multipleEigenvalueSetPentadiag2D_eq_zeroLocus {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    multipleEigenvalueSetPentadiag2D D =
      {K : PentadiagParam2D m n |
        MvPolynomial.eval (Sum.elim K.1 K.2) (pentadiagDiscriminantPoly2D D) = 0} := by
  ext K
  simp only [multipleEigenvalueSetPentadiag2D, Set.mem_ofPred_eq,
    hasSimpleEigenvalues_iff_discr_ne_zero, not_not, eval_pentadiagDiscriminantPoly2D]

private noncomputable def pentadiagParamIso (m n : ℕ) :
    PentadiagParam2D m n ≃ᵢ
      (((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) → ℝ) where
  toFun K := Sum.elim K.1 K.2
  invFun f := (fun a ↦ f (Sum.inl a), fun b ↦ f (Sum.inr b))
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
  right_inv f := by ext x; cases x <;> rfl
  isometry_toFun K L := by
    rw [Prod.edist_eq, edist_pi_def, edist_pi_def, edist_pi_def]
    refine le_antisymm (Finset.sup_le fun x _ ↦ ?_)
      (sup_le (Finset.sup_le fun a _ ↦ ?_) (Finset.sup_le fun b _ ↦ ?_))
    · cases x <;> [exact le_sup_of_le_left (Finset.le_sup (f := fun b ↦ edist (K.1 b) (L.1 b))
        (Finset.mem_univ _));
        exact le_sup_of_le_right (Finset.le_sup (f := fun b ↦ edist (K.2 b) (L.2 b))
          (Finset.mem_univ _))]
    · exact Finset.le_sup (f := fun x ↦ edist (Sum.elim K.1 K.2 x) (Sum.elim L.1 L.2 x))
        (Finset.mem_univ (Sum.inl a))
    · exact Finset.le_sup (f := fun x ↦ edist (Sum.elim K.1 K.2 x) (Sum.elim L.1 L.2 x))
        (Finset.mem_univ (Sum.inr b))

private lemma image_multipleEigenvalueSetPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    pentadiagParamIso m n '' multipleEigenvalueSetPentadiag2D D =
      {f : ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) → ℝ |
        MvPolynomial.eval f (pentadiagDiscriminantPoly2D D) = 0} := by
  rw [multipleEigenvalueSetPentadiag2D_eq_zeroLocus]
  ext f
  exact ⟨by rintro ⟨K, hK, rfl⟩; exact hK, fun hf ↦
    ⟨(pentadiagParamIso m n).symm f, by
      dsimp only [Set.mem_ofPred_eq] at hf ⊢
      rwa [show Sum.elim ((pentadiagParamIso m n).symm f).1 ((pentadiagParamIso m n).symm f).2 = f
        from by ext x; cases x <;> rfl],
      (pentadiagParamIso m n).apply_symm_apply f⟩⟩

/-- **Lemma 3.16 (closedness)**: `multipleEigenvalueSetPentadiag2D D` is closed. -/
theorem isClosed_multipleEigenvalueSetPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    IsClosed (multipleEigenvalueSetPentadiag2D D) :=
  (pentadiagParamIso m n).toHomeomorph.isClosed_image.mp (by
    change IsClosed (pentadiagParamIso m n '' multipleEigenvalueSetPentadiag2D D)
    rw [image_multipleEigenvalueSetPentadiag2D]
    exact isClosed_mvPolynomial_zeroLocus (pentadiagDiscriminantPoly2D D))

/-- **Lemma 3.16 (Hausdorff codimension)**: `multipleEigenvalueSetPentadiag2D D` has Hausdorff
dimension at most `m * (2 * n - 1) + (m - 1) * n - 1`. -/
theorem dimH_multipleEigenvalueSetPentadiag2D_le {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    dimH (multipleEigenvalueSetPentadiag2D D) ≤
      ((m * (2 * n - 1) + (m - 1) * n - 1 : ℕ) : ℝ≥0∞) := by
  rw [← (pentadiagParamIso m n).dimH_image, image_multipleEigenvalueSetPentadiag2D]
  simpa using dimH_mvPolynomial_zeroLocus_le (pentadiagDiscriminantPoly2D D)
    (pentadiagDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.16 (empty interior)**: `multipleEigenvalueSetPentadiag2D D` has empty interior. -/
theorem interior_multipleEigenvalueSetPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    interior (multipleEigenvalueSetPentadiag2D D) = ∅ := by
  rw [← Set.image_eq_empty (f := (pentadiagParamIso m n).toHomeomorph),
    (pentadiagParamIso m n).toHomeomorph.image_interior]
  change interior (pentadiagParamIso m n '' multipleEigenvalueSetPentadiag2D D) = ∅
  rw [image_multipleEigenvalueSetPentadiag2D]
  exact interior_mvPolynomial_zeroLocus (pentadiagDiscriminantPoly2D D)
    (pentadiagDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.16 (dense complement)**: pentadiagonal parameters with simple eigenvalues are dense
in `PentadiagParam2D m n`. -/
theorem dense_compl_multipleEigenvalueSetPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    Dense (multipleEigenvalueSetPentadiag2D D)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (interior_multipleEigenvalueSetPentadiag2D D)

/-- **Lemma 3.16 (nowhere dense)**: `multipleEigenvalueSetPentadiag2D D` is nowhere dense. -/
theorem isNowhereDense_multipleEigenvalueSetPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    IsNowhereDense (multipleEigenvalueSetPentadiag2D D) := by
  rw [IsNowhereDense, (isClosed_multipleEigenvalueSetPentadiag2D D).closure_eq]
  exact interior_multipleEigenvalueSetPentadiag2D D

/-- For `2 ≤ m * n`, `pentadiagDiscriminantPoly2D D` is not a unit. -/
theorem not_isUnit_pentadiagDiscriminantPoly2D {m n : ℕ} (hmn : 2 ≤ m * n)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ¬ IsUnit (pentadiagDiscriminantPoly2D D) :=
  fun hunit ↦ not_isUnit_charpolyDiscriminantPoly2D hmn D
    (map_pentadiagDiscriminantPoly2D D ▸ hunit.map
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X
        (0 : Fin (m - 1) × Fin n → MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ))).toRingHom)

/-- **Lemma 3.16 (algebraic codimension bound)**: quotienting by `pentadiagDiscriminantPoly2D D`
decreases Krull dimension by at least `1`. -/
theorem ringKrullDim_quotient_pentadiagDiscriminantPoly2D_add_one_le {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ringKrullDim (MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ ⧸
        Ideal.span {pentadiagDiscriminantPoly2D D}) + 1 ≤
      ringKrullDim (MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ) :=
  ringKrullDim_quotient_mvPolynomial_add_one_le (pentadiagDiscriminantPoly2D D)
    (pentadiagDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.16 (exact algebraic codimension 1)**: for `2 ≤ m * n`, the pentadiagonal
discriminant hypersurface quotient has Krull codimension `1`. -/
theorem ringKrullDim_quotient_pentadiagDiscriminantPoly2D_add_one_eq {m n : ℕ}
    (hmn : 2 ≤ m * n) (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ringKrullDim (MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ ⧸
        Ideal.span {pentadiagDiscriminantPoly2D D}) + 1 =
      ringKrullDim (MvPolynomial ((Fin m × Fin (2 * n - 1)) ⊕ (Fin (m - 1) × Fin n)) ℝ) :=
  ringKrullDim_quotient_mvPolynomial_add_one_eq (pentadiagDiscriminantPoly2D D)
    (pentadiagDiscriminantPoly2D_ne_zero D) (not_isUnit_pentadiagDiscriminantPoly2D hmn D)

private lemma eval_eval_sumRingEquiv {ι₁ ι₂ : Type*} (P : MvPolynomial (ι₁ ⊕ ι₂) ℝ)
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    MvPolynomial.eval x₁ (MvPolynomial.map (MvPolynomial.eval x₂)
      (MvPolynomial.sumRingEquiv ℝ ι₁ ι₂ P)) = MvPolynomial.eval (Sum.elim x₁ x₂) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
    cases i with
    | inl i₁ => simp [MvPolynomial.sumRingEquiv_X_inl, hP]
    | inr i₂ => simp [MvPolynomial.sumRingEquiv_X_inr, hP]

/-- **Lemma 3.16**: The eigenvalues of `\overline{A}(\overline{K}) + D` are simple for
Lebesgue-almost every `\overline{K} : PentadiagParam2D m n`. -/
theorem ae_simpleEigenvalues_randomPentadiag2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    volume {K : PentadiagParam2D m n | ¬ HasSimpleEigenvalues (randomPentadiag2D K + D)} = 0 := by
  have hpoly_ne := pentadiagDiscriminantPoly2D_ne_zero D
  let Q := MvPolynomial.sumRingEquiv ℝ (Fin m × Fin (2 * n - 1)) (Fin (m - 1) × Fin n)
    (pentadiagDiscriminantPoly2D D)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    exact hpoly_ne ((MvPolynomial.sumRingEquiv ℝ _ _).injective (by rw [map_zero]; exact hQ0))
  obtain ⟨mon, hmon⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
  have hcoeff_ne : Q.coeff mon ≠ 0 := MvPolynomial.mem_support_iff.mp hmon
  let T : Set (PentadiagParam2D m n) := multipleEigenvalueSetPentadiag2D D
  have hT_meas : MeasurableSet T := (isClosed_multipleEigenvalueSetPentadiag2D D).measurableSet
  have hae : (fun K₂ : Fin (m - 1) × Fin n → ℝ ↦
      volume ((fun K₁ : TridiagParam2D m n ↦ (K₁, K₂)) ⁻¹' T)) =ᵐ[volume] 0 := by
    filter_upwards [compl_mem_ae_iff.2
      (MvPolynomial.volume_setOfPred_eval_eq_zero (Q.coeff mon) hcoeff_ne)] with K₂ hK₂
    have hmap_ne : MvPolynomial.map (MvPolynomial.eval K₂) Q ≠ 0 := by
      intro hmap0
      have hc0 := congrArg (fun P ↦ P.coeff mon) hmap0
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc0
      exact hK₂ hc0
    have hslice : ((fun K₁ : TridiagParam2D m n ↦ (K₁, K₂)) ⁻¹' T) =
        {K₁ : TridiagParam2D m n |
          MvPolynomial.eval K₁ (MvPolynomial.map (MvPolynomial.eval K₂) Q) = 0} := by
      ext K₁
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Q,
        multipleEigenvalueSetPentadiag2D_eq_zeroLocus, eval_eval_sumRingEquiv]
    rw [hslice]
    exact MvPolynomial.volume_setOfPred_eval_eq_zero _ hmap_ne
  change (volume.prod volume) T = 0
  rw [MeasureTheory.Measure.prod_apply_symm hT_meas, lintegral_congr_ae hae]; simp

/-- Parameter domain `ℝ^(3mn - m - n) \ \overline{U}₂` of pentadiagonal parameter pairs
whose off-diagonal entries `a_{j, j+1}^{(i)}` and `b_j^{(i)}` are all nonpositive. -/
def nonposOffDiagPentadiagParam2D (m n : ℕ) : Set (PentadiagParam2D m n) :=
  {K | K.1 ∈ nonposOffDiagParam2D m n ∧ ∀ (i : Fin (m - 1)) (j : Fin n), K.2 (i, j) ≤ 0}

theorem mem_nonposOffDiagPentadiagParam2D_iff {m n : ℕ} (K : PentadiagParam2D m n) :
    K ∈ nonposOffDiagPentadiagParam2D m n ↔
      K.1 ∈ nonposOffDiagParam2D m n ∧ ∀ (i : Fin (m - 1)) (j : Fin n), K.2 (i, j) ≤ 0 := Iff.rfl

/-- Open interior of `nonposOffDiagPentadiagParam2D m n` where all off-diagonal pentadiagonal
entries are strictly negative. -/
def negOffDiagPentadiagParam2D (m n : ℕ) : Set (PentadiagParam2D m n) :=
  {K | K.1 ∈ negOffDiagParam2D m n ∧ ∀ (i : Fin (m - 1)) (j : Fin n), K.2 (i, j) < 0}

theorem mem_negOffDiagPentadiagParam2D_iff {m n : ℕ} (K : PentadiagParam2D m n) :
    K ∈ negOffDiagPentadiagParam2D m n ↔
      K.1 ∈ negOffDiagParam2D m n ∧ ∀ (i : Fin (m - 1)) (j : Fin n), K.2 (i, j) < 0 := Iff.rfl

theorem nonempty_negOffDiagPentadiagParam2D (m n : ℕ) : (negOffDiagPentadiagParam2D m n).Nonempty :=
  ⟨(fun _ ↦ -1, fun _ ↦ -1), fun _ _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

theorem negOffDiagPentadiagParam2D_subset_nonposOffDiagPentadiagParam2D (m n : ℕ) :
    negOffDiagPentadiagParam2D m n ⊆ nonposOffDiagPentadiagParam2D m n :=
  fun _ hK ↦ ⟨negOffDiagParam2D_subset_nonposOffDiagParam2D m n hK.1, fun i j ↦ (hK.2 i j).le⟩

theorem isOpen_negOffDiagPentadiagParam2D (m n : ℕ) : IsOpen (negOffDiagPentadiagParam2D m n) := by
  have heq : negOffDiagPentadiagParam2D m n =
      (Prod.fst ⁻¹' negOffDiagParam2D m n) ∩
        ⋂ (p : Fin (m - 1) × Fin n), {K : PentadiagParam2D m n | K.2 p < 0} := by
    ext K; simp [negOffDiagPentadiagParam2D, Prod.forall]
  rw [heq]
  exact ((isOpen_negOffDiagParam2D m n).preimage continuous_fst).inter (isOpen_iInter_of_finite
    fun p ↦ isOpen_lt ((continuous_apply p).comp continuous_snd) continuous_const)

theorem volume_nonposOffDiagPentadiagParam2D_diff_negOffDiag (m n : ℕ) :
    volume (nonposOffDiagPentadiagParam2D m n \ negOffDiagPentadiagParam2D m n) = 0 := by
  have hsub : nonposOffDiagPentadiagParam2D m n \ negOffDiagPentadiagParam2D m n ⊆
      ((nonposOffDiagParam2D m n \ negOffDiagParam2D m n) ×ˢ Set.univ) ∪
        ⋃ (p : Fin (m - 1) × Fin n),
          Set.univ ×ˢ {K₂ | MvPolynomial.eval K₂ (MvPolynomial.X p) = 0} := by
    rintro ⟨K₁, K₂⟩ ⟨⟨h1, h2⟩, hnot⟩
    by_cases hK1 : K₁ ∈ negOffDiagParam2D m n
    · right; have hnot2 : ¬ ∀ (i : Fin (m - 1)) (j : Fin n), K₂ (i, j) < 0 := fun h ↦ hnot ⟨hK1, h⟩
      push Not at hnot2; obtain ⟨i, j, hij⟩ := hnot2
      exact mem_iUnion.mpr ⟨(i, j), trivial, by simpa using le_antisymm (h2 i j) hij⟩
    · exact Or.inl ⟨⟨h1, hK1⟩, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun p ↦ ?_))
  · change (volume.prod volume) _ = 0
    rw [MeasureTheory.Measure.prod_prod,
      volume_nonposOffDiagParam2D_diff_negOffDiagParam2D m n, zero_mul]
  · change (volume.prod volume) _ = 0
    rw [MeasureTheory.Measure.prod_prod,
      MvPolynomial.volume_setOfPred_eval_eq_zero (MvPolynomial.X p) (MvPolynomial.X_ne_zero p),
      mul_zero]

private def randomPentadiag2DLin (m n : ℕ) :
    PentadiagParam2D m n →ₗ[ℝ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ where
  toFun := randomPentadiag2D
  map_add' K₁ K₂ := by
    ext p q
    simp only [randomPentadiag2D_apply, randomBlockTridiag2D_apply, tridiagBlock1D_apply,
      Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c K := by
    ext p q
    simp only [randomPentadiag2D_apply, randomBlockTridiag2D_apply, tridiagBlock1D_apply,
      Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

private lemma pentadiagOp2D_stencilOpHyp {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) (β : ℝ) {K : PentadiagParam2D m n}
    (hK : K ∈ nonposOffDiagPentadiagParam2D m n) (lam : ℝ) {t : ℝ} (ht : t < 1)
    (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomPentadiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0) :
    IsStencilOp ((1 - t) • randomPentadiag2D K + stiffness2D h₁ h₂ v -
      lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) φ where
  adj_neg p q hadj := by
    have ht1 : 0 < 1 - t := sub_pos.mpr ht
    have hpq : p ≠ q := fun h ↦ by subst h; rw [gridAdj_iff] at hadj; omega
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hpq,
      smul_eq_mul, mul_zero, sub_zero, randomPentadiag2D_apply]
    rcases (gridAdj_iff_cases p q).mp hadj with ⟨hq2, hR | hL⟩ | ⟨hq1, _⟩
    · have htrid : randomBlockTridiag2D K.1 p q = 0 := by
        simp [randomBlockTridiag2D_apply, show p.1 ≠ q.1 by omega]
      have hstiff : stiffness2D h₁ h₂ v p q < 0 := by
        simpa only [show (q.1, p.2) = q from Prod.ext rfl hq2] using
          stiffness2D_adj_fst_neg hh₁ h₂ v p.1 q.1 p.2 (Or.inl hR)
      rw [htrid, zero_add, ite_eq_left_iff.mpr (fun h ↦ (h hq2).elim)]
      simp only [hR, ↓reduceDIte]
      have := mul_nonpos_of_nonneg_of_nonpos ht1.le (hK.2 ⟨p.1.1, by omega⟩ p.2); linarith
    · have htrid : randomBlockTridiag2D K.1 p q = 0 := by
        simp [randomBlockTridiag2D_apply, show p.1 ≠ q.1 by omega]
      have hstiff : stiffness2D h₁ h₂ v p q < 0 := by
        simpa only [show (q.1, p.2) = q from Prod.ext rfl hq2] using
          stiffness2D_adj_fst_neg hh₁ h₂ v p.1 q.1 p.2 (Or.inr hL)
      rw [htrid, zero_add, ite_eq_left_iff.mpr (fun h ↦ (h hq2).elim)]
      simp only [show ¬ p.1.1 + 1 = q.1.1 by omega, hL, ↓reduceDIte]
      have := mul_nonpos_of_nonneg_of_nonpos ht1.le (hK.2 ⟨q.1.1, by omega⟩ p.2); linarith
    · have hop := homotopyOp2D_stiffness2D_adj_neg hh₁ hh₂ v hK.1 lam ht p q hadj
      simp only [homotopyOp2D_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_zero] at hop
      rw [ite_eq_right_iff.mpr (fun h ↦ ((show p.2 ≠ q.2 from
        fun h2 ↦ by have := congrArg Fin.val h2; omega) h).elim), add_zero]; exact hop
  not_adj_zero p q hpq hnadj := by
    have hop := homotopyOp2D_stiffness2D_of_not_adj h₁ h₂ v K.1 lam t p q hpq hnadj
    simp only [homotopyOp2D_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_zero] at hop
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hpq,
      smul_eq_mul, mul_zero, sub_zero, randomPentadiag2D_apply]
    by_cases hp2 : p.2 = q.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim),
        dite_eq_right_iff.mpr
          (fun h ↦ (hnadj ((gridAdj_iff_cases p q).mpr (Or.inl ⟨hp2, Or.inl h⟩))).elim),
        dite_eq_right_iff.mpr
          (fun h ↦ (hnadj ((gridAdj_iff_cases p q).mpr (Or.inl ⟨hp2, Or.inr h⟩))).elim),
        add_zero]; exact hop
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim), add_zero]; exact hop
  mulVec_zero_at_zero p hφ := by
    have hp := congrFun hsol p
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecCube_apply, hφ,
      Pi.zero_apply] at hp ⊢
    linear_combination hp

/-- **Section 3.2.2 (regularity of `extPentadiagHomotopy2D` on `t < 1`)**: for `6 ≤ n ≤ m`,
`h₁ ≠ 0`, `h₂ ≠ 0`, and `K ∈ nonposOffDiagPentadiagParam2D m n`, `0` is a regular value of
`extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂` on `t < 1`. -/
theorem isRegularValue_extPentadiagHomotopy2D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (β : ℝ) (v : Fin m × Fin n → ℝ)
    {φ : Fin m × Fin n → ℝ} {lam t : ℝ} {K : PentadiagParam2D m n}
    (hK : K ∈ nonposOffDiagPentadiagParam2D m n) (ht : t < 1)
    (hz : extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ ((φ, lam, t), K) = 0) :
    Surjective (fderiv ℝ
      (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × PentadiagParam2D m n ↦
        extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z) ((φ, lam, t), K)) := by
  rw [extPentadiagHomotopy2D_apply, pentadiagHomotopy2D_def, Prod.mk_eq_zero] at hz
  exact isRegularValue_linPerturbHomotopy2D hn6 hnm (randomPentadiag2DLin m n) (fun dK ↦ (dK, 0))
    randomPentadiag2D_inl_mulVec hh₁ hh₂ β v ht hz.1 hz.2
    (pentadiagOp2D_stencilOpHyp hh₁ hh₂ v β hK lam ht φ hz.1)

/-- **Section 3.2.2 (almost-sure 0-regularity for random pentadiagonal homotopy)**: for
`6 ≤ n ≤ m`, `0 < h₁`, `0 < h₂`, `β : ℝ`, and `v : Fin m × Fin n → ℝ`, for almost every
`\overline{K} ∈ nonposOffDiagPentadiagParam2D m n` such that `\overline{A}(\overline{K}) + D`
has simple eigenvalues, `0` is a regular value of `pentadiagHomotopy2D` on `t ∈ [0, 1)`. -/
theorem ae_isRegularValue_pentadiagHomotopy2D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (β : ℝ) (v : Fin m × Fin n → ℝ) :
    volume {K ∈ nonposOffDiagPentadiagParam2D m n \
      {K | ¬ HasSimpleEigenvalues (randomPentadiag2D K + stiffness2D h₁ h₂ v)} |
      ¬ ∀ (φ : Fin m × Fin n → ℝ) (lam t : ℝ), t ∈ Set.Ico 0 1 →
        pentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ K φ lam t = 0 →
        Surjective (fderiv ℝ (fun z : (Fin m × Fin n → ℝ) × ℝ × ℝ ↦
          pentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ K z.1 z.2.1 z.2.2)
          (φ, lam, t))} = 0 := by
  let D := stiffness2D h₁ h₂ v
  let multSet : Set (PentadiagParam2D m n) := multipleEigenvalueSetPentadiag2D D
  have hmult_closed : IsClosed multSet := isClosed_multipleEigenvalueSetPentadiag2D D
  let M : Set ((Fin m × Fin n → ℝ) × ℝ × ℝ) := {z | z.2.2 < 1}
  let P : Set (PentadiagParam2D m n) := negOffDiagPentadiagParam2D m n \ multSet
  have : (volume : Measure (PentadiagParam2D m n)).IsAddLeftInvariant :=
    ⟨fun c ↦ by
      have h1 := Measure.map_prod_map (volume : Measure (TridiagParam2D m n))
        (volume : Measure (Fin (m - 1) × Fin n → ℝ))
        (measurable_const_add c.1) (measurable_const_add c.2)
      rw [map_add_left_eq_self, map_add_left_eq_self] at h1; exact h1.symm⟩
  have : (volume : Measure (PentadiagParam2D m n)).IsAddHaarMeasure := ⟨⟩
  have hSard := parametrized_sard_addHaar
    (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    ((isOpen_negOffDiagPentadiagParam2D m n).sdiff hmult_closed)
    (f := fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × PentadiagParam2D m n ↦
      extPentadiagHomotopy2D D β h₁ h₂ z)
    (k := (⊤ : ℕ∞ω)) le_top
    (contDiff_linPerturbHomotopy2D (randomPentadiag2DLin m n) D β h₁ h₂).contDiffOn
    (y := 0) (fun z hz h0 ↦ isRegularValue_extPentadiagHomotopy2D hn6 hnm hh₁.ne' hh₂.ne' β v
      (negOffDiagPentadiagParam2D_subset_nonposOffDiagPentadiagParam2D m n hz.2.1) hz.1 h0)
    (volume : Measure ((Fin m × Fin (2 * n - 1) → ℝ) × (Fin (m - 1) × Fin n → ℝ)))
  have hcomb : volume (({K ∈ P | ¬ ∀ x ∈ M,
      extPentadiagHomotopy2D D β h₁ h₂ (x, K) = 0 →
      Surjective (fderiv ℝ (fun x' ↦ extPentadiagHomotopy2D D β h₁ h₂ (x', K)) x)}) ∪
      (nonposOffDiagPentadiagParam2D m n \ negOffDiagPentadiagParam2D m n)) = 0 :=
    measure_union_null hSard (volume_nonposOffDiagPentadiagParam2D_diff_negOffDiag m n)
  refine measure_mono_null (fun K ⟨⟨hK_nonpos, hK_mult⟩, hnot⟩ ↦ ?_) hcomb
  by_cases hK_neg : K ∈ negOffDiagPentadiagParam2D m n
  · exact Or.inl ⟨⟨hK_neg, hK_mult⟩, fun hall ↦ hnot fun φ lam t ht h0 ↦ hall (φ, lam, t) ht.2 h0⟩
  · exact Or.inr ⟨hK_nonpos, hK_neg⟩

/-- **Section 3.2.2 (a priori bounds and path boundedness for pentadiagonal homotopy)**:
the zero set of `pentadiagHomotopy2D D β h₁ h₂ K` on `t ∈ [0, 1)` is bounded. -/
theorem pentadiagHomotopy2D_zeroSet_bounded {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (β : ℝ) (K : PentadiagParam2D m n) :
    Bornology.IsBounded
      {z : (Fin m × Fin n → ℝ) × ℝ × ℝ |
        z.2.2 ∈ Set.Ico 0 1 ∧ pentadiagHomotopy2D D β h₁ h₂ K z.1 z.2.1 z.2.2 = 0} :=
  general_homotopy2D_zeroSet_bounded hh₁ hh₂ (randomPentadiag2D K) D β

/-- Literal positive orthant `(ℝ⁺)^(3mn - m - n)` written for `\overline{U}₂` in
`arXiv:2101.09043v1`. -/
def literalPosOrthantPentadiagParam2D (m n : ℕ) : Set (PentadiagParam2D m n) :=
  {K | (∀ p, 0 < K.1 p) ∧ (∀ q, 0 < K.2 q)}

theorem mem_literalPosOrthantPentadiagParam2D_iff {m n : ℕ} (K : PentadiagParam2D m n) :
    K ∈ literalPosOrthantPentadiagParam2D m n ↔ (∀ p, 0 < K.1 p) ∧ (∀ q, 0 < K.2 q) :=
  Iff.rfl

/-- Sharp mesh-independent characterization of `nonposOffDiagPentadiagParam2D m n`: `\overline{K}`
has nonpositive tridiagonal and block-off-diagonal entries if and only if for all nonzero mesh
sizes `h₁, h₂ ≠ 0`, potentials `v`, shifts `lam`, and `t ∈ [0, 1)`, every 4-neighbor entry of
`(1 - t) • randomPentadiag2D \overline{K} + stiffness2D h₁ h₂ v - lam • 1` is strictly negative. -/
theorem mem_nonposOffDiagPentadiagParam2D_iff_forall_mesh_adj_neg {m n : ℕ}
    (K : PentadiagParam2D m n) :
    K ∈ nonposOffDiagPentadiagParam2D m n ↔
      ∀ (h₁ h₂ : ℝ), h₁ ≠ 0 → h₂ ≠ 0 → ∀ (v : Fin m × Fin n → ℝ) (lam t : ℝ),
        t ∈ Set.Ico 0 1 → ∀ p q : Fin m × Fin n, GridAdj p q →
          ((1 - t) • randomPentadiag2D K + stiffness2D h₁ h₂ v -
            lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) p q < 0 := by
  refine ⟨fun hK h₁ h₂ hh₁ hh₂ v lam t ht p q hadj ↦
    (pentadiagOp2D_stencilOpHyp hh₁ hh₂ v 0 hK lam ht.2 0
      (by simp [vecCube_def])).adj_neg p q hadj, fun hall ↦ ⟨?_, fun i j ↦ ?_⟩⟩
  · rw [mem_nonposOffDiagParam2D_iff_forall_mesh_adj_neg]
    intro h₁ h₂ hh₁ hh₂ v lam t ht p q hadj
    rcases (gridAdj_iff_cases p q).mp hadj with ⟨hq2, hp1⟩ | ⟨hp1, hp2⟩
    · have heq : q = (q.1, p.2) := Prod.ext rfl hq2.symm
      rw [heq, homotopyOp2D_stiffness2D_horiz_adj h₁ h₂ v K.1 lam t p.1 q.1 p.2 hp1, neg_div]
      exact neg_lt_zero.mpr (by positivity)
    · have hlt := hall h₁ h₂ hh₁ hh₂ v lam t ht p q hadj
      have hpq : p ≠ q := fun h ↦ by subst h; rw [gridAdj_iff] at hadj; omega
      have hp2_ne : p.2 ≠ q.2 := fun h ↦ by rcases hp2 with h1 | h1 <;>
        (have := congrArg Fin.val h; omega)
      simpa only [homotopyOp2D_def, randomPentadiag2D_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, hp2_ne, ↓reduceIte, add_zero] using hlt
  · by_contra hpos
    push Not at hpos
    have h2K : 0 < 2 * K.2 (i, j) := by linarith
    let h₁ : ℝ := 1 / Real.sqrt (2 * K.2 (i, j))
    have hh₁_ne : h₁ ≠ 0 := (one_div_pos.mpr (Real.sqrt_pos.mpr h2K)).ne'
    let p : Fin m × Fin n := (⟨i.1, by omega⟩, j)
    let q : Fin m × Fin n := (⟨i.1 + 1, by omega⟩, j)
    have hadj : GridAdj p q := (gridAdj_iff_cases p q).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hlt := hall h₁ 1 hh₁_ne one_ne_zero 0 0 0 ⟨le_rfl, zero_lt_one⟩ p q hadj
    have hpq : p ≠ q := fun h ↦ by simp [p, q, Fin.ext_iff] at h
    have hp1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h rfl)
    have hstiff : stiffness2D h₁ 1 0 p q = -1 / (2 * h₁ ^ 2) := by
      have hop := homotopyOp2D_stiffness2D_horiz_adj h₁ 1 0 0 0 1 p.1 q.1 j (Or.inl rfl)
      simpa [p, q, homotopyOp2D_def, hpq] using hop
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, zero_smul,
      Matrix.zero_apply, sub_zero, randomPentadiag2D_apply, randomBlockTridiag2D_apply, hp1,
      ↓reduceIte, zero_add, hstiff, sub_zero, one_mul, smul_eq_mul, p, q] at hlt
    simp only [↓reduceDIte] at hlt
    have hsq : h₁ ^ 2 = 1 / (2 * K.2 (i, j)) := by
      dsimp [h₁]; rw [div_pow, one_pow, Real.sq_sqrt h2K.le]
    rw [hsq] at hlt
    have heq : K.2 (i, j) + -1 / (2 * (1 / (2 * K.2 (i, j)))) = 0 := by
      field_simp [hpos.ne']; ring
    linarith

/-- For all `1 ≤ m`, `2 ≤ n`, and `h₁, h₂ ≠ 0`, there exists
`\overline{K} ∉ {\overline{K} | ¬ HasSimpleEigenvalues (randomPentadiag2D \overline{K} + D)} ∪
literalPosOrthantPentadiagParam2D m n` (`D = stiffness2D h₁ h₂ v`) for which the vertical-neighbor
entry `((1 - 0) • randomPentadiag2D \overline{K} + D) ((0, 0), (0, 1))` is strictly positive. -/
theorem exists_pos_adj_entry_compl_literalPosOrthantPentadiagParam2D {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) :
    ∃ K : PentadiagParam2D m n,
      K ∉ {K' | ¬ HasSimpleEigenvalues (randomPentadiag2D K' + stiffness2D h₁ h₂ v)} ∪
        literalPosOrthantPentadiagParam2D m n ∧
      0 < ((1 - (0 : ℝ)) • randomPentadiag2D K + stiffness2D h₁ h₂ v)
        (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  obtain ⟨K₁, hK₁_not, hpos⟩ :=
    exists_pos_adj_entry_compl_literalPosOrthantParam2D hm hn hh₁ hh₂ v
  refine ⟨(K₁, 0), fun hmem ↦ ?_, ?_⟩
  · rcases hmem with hm1 | hm2
    · apply hK₁_not; left
      have hmat : randomPentadiag2D (K₁, 0) = randomBlockTridiag2D K₁ := by
        ext p q; simp only [randomPentadiag2D_apply, Pi.zero_apply]; split_ifs <;> ring
      change ¬ HasSimpleEigenvalues (randomBlockTridiag2D K₁ + stiffness2D h₁ h₂ v)
      rwa [← hmat]
    · exact hK₁_not (Or.inr hm2.1)
  · have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simpa only [Matrix.add_apply, Matrix.smul_apply, randomPentadiag2D_apply, h01, ↓reduceIte,
      add_zero] using hpos

/-- For all `6 ≤ n ≤ m`, `0 < h₁`, `0 < h₂`, `β : ℝ`, and `v : Fin m × Fin n → ℝ`, there exists
`\overline{K}` outside the multiple-eigenvalue locus and outside
`literalPosOrthantPentadiagParam2D m n` and a zero `(φ, lam, t)` with `t ∈ [0, 1)` at which
`fderiv ℝ extPentadiagHomotopy2D` is not surjective. -/
theorem exists_not_surjective_fderiv_extPentadiagHomotopy2D_compl_literalPosOrthant {m n : ℕ}
    (hn6 : 6 ≤ n) (hnm : n ≤ m) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (β : ℝ)
    (v : Fin m × Fin n → ℝ) :
    ∃ (K : PentadiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam t : ℝ),
      K ∉ {K' | ¬ HasSimpleEigenvalues (randomPentadiag2D K' + stiffness2D h₁ h₂ v)} ∪
        literalPosOrthantPentadiagParam2D m n ∧
      t ∈ Set.Ico 0 1 ∧
      extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ ((φ, lam, t), K) = 0 ∧
      ¬ Surjective (fderiv ℝ
        (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × PentadiagParam2D m n ↦
          extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z)
        ((φ, lam, t), K)) := by
  obtain ⟨K₁, φ, t, hK₁_mult, hK₁_5, ht, hhom, hφ01, hrow0, _⟩ :=
    exists_cex_col0_dependent_tridiagParam2D hn6 hnm hh₁ hh₂ β v
  have hmat0 : randomPentadiag2D (K₁, (0 : Fin (m - 1) × Fin n → ℝ)) = randomBlockTridiag2D K₁ := by
    ext p q; simp only [randomPentadiag2D_apply, Pi.zero_apply]; split_ifs <;> ring
  refine ⟨(K₁, 0), φ, 0, t, fun hmem ↦ ?_, ht, ?_, ?_⟩
  · rcases hmem with hm1 | hm2
    · exact hK₁_mult (by
        change ¬ HasSimpleEigenvalues (randomBlockTridiag2D K₁ + stiffness2D h₁ h₂ v)
        rwa [← hmat0])
    · exact (lt_irrefl (0 : ℝ)) ((hm2.1 _).trans hK₁_5)
  · rw [extPentadiagHomotopy2D_apply, pentadiagHomotopy2D_def, hmat0]
    simpa only [extHomotopy2D_def, homotopy2D_def] using hhom
  · refine not_surjective_fderiv_linPerturbHomotopy2D_of_col0_sum_zero (by omega) (by omega)
      (randomPentadiag2DLin m n) (stiffness2D h₁ h₂ v) β h₁ h₂ φ 0 t (K₁, 0)
      (fun i ↦ hφ01 i ⟨0, by omega⟩ (Nat.zero_le _)) (fun K' i ↦ ?_) (fun q ↦ ?_)
    · change (randomPentadiag2D K' *ᵥ φ) (i, ⟨0, by omega⟩) = 0
      simp only [mulVec, dotProduct, randomPentadiag2D_apply]
      refine Finset.sum_eq_zero fun ⟨k, ℓ⟩ _ ↦ ?_
      by_cases hℓ : ℓ.1 ≤ 1
      · rw [hφ01 k ℓ hℓ, mul_zero]
      · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ℓ :=
          fun h ↦ hℓ (by have := congrArg Fin.val h; dsimp at this; omega)
        have htrid0 : randomBlockTridiag2D K'.1 (i, ⟨0, by omega⟩) (k, ℓ) = 0 := by
          simp only [randomBlockTridiag2D_apply]
          split_ifs with hik
          · exact tridiagBlock1D_of_ne _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          · rfl
        simp only [htrid0, hne0, ↓reduceIte, add_zero, zero_mul]
    · change ∑ i : Fin m, ((1 - t) • randomPentadiag2D (K₁, 0) + stiffness2D h₁ h₂ v -
        (0 : ℝ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)) (i, ⟨0, by omega⟩) q = 0
      rw [hmat0]; exact hrow0 q

/-- Disproof of universal `0`-regularity of `extPentadiagHomotopy2D` on `t ∈ [0, 1)` over the
literal positive-orthant complement `ℝ^(3mn - m - n) \ (\overline{U}₁ ∪ (ℝ⁺)^(3mn - m - n))` of
`arXiv:2101.09043v1`. -/
theorem not_forall_isRegularValue_extPentadiagHomotopy2D_compl_literalPosOrthant :
    ¬ ∀ (m n : ℕ), 6 ≤ n → n ≤ m → ∀ (h₁ h₂ β : ℝ), 0 < h₁ → 0 < h₂ → 0 < β →
      ∀ (v : Fin m × Fin n → ℝ), (∀ p, 0 ≤ v p) →
      ∀ (K : PentadiagParam2D m n),
        K ∉ {K' | ¬ HasSimpleEigenvalues (randomPentadiag2D K' + stiffness2D h₁ h₂ v)} ∪
          literalPosOrthantPentadiagParam2D m n →
      ∀ (φ : Fin m × Fin n → ℝ) (lam t : ℝ), t ∈ Set.Ico 0 1 →
        extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ ((φ, lam, t), K) = 0 →
        Surjective (fderiv ℝ
          (fun z : ((Fin m × Fin n → ℝ) × ℝ × ℝ) × PentadiagParam2D m n ↦
            extPentadiagHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ z)
          ((φ, lam, t), K)) := by
  intro hall
  obtain ⟨K, φ, lam, t, hK, ht, hz, hnsurj⟩ :=
    exists_not_surjective_fderiv_extPentadiagHomotopy2D_compl_literalPosOrthant
      le_rfl le_rfl zero_lt_one zero_lt_one 1 0
  exact hnsurj (hall 6 6 le_rfl le_rfl 1 1 1 zero_lt_one zero_lt_one zero_lt_one 0
    (fun _ ↦ le_rfl) K hK φ lam t ht hz)

end Pentadiagonal322
end Papers.arxiv_2101_09043
