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

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2103_17029.DoubleUnitary
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.Real.ExtremaDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# DUM Aggregation Predicates, Functionals & Matrix Identities (`arXiv:2103.17029` §4, App. A)

Formalization of Definition 4.1 (`Eq. (4.2)`), `Eq. (4.3)`, `Eq. (4.8)`–`Eq. (4.11)`,
unitary skew-deviation identities (`Eq. (A.6)`), Frobenius Euclidean bridges, and right-hand
derivative / norm inequalities shared across the homogeneous and heterogeneous DUM estimates in
Ha–Kim–Park (*Existence and emergent dynamics of quadratically separable states to the Lohe tensor
model*, `arXiv:2103.17029`, Sections 4.1–4.2 and Appendices A–B).

## Main declarations

- **Predicates & functionals (`Def 4.1`, `Eq. (4.3)`, `Eq. (4.8)`–`Eq. (4.11)`)**:
  `ExhibitsCompleteAggregation`, `TendsToPhaseLockedState`, `dmRel`, `dmSkewMat`, `dmInner`,
  `dmDiam`, `dmSkew`, `dmTotalAgg`, `dmDiff`, `dmSkewDiff`, `dmRelAgg`, `dmFreqDiam`.
- **Algebraic identities & bounds (`Eq. (A.6)`, `Eq. (4.10)`)**:
  `norm_dmSkewMat_eq_norm_sub`, `norm_sq_dmSkewMat_eq`, `dmSkewMat_conjTranspose`,
  `dmSkewMat_add_conjTranspose`, `trace_dmSkewMat`, `norm_dmSkewMat_le_two_sqrt_card`,
  `dmDiam_le_two_sqrt_card`, `dmSkew_le_two_card`, `dmSkewDiff_le_sqrt_card_mul_dmDiff`.
- **Calculus & matrix norm helpers**: `toFrobEuc`, `norm_toFrobEuc`, `real_inner_toFrobEuc`,
  `hasDerivWithinAt_toFrobEuc`, `hasDerivWithinAt_conjTranspose`, `hasDerivWithinAt_trace`,
  `hasDerivWithinAt_sup'_norm_Ici`, `re_trace_mul_conjTranspose_left_eq`,
  `re_trace_mul_conjTranspose_right_eq`.

## Source correspondence

- `Def 4.1` (`ll. 694–709`), `Eq. (4.3)` (`ll. 714–737`), `Eq. (4.8)`–`Eq. (4.11)`
  (`ll. 831–863`), `Eq. (A.6)` (`l. 1355`): definitions and identities in this module.
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### 1. Asymptotic Emergence Predicates and Aggregation Functionals -/

section Definitions

variable {N : ℕ} {n m : Type u}

/-- `Def 4.1(1)`: complete aggregation
`lim_{t → ∞} max_{i, j} (‖U_i - U_j‖_F + ‖V_i - V_j‖_F) = 0` for an `N`-agent ensemble (`N ≥ 1`). -/
@[expose] def ExhibitsCompleteAggregation [NeZero N] [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) : Prop :=
  Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    ‖U t p.1 - U t p.2‖ + ‖V t p.1 - V t p.2‖) atTop (nhds 0)

/-- Definitional characterization of `ExhibitsCompleteAggregation`. -/
theorem exhibitsCompleteAggregation_iff [NeZero N] [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) :
    ExhibitsCompleteAggregation U V ↔
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
        ‖U t p.1 - U t p.2‖ + ‖V t p.1 - V t p.2‖) atTop (nhds 0) := Iff.rfl

/-- `Def 4.1(2)`: phase-locked state convergence `∃ lim_{t → ∞} U_i U_jᴴ` and
`∃ lim_{t → ∞} V_i V_jᴴ` for all pairs `(i, j)`. -/
@[expose] def TendsToPhaseLockedState [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) : Prop :=
  ∀ i j : Fin N,
    (∃ Uinf : Matrix n n ℂ, Tendsto (fun t ↦ U t i * (U t j)ᴴ) atTop (nhds Uinf)) ∧
    (∃ Vinf : Matrix m m ℂ, Tendsto (fun t ↦ V t i * (V t j)ᴴ) atTop (nhds Vinf))

/-- Definitional characterization of `TendsToPhaseLockedState`. -/
theorem tendsToPhaseLockedState_iff [Fintype n] [Fintype m]
    (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) :
    TendsToPhaseLockedState U V ↔ ∀ i j : Fin N,
      (∃ Uinf : Matrix n n ℂ, Tendsto (fun t ↦ U t i * (U t j)ᴴ) atTop (nhds Uinf)) ∧
      (∃ Vinf : Matrix m m ℂ, Tendsto (fun t ↦ V t i * (V t j)ᴴ) atTop (nhds Vinf)) := Iff.rfl

/-- Relative unitary product `X_{i j} = U_i U_jᴴ` (`Eq. (4.3)`). -/
@[expose] def dmRel [Fintype n] (U : Fin N → Matrix n n ℂ) (i j : Fin N) : Matrix n n ℂ :=
  U i * (U j)ᴴ

/-- Definitional equation for `dmRel`. -/
theorem dmRel_def [Fintype n] (U : Fin N → Matrix n n ℂ) (i j : Fin N) :
    dmRel U i j = U i * (U j)ᴴ := rfl

/-- Skew-deviation matrix `S_{i j} = 1 - U_i U_jᴴ` (`Eq. (4.3)`). -/
@[expose] def dmSkewMat [Fintype n] [DecidableEq n] (U : Fin N → Matrix n n ℂ) (i j : Fin N) :
    Matrix n n ℂ :=
  1 - U i * (U j)ᴴ

/-- Definitional equation for `dmSkewMat`. -/
theorem dmSkewMat_def [Fintype n] [DecidableEq n] (U : Fin N → Matrix n n ℂ) (i j : Fin N) :
    dmSkewMat U i j = 1 - U i * (U j)ᴴ := rfl

/-- Pairwise Frobenius inner product `d_{i j} = ⟪U_i, U_j⟫_ℂ` (`Eq. (4.3)`). -/
@[expose] noncomputable def dmInner [Fintype n] (U : Fin N → Matrix n n ℂ) (i j : Fin N) : ℂ :=
  ⟪U i, U j⟫_ℂ

/-- Definitional equation for `dmInner`. -/
theorem dmInner_def [Fintype n] (U : Fin N → Matrix n n ℂ) (i j : Fin N) :
    dmInner U i j = ⟪U i, U j⟫_ℂ := rfl

/-- Frobenius diameter `D(U) = max_{i, j} ‖U_i - U_j‖_F` (`Eq. (4.3)`). -/
@[expose] noncomputable def dmDiam [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖

/-- Definitional equation for `dmDiam`. -/
theorem dmDiam_def [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℂ) :
    dmDiam U = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖ :=
  rfl

/-- Inner-product defect diameter `S(U) = max_{i, j} ‖|n| - ⟪U_i, U_j⟫_ℂ‖` (`Eq. (4.3)`). -/
@[expose] noncomputable def dmSkew [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    ‖(Fintype.card n : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖

/-- Definitional equation for `dmSkew`. -/
theorem dmSkew_def [NeZero N] [Fintype n] (U : Fin N → Matrix n n ℂ) :
    dmSkew U = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      ‖(Fintype.card n : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖ := rfl

/-- Total aggregation functional `L(U, V) = D(U) + D(V) + S(U) + S(V)` (`§4.1`). -/
@[expose] noncomputable def dmTotalAgg [NeZero N] [Fintype n] [Fintype m]
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) : ℝ :=
  dmDiam U + dmDiam V + dmSkew U + dmSkew V

/-- Definitional equation for `dmTotalAgg`. -/
theorem dmTotalAgg_def [NeZero N] [Fintype n] [Fintype m]
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) :
    dmTotalAgg U V = dmDiam U + dmDiam V + dmSkew U + dmSkew V := rfl

/-- Two-solution relative diameter `d(U, Ũ) = max_{i, j} ‖U_i U_jᴴ - Ũ_i Ũ_jᴴ‖_F`
(`Eq. (4.8)`). -/
@[expose] noncomputable def dmDiff [NeZero N] [Fintype n]
    (U Utilde : Fin N → Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    ‖U p.1 * (U p.2)ᴴ - Utilde p.1 * (Utilde p.2)ᴴ‖

/-- Definitional equation for `dmDiff`. -/
theorem dmDiff_def [NeZero N] [Fintype n] (U Utilde : Fin N → Matrix n n ℂ) :
    dmDiff U Utilde = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      ‖U p.1 * (U p.2)ᴴ - Utilde p.1 * (Utilde p.2)ᴴ‖ := rfl

/-- Two-solution inner-product difference `S(U, Ũ) = max_{i, j} ‖⟪U_i, U_j⟫_ℂ - ⟪Ũ_i, Ũ_j⟫_ℂ‖`
(`Eq. (4.10)`). -/
@[expose] noncomputable def dmSkewDiff [NeZero N] [Fintype n]
    (U Utilde : Fin N → Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    ‖⟪U p.1, U p.2⟫_ℂ - ⟪Utilde p.1, Utilde p.2⟫_ℂ‖

/-- Definitional equation for `dmSkewDiff`. -/
theorem dmSkewDiff_def [NeZero N] [Fintype n] (U Utilde : Fin N → Matrix n n ℂ) :
    dmSkewDiff U Utilde = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      ‖⟪U p.1, U p.2⟫_ℂ - ⟪Utilde p.1, Utilde p.2⟫_ℂ‖ := rfl

/-- Combined two-solution aggregation functional
`F = d(U, Ũ) + d(V, Ṽ) + S(U, Ũ) + S(V, Ṽ)` (`Eq. (4.11)`). -/
@[expose] noncomputable def dmRelAgg [NeZero N] [Fintype n] [Fintype m]
    (U Utilde : Fin N → Matrix n n ℂ) (V Vtilde : Fin N → Matrix m m ℂ) : ℝ :=
  dmDiff U Utilde + dmDiff V Vtilde + dmSkewDiff U Utilde + dmSkewDiff V Vtilde

/-- Definitional equation for `dmRelAgg`. -/
theorem dmRelAgg_def [NeZero N] [Fintype n] [Fintype m]
    (U Utilde : Fin N → Matrix n n ℂ) (V Vtilde : Fin N → Matrix m m ℂ) :
    dmRelAgg U Utilde V Vtilde =
      dmDiff U Utilde + dmDiff V Vtilde + dmSkewDiff U Utilde + dmSkewDiff V Vtilde := rfl

/-- Natural-frequency Frobenius diameter `D_F(H) = max_{i, j} ‖H_i - H_j‖_F`, interpreting the
undefined `‖·‖_∞` notation in `main.tex:873, 1705` as the Frobenius norm from `main.tex:137` so that
the Frobenius Cauchy–Schwarz bound `|I_{52}| ≤ D_F(H) d(U, Ũ)` (`main.tex:1709`) holds. -/
@[expose] noncomputable def dmFreqDiam [NeZero N] [Fintype n] (H : Fin N → Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖H p.1 - H p.2‖

/-- Definitional equation for `dmFreqDiam`. -/
theorem dmFreqDiam_def [NeZero N] [Fintype n] (H : Fin N → Matrix n n ℂ) :
    dmFreqDiam H = Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ ‖H p.1 - H p.2‖ :=
  rfl

end Definitions

/-! ### 2. Unitary Skew-Deviation Identities (`Eq. (A.6)`) and Norm Bounds -/

section UnitaryIdentities

variable {N : ℕ} {n : Type u} [Fintype n] [DecidableEq n]

private lemma unitary_mul_conjTranspose {X : Matrix n n ℂ} (hX : X ∈ Matrix.unitaryGroup n ℂ) :
    X * Xᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hX

private lemma unitary_conjTranspose_mul {X : Matrix n n ℂ} (hX : X ∈ Matrix.unitaryGroup n ℂ) :
    Xᴴ * X = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hX

/-- Squared Frobenius norm `‖X‖_F ^ 2 = |n|` for a unitary matrix `X ∈ U(n)`. -/
theorem unitary_norm_sq {X : Matrix n n ℂ} (hX : X ∈ Matrix.unitaryGroup n ℂ) :
    ‖X‖ ^ 2 = (Fintype.card n : ℝ) := by
  have h1 := Matrix.frobenius_norm_unitary_mul (⟨X, hX⟩ : Matrix.unitaryGroup n ℂ)
    (1 : Matrix n n ℂ)
  have h2 : ‖X‖ = Real.sqrt (Fintype.card n : ℝ) := by simpa [Matrix.frobenius_norm_one] using h1
  rw [h2, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For unitary `U_i, U_j`, `‖S_{i j}‖_F = ‖U_i - U_j‖_F`. -/
theorem norm_dmSkewMat_eq_norm_sub {U : Fin N → Matrix n n ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) (i j : Fin N) :
    ‖dmSkewMat U i j‖ = ‖U i - U j‖ := by
  have h1 : dmSkewMat U i j * U j = U j - U i := by
    rw [dmSkewMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      unitary_conjTranspose_mul (hU j), Matrix.mul_one]
  rw [← Matrix.frobenius_norm_mul_unitary (dmSkewMat U i j) ⟨U j, hU j⟩, h1, norm_sub_rev]

/-- `‖S_{i j}‖_F ^ 2 = 2 * Re (|n| - ⟪U_i, U_j⟫_ℂ)` (`Eq. (4.3)`). -/
theorem norm_sq_dmSkewMat_eq {U : Fin N → Matrix n n ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) (i j : Fin N) :
    ‖dmSkewMat U i j‖ ^ 2 = 2 * ((Fintype.card n : ℂ) - ⟪U i, U j⟫_ℂ).re := by
  rw [norm_dmSkewMat_eq_norm_sub hU i j]
  have hsq : ((‖U i - U j‖ ^ 2 : ℝ) : ℂ) = ⟪U i - U j, U i - U j⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hexp : ⟪U i - U j, U i - U j⟫_ℂ =
      ⟪U i, U i⟫_ℂ - ⟪U i, U j⟫_ℂ - ⟪U j, U i⟫_ℂ + ⟪U j, U j⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hre := congrArg Complex.re (hsq.trans hexp)
  have hi : (⟪U i, U i⟫_ℂ).re = (Fintype.card n : ℝ) := by
    have h0 : ((‖U i‖ ^ 2 : ℝ) : ℂ) = ⟪U i, U i⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h0re := congrArg Complex.re h0
    rw [Complex.ofReal_re, unitary_norm_sq (hU i)] at h0re
    exact h0re.symm
  have hj : (⟪U j, U j⟫_ℂ).re = (Fintype.card n : ℝ) := by
    have h0 : ((‖U j‖ ^ 2 : ℝ) : ℂ) = ⟪U j, U j⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h0re := congrArg Complex.re h0
    rw [Complex.ofReal_re, unitary_norm_sq (hU j)] at h0re
    exact h0re.symm
  have hsym : (⟪U j, U i⟫_ℂ).re = (⟪U i, U j⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.natCast_re,
    hi, hj, hsym] at hre ⊢
  linarith

/-- `S_{i j}ᴴ = S_{j i}` (`Eq. (A.6)`). -/
theorem dmSkewMat_conjTranspose (U : Fin N → Matrix n n ℂ) (i j : Fin N) :
    (dmSkewMat U i j)ᴴ = dmSkewMat U j i := by
  simp only [dmSkewMat_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- `S_{i j} + S_{j i} = S_{i j} * S_{j i}` (`Eq. (A.6)`). -/
theorem dmSkewMat_add_conjTranspose {U : Fin N → Matrix n n ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) (i j : Fin N) :
    dmSkewMat U i j + dmSkewMat U j i = dmSkewMat U i j * dmSkewMat U j i := by
  simp only [dmSkewMat_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U j)ᴴ, unitary_conjTranspose_mul (hU j), Matrix.one_mul,
    unitary_mul_conjTranspose (hU i)]
  abel

/-- `trace (S_{i j}) = |n| - ⟪U_j, U_i⟫_ℂ`. -/
theorem trace_dmSkewMat (U : Fin N → Matrix n n ℂ) (i j : Fin N) :
    (dmSkewMat U i j).trace = (Fintype.card n : ℂ) - ⟪U j, U i⟫_ℂ := by
  simp only [dmSkewMat_def, Matrix.trace_sub, Matrix.trace_one,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm (U i) (U j)ᴴ]

/-- `‖S_{i j}‖_F ≤ 2 * √|n|`. -/
theorem norm_dmSkewMat_le_two_sqrt_card {U : Fin N → Matrix n n ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) (i j : Fin N) :
    ‖dmSkewMat U i j‖ ≤ 2 * Real.sqrt (Fintype.card n : ℝ) := by
  rw [norm_dmSkewMat_eq_norm_sub hU i j]
  have h1 : ‖U i‖ = Real.sqrt (Fintype.card n : ℝ) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [unitary_norm_sq (hU i), Real.sq_sqrt (Nat.cast_nonneg _)]
  have h2 : ‖U j‖ = Real.sqrt (Fintype.card n : ℝ) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [unitary_norm_sq (hU j), Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [norm_sub_le (U i) (U j)]

/-- `D(U) ≤ 2 * √|n|` for unitary ensembles. -/
theorem dmDiam_le_two_sqrt_card [NeZero N] {U : Fin N → Matrix n n ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) :
    dmDiam U ≤ 2 * Real.sqrt (Fintype.card n : ℝ) := by
  rw [dmDiam_def, Finset.sup'_le_iff]; intro p _
  rw [← norm_dmSkewMat_eq_norm_sub hU p.1 p.2]
  exact norm_dmSkewMat_le_two_sqrt_card hU p.1 p.2

/-- `S(U) ≤ 2 * |n|` for unitary ensembles. -/
theorem dmSkew_le_two_card [NeZero N] {U : Fin N → Matrix n n ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) :
    dmSkew U ≤ 2 * (Fintype.card n : ℝ) := by
  rw [dmSkew_def, Finset.sup'_le_iff]; intro p _
  have h1 : ‖(Fintype.card n : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖ ≤
      ‖(Fintype.card n : ℂ)‖ + ‖⟪U p.1, U p.2⟫_ℂ‖ := norm_sub_le _ _
  have h2 : ‖⟪U p.1, U p.2⟫_ℂ‖ ≤ ‖U p.1‖ * ‖U p.2‖ := norm_inner_le_norm _ _
  have h3 : ‖U p.1‖ * ‖U p.2‖ = (Fintype.card n : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (Nat.cast_nonneg _)).mp ?_
    rw [mul_pow, unitary_norm_sq (hU p.1), unitary_norm_sq (hU p.2), sq]
  have h4 : ‖(Fintype.card n : ℂ)‖ = (Fintype.card n : ℝ) := by simp
  linarith

/-- Frobenius trace Cauchy–Schwarz bound `‖A.trace‖ ≤ √|n| * ‖A‖_F`. -/
theorem traceCLM_norm_le {α : Type*} [Fintype α] (A : Matrix α α ℂ) :
    ‖A.trace‖ ≤ Real.sqrt (Fintype.card α : ℝ) * ‖A‖ := by
  classical
  have htr : A.trace = ⟪(1 : Matrix α α ℂ), A⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [htr]
  refine (norm_inner_le_norm (1 : Matrix α α ℂ) A).trans_eq ?_
  rw [Matrix.frobenius_norm_one]

/-- Frobenius Cauchy–Schwarz bound `‖(A * B).trace‖ ≤ ‖A‖_F * ‖B‖_F`. -/
theorem norm_trace_mul_le {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    ‖(A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have htr : (A * B).trace = ⟪Aᴴ, B⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [htr]
  refine (norm_inner_le_norm Aᴴ B).trans_eq ?_
  rw [Matrix.frobenius_norm_conjTranspose]

end UnitaryIdentities

/-- Two-solution inner-product comparison `S(U, Ũ) ≤ √|n| * d(U, Ũ)` (`§4.2`). -/
theorem dmSkewDiff_le_sqrt_card_mul_dmDiff {N : ℕ} {n : Type u} [NeZero N] [Fintype n]
    (U Utilde : Fin N → Matrix n n ℂ) :
    dmSkewDiff U Utilde ≤ Real.sqrt (Fintype.card n : ℝ) * dmDiff U Utilde := by
  rw [dmSkewDiff_def, dmDiff_def, Finset.sup'_le_iff]; intro p _
  have htr : ⟪U p.1, U p.2⟫_ℂ - ⟪Utilde p.1, Utilde p.2⟫_ℂ =
      (U p.2 * (U p.1)ᴴ - Utilde p.2 * (Utilde p.1)ᴴ).trace := by
    rw [Matrix.trace_sub, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm (U p.1)ᴴ (U p.2),
      Matrix.trace_mul_comm (Utilde p.1)ᴴ (Utilde p.2)]
  rw [htr]
  refine (traceCLM_norm_le _).trans ?_
  gcongr
  exact Finset.le_sup'
    (fun q : Fin N × Fin N ↦ ‖U q.1 * (U q.2)ᴴ - Utilde q.1 * (Utilde q.2)ᴴ‖)
    (Finset.mem_univ (p.2, p.1))

/-! ### 3. Shared Calculus, Supremum-Derivative, and Frobenius Bridges -/

section SharedHelpers

private lemma hasDerivWithinAt_Ici_iff_Ioi {f : ℝ → ℝ} {f' t : ℝ} :
    HasDerivWithinAt f f' (Set.Ici t) t ↔ HasDerivWithinAt f f' (Set.Ioi t) t := by
  have hset : Set.Ici t \ {t} = Set.Ioi t := by
    ext x; simp [lt_iff_le_and_ne]
  rw [← hset, hasDerivWithinAt_sdiff_singleton]

/-- Bound `normTangentPos x (a • x + r) ≤ a * ‖x‖ + ‖r‖` in real seminormed spaces. -/
theorem normTangentPos_add_smul_self_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) (x r : E) :
    NormedSpace.normTangentPos x (a • x + r) ≤ a * ‖x‖ + ‖r‖ := by
  rw [NormedSpace.normTangentPos_add_smul_self]
  linarith [NormedSpace.normTangentPos_le_norm x r]

/-- Right-hand derivative of a finite pointwise supremum of Euclidean norms `max_x ‖f x t‖`. -/
theorem hasDerivWithinAt_sup'_norm_Ici {X : Type*} [Fintype X] [Nonempty X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : X → ℝ → E} {t : ℝ}
    (hf : ∀ x, HasDerivWithinAt (f x) (f' x t) (Set.Ici t) t) :
    ∃ dR : ℝ, HasDerivWithinAt
        (fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖f x s‖) dR (Set.Ici t) t ∧
      ∀ b : ℝ, (∀ x : X,
          Finset.univ.sup' Finset.univ_nonempty (fun y ↦ ‖f y t‖) = ‖f x t‖ →
            NormedSpace.normTangentPos (f x t) (f' x t) ≤ b) → dR ≤ b := by
  let M : ℝ → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖f x s‖
  let argmax : Finset X := Finset.univ.filter fun x ↦ ‖f x t‖ = M t
  have hargmax : argmax.Nonempty := by
    obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun y ↦ ‖f y t‖
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq.symm⟩⟩
  have hd_each : ∀ x, HasDerivWithinAt (fun s ↦ ‖f x s‖)
      (NormedSpace.normTangentPos (f x t) (f' x t)) (Set.Ioi t) t := fun x ↦ by
    have h1 := ODE.hasDerivWithinAt_norm (hf x)
    exact h1.mono Set.Ioi_subset_Ici_self
  have hsup := Real.hasDerivWithinAt_sup'_Ioi hd_each hargmax
  refine ⟨argmax.sup' hargmax fun x ↦ NormedSpace.normTangentPos (f x t) (f' x t),
    hasDerivWithinAt_Ici_iff_Ioi.mpr hsup, fun b hb ↦ ?_⟩
  rw [Finset.sup'_le_iff]; intro x hx
  exact hb x (Finset.mem_filter.mp hx).2.symm

private noncomputable def toFrobEucRaw {α β : Type*}
    (A : Matrix α β ℂ) : EuclideanSpace ℂ (α × β) :=
  (EuclideanSpace.equiv (α × β) ℂ).symm fun p ↦ A p.1 p.2

private lemma norm_toFrobEucRaw {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ‖toFrobEucRaw A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [toFrobEucRaw, Complex.normSq_eq_norm_sq]

/-- Continuous linear isometric embedding of complex matrices with Frobenius norm into
`EuclideanSpace`. -/
noncomputable def toFrobEuc {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℂ →L[ℝ] EuclideanSpace ℂ (α × β) :=
  let lm : Matrix α β ℂ →ₗ[ℝ] EuclideanSpace ℂ (α × β) :=
    { toFun := toFrobEucRaw
      map_add' := fun A B ↦ by ext ⟨a, b⟩; rfl
      map_smul' := fun r A ↦ by ext ⟨a, b⟩; rfl }
  LinearMap.mkContinuous lm 1 fun A ↦ by
    rw [one_mul]; exact (norm_toFrobEucRaw A).le

/-- Isometric norm preservation `‖toFrobEuc A‖ = ‖A‖_F`. -/
theorem norm_toFrobEuc {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ‖toFrobEuc A‖ = ‖A‖ :=
  norm_toFrobEucRaw A

/-- Real inner product bridge `⟪toFrobEuc A, toFrobEuc B⟫_ℝ = Re tr (B * Aᴴ)`. -/
theorem real_inner_toFrobEuc {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    ⟪toFrobEuc A, toFrobEuc B⟫_ℝ = ((B * Aᴴ).trace).re := by
  change ⟪toFrobEucRaw A, toFrobEucRaw B⟫_ℝ = ((B * Aᴴ).trace).re
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace_mul_comm B Aᴴ,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [toFrobEucRaw]; ring

/-- Derivative preservation along `toFrobEuc`. -/
theorem hasDerivWithinAt_toFrobEuc {α β : Type*} [Fintype α] [Fintype β]
    {f : ℝ → Matrix α β ℂ} {f' : Matrix α β ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ toFrobEuc (f x)) (toFrobEuc f') s t :=
  (toFrobEuc (α := α) (β := β)).hasFDerivAt.comp_hasDerivWithinAt t hf

private noncomputable def conjTransposeCLM {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℂ →L[ℝ] Matrix β α ℂ :=
  let lm : Matrix α β ℂ →ₗ[ℝ] Matrix β α ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ by simp [Matrix.conjTranspose_smul] }
  LinearMap.mkContinuous lm 1 fun M ↦ by
    rw [one_mul]; exact (Matrix.frobenius_norm_conjTranspose M).le

/-- Conjugate-transpose preserves `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_conjTranspose {α β : Type*} [Finite α] [Finite β]
    {f : ℝ → Matrix α β ℂ} {f' : Matrix α β ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ (f x)ᴴ) f'ᴴ s t := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  exact (conjTransposeCLM (α := α) (β := β)).hasFDerivAt.comp_hasDerivWithinAt t hf

private noncomputable def matrixTraceCLM {α : Type*} [Fintype α] :
    Matrix α α ℂ →L[ℝ] ℂ :=
  let lm : Matrix α α ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ by simp [Matrix.trace_smul] }
  LinearMap.mkContinuous lm (Real.sqrt (Fintype.card α : ℝ)) fun A ↦
    traceCLM_norm_le A

/-- Matrix trace preserves `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_trace {α : Type*} [Fintype α]
    {f : ℝ → Matrix α α ℂ} {f' : Matrix α α ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ (f x).trace) f'.trace s t :=
  (matrixTraceCLM (α := α)).hasFDerivAt.comp_hasDerivWithinAt t hf

/-- Left trace identity `Re tr (X Y Yᴴ) = (1/2) ‖X Y‖_F ^ 2` when `Xᴴ + X = Xᴴ * X`. -/
theorem re_trace_mul_conjTranspose_left_eq {α : Type*} [Fintype α]
    (X Y : Matrix α α ℂ) (hX : Xᴴ + X = Xᴴ * X) :
    ((X * Y * Yᴴ).trace).re = (1 / 2 : ℝ) * ‖X * Y‖ ^ 2 := by
  have h1 : (X * Y * Yᴴ).trace + (Xᴴ * Y * Yᴴ).trace = ((X * Y)ᴴ * (X * Y)).trace := by
    calc (X * Y * Yᴴ).trace + (Xᴴ * Y * Yᴴ).trace
        = ((X + Xᴴ) * Y * Yᴴ).trace := by simp only [Matrix.add_mul, Matrix.trace_add]
      _ = (Xᴴ * X * Y * Yᴴ).trace := by rw [add_comm X Xᴴ, hX]
      _ = ((X * Y)ᴴ * (X * Y)).trace := by
          simp only [Matrix.conjTranspose_mul]
          rw [Matrix.mul_assoc Xᴴ X Y, Matrix.trace_mul_comm (Xᴴ * (X * Y)) Yᴴ,
            ← Matrix.mul_assoc Yᴴ Xᴴ (X * Y)]
  have h2 : (Xᴴ * Y * Yᴴ).trace = star (X * Y * Yᴴ).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc Xᴴ Y Yᴴ, Matrix.trace_mul_comm Xᴴ (Y * Yᴴ), Matrix.mul_assoc]
  have h3 : ((X * Y)ᴴ * (X * Y)).trace = ((‖X * Y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hre := congrArg Complex.re h1
  rw [Complex.add_re, h2, Complex.star_def, Complex.conj_re, h3, Complex.ofReal_re] at hre
  linarith

/-- Right trace identity `Re tr (Y Z Yᴴ) = (1/2) ‖Y Z‖_F ^ 2` when `Z + Zᴴ = Z * Zᴴ`. -/
theorem re_trace_mul_conjTranspose_right_eq {α : Type*} [Fintype α]
    (Y Z : Matrix α α ℂ) (hZ : Z + Zᴴ = Z * Zᴴ) :
    ((Y * Z * Yᴴ).trace).re = (1 / 2 : ℝ) * ‖Y * Z‖ ^ 2 := by
  have h1 : (Y * Z * Yᴴ).trace + (Y * Zᴴ * Yᴴ).trace = ((Y * Z)ᴴ * (Y * Z)).trace := by
    calc (Y * Z * Yᴴ).trace + (Y * Zᴴ * Yᴴ).trace
        = (Y * (Z + Zᴴ) * Yᴴ).trace := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      _ = (Y * (Z * Zᴴ) * Yᴴ).trace := by rw [hZ]
      _ = ((Y * Z)ᴴ * (Y * Z)).trace := by
          simp only [Matrix.conjTranspose_mul]
          rw [Matrix.mul_assoc Y (Z * Zᴴ) Yᴴ, Matrix.mul_assoc Z Zᴴ Yᴴ,
            ← Matrix.mul_assoc Y Z (Zᴴ * Yᴴ)]
          exact Matrix.trace_mul_comm (Y * Z) (Zᴴ * Yᴴ)
  have h2 : (Y * Zᴴ * Yᴴ).trace = star (Y * Z * Yᴴ).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : ((Y * Z)ᴴ * (Y * Z)).trace = ((‖Y * Z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hre := congrArg Complex.re h1
  rw [Complex.add_re, h2, Complex.star_def, Complex.conj_re, h3, Complex.ofReal_re] at hre
  linarith

/-- Average bound `N⁻¹ ∑ k, f k ≤ B` when `∀ k, f k ≤ B`. -/
theorem avg_sum_le_of_forall_le {N : ℕ} [NeZero N] (f : Fin N → ℝ) (B : ℝ)
    (hf : ∀ k, f k ≤ B) :
    (N : ℝ)⁻¹ * ∑ k : Fin N, f k ≤ B := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [inv_mul_le_iff₀ hN]
  calc ∑ k : Fin N, f k ≤ ∑ _k : Fin N, B := Finset.sum_le_sum fun k _ ↦ hf k
    _ = (N : ℝ) * B := by simp

/-- Average norm bound `‖(κ * N⁻¹) • ∑ k, g k‖ ≤ κ * B` when `0 ≤ κ` and `∀ k, ‖g k‖ ≤ B`. -/
theorem norm_smul_inv_card_sum_le {N : ℕ} [NeZero N] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (κ : ℝ) (hκ : 0 ≤ κ) (g : Fin N → E) (B : ℝ) (hg : ∀ k, ‖g k‖ ≤ B) :
    ‖((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, g k‖ ≤ κ * B := by
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ, norm_inv,
    Complex.norm_natCast]
  calc κ * (N : ℝ)⁻¹ * ‖∑ k : Fin N, g k‖
      ≤ κ * (N : ℝ)⁻¹ * ∑ k : Fin N, ‖g k‖ := by gcongr; exact norm_sum_le _ _
    _ = κ * ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖g k‖) := by ring
    _ ≤ κ * B := mul_le_mul_of_nonneg_left (avg_sum_le_of_forall_le _ B hg) hκ

end SharedHelpers

end Papers.arxiv_2103_17029
