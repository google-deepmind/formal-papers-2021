module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadollah AryaNejad, Nishteman Zandi, "2D
   viscoelastic equation from the perspective of Lie groups", arXiv:2110.06849 (v2),
   https://arxiv.org/abs/2110.06849. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.PointSymmetry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Foundations of the 2D Viscoelastic PDE, Point Symmetries, and Rotational Flow

Formalization of Sections 1–2 of Yadollah AryaNejad and Nishteman Zandi,
*2D viscoelastic equation from the perspective of Lie groups*
(`arXiv:2110.06849v2`, https://arxiv.org/abs/2110.06849, CC0 1.0):

1. **Jet spaces and 2D viscoelastic PDE (`JetPoint 3 2 3`)**: independent variables
   `(x, y, t) : Fin 3 → ℝ` (`0 ↦ x, 1 ↦ y, 2 ↦ t`) and dependent variables `(u, f) : Fin 2 → ℝ`
   (`0 ↦ u, 1 ↦ f`). Defines the PDE multi-indices `mXX`, `mYY`, `mTT`, `mXXT`, `mYYT` and
   jet multi-indices `idxXX`, `idxYY`, `idxTT`, `idxXX3`, `idxYY3`, `idxXXT`, `idxYYT`, the
   continuous linear residual `viscoelasticPdeCLM` / `viscoelasticPde` representing
   $u_{tt} - a(u_{xxt} + u_{yyt}) - b(u_{xx} + u_{yy}) - f$ (where $a, b$ denote the parameters
   written $\varepsilon, \gamma$ in Eq. `\eqref{wa}` and $a, b$ in Sections 2 and 4), its
   coordinate-derivative form `viscoelasticResidual` / `IsViscoelasticSolution`, compatibility
   along `Manifold.jetLift`, and the 3rd-order prolongation action `prolongAction_viscoelasticPde`
   and `prolongAction_viscoelasticPde_eq`.
2. **Infinitesimal generators and Lie algebra (`PdePointVectorField 3 2`)**: the translation,
   rotation, scaling, vertical, and superposition generators `genX1`–`genX5`, `genXAlpha`, and
   `genF2`, on-shell symmetry proofs for `genX1`–`genX5`, `genF2`, and arbitrary linear
   combinations `c₁ • genX1 + ⋯ + c₅ • genX5 + genF2 a b F₂` for `ContDiff ℝ 3 F₂`, exact
   symmetry characterization `isPdePointSymmetryOn_genXAlpha_iff` together with the smooth
   counterexample `not_isPdePointSymmetryOn_genXAlpha_t_sq`, and the Table 1 Lie bracket
   relations.
3. **Rotational flow `Φ_ε` of `X₄`**: defines `flowX4`, proves group-action laws (`flowX4_zero`,
   `flowX4_add`), infinitesimal generation (`hasDerivAt_flowX4_zero`), and full PDE residual
   invariance (`viscoelasticResidual_comp_flowX4` and `isViscoelasticSolution_comp_flowX4`).

## Main declarations

- `Papers.arxiv_2110_06849.mXX`, `Papers.arxiv_2110_06849.mYY`, `Papers.arxiv_2110_06849.mTT`,
  `Papers.arxiv_2110_06849.mXXT`, `Papers.arxiv_2110_06849.mYYT`,
  `Papers.arxiv_2110_06849.idxXX`, `Papers.arxiv_2110_06849.idxYY`,
  `Papers.arxiv_2110_06849.idxTT`, `Papers.arxiv_2110_06849.idxXX3`,
  `Papers.arxiv_2110_06849.idxYY3`, `Papers.arxiv_2110_06849.idxXXT`,
  `Papers.arxiv_2110_06849.idxYYT`.
- `Papers.arxiv_2110_06849.viscoelasticPdeCLM`, `Papers.arxiv_2110_06849.viscoelasticPde`,
  `Papers.arxiv_2110_06849.viscoelasticResidual`,
  `Papers.arxiv_2110_06849.IsViscoelasticSolution`,
  `Papers.arxiv_2110_06849.viscoelasticPde_jetLift`,
  `Papers.arxiv_2110_06849.isViscoelasticSolution_iff_viscoelasticPde_jetLift`,
  `Papers.arxiv_2110_06849.prolongAction_viscoelasticPde`,
  `Papers.arxiv_2110_06849.prolongAction_viscoelasticPde_eq`.
- `Papers.arxiv_2110_06849.genX1`, `Papers.arxiv_2110_06849.genX2`,
  `Papers.arxiv_2110_06849.genX3`, `Papers.arxiv_2110_06849.genX4`,
  `Papers.arxiv_2110_06849.genX5`, `Papers.arxiv_2110_06849.genXAlpha`,
  `Papers.arxiv_2110_06849.genF2`, `Papers.arxiv_2110_06849.printedSec2Generator`.
- `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genX1`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genX2`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genX3`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genX4`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genX5`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genF2`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_linearComb`,
  `Papers.arxiv_2110_06849.not_isPdePointSymmetryOn_printedSec2Generator`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genXAlpha_iff`,
  `Papers.arxiv_2110_06849.not_isPdePointSymmetryOn_genXAlpha_t_sq`,
  `Papers.arxiv_2110_06849.lieBracket_table_genX`.
- `Papers.arxiv_2110_06849.flowX4`, `Papers.arxiv_2110_06849.flowX4_zero`,
  `Papers.arxiv_2110_06849.flowX4_add`, `Papers.arxiv_2110_06849.hasDerivAt_flowX4_zero`,
  `Papers.arxiv_2110_06849.viscoelasticResidual_comp_flowX4`,
  `Papers.arxiv_2110_06849.isViscoelasticSolution_comp_flowX4`.

## Source correspondence

`ViscoelasticEQ.tex` (`arXiv:2110.06849v2`, staged snapshot `2021-10-13`):
- Eq. `\eqref{wa}`: `Papers.arxiv_2110_06849.viscoelasticResidual`,
  `Papers.arxiv_2110_06849.viscoelasticPde`.
- Section 2 Theorem, Corollary `\label{cor2}`, and Table 1: `genX1`–`genX5`, `genXAlpha`, `genF2`,
  symmetry theorems, `not_isPdePointSymmetryOn_printedSec2Generator`, and `lieBracket_table_genX`.
- Section 2 flow `\Phi_\epsilon`: `flowX4`, `flowX4_zero`, `flowX4_add`, `hasDerivAt_flowX4_zero`,
  `viscoelasticResidual_comp_flowX4`.

## Formalization Notes

In `arXiv:2110.06849v2`: (1) Section 2 prints $\xi^1 = c_1 y + c_2 y$, $\xi^2 = -c_1 y + c_3$,
and an expression for $\phi_2$ in which $+\partial_{tt}F_2$ and $-\partial_{tt}F_2$ cancel while
$-a\partial_{ttt}F_2$ is extra; `not_isPdePointSymmetryOn_printedSec2Generator` refutes the printed
$c_1 = 1$ generator whenever $b \neq 0$, and the true infinitesimal symmetries are `genX1`–`genX5`
together with `genF2` having $\phi_2 = \mathrm{viscoelasticResidual}(a, b, F_2, 0)$.
(2) Corollary `\label{cor2}` prints $X_\alpha = \alpha \partial_u$ without requiring $\alpha$ to
depend only on $(x, y, t)$ and solve the homogeneous equation; `isPdePointSymmetryOn_genXAlpha_iff`
and `not_isPdePointSymmetryOn_genXAlpha_t_sq` establish the sharp homogeneous solution condition.
-/

@[expose] public section

open Filter Topology
open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Papers.arxiv_2110_06849

open Manifold

/-! ### 1. Multi-indices and the 2D viscoelastic PDE residual -/

section MultiIndicesAndPde

/-- Multi-index `(2, 0, 0)` corresponding to `∂_{xx}`. -/
def mXX : MultiIndex 3 := ![2, 0, 0]

/-- Multi-index `(0, 2, 0)` corresponding to `∂_{yy}`. -/
def mYY : MultiIndex 3 := ![0, 2, 0]

/-- Multi-index `(0, 0, 2)` corresponding to `∂_{tt}`. -/
def mTT : MultiIndex 3 := ![0, 0, 2]

/-- Multi-index `(2, 0, 1)` corresponding to `∂_{xxt}`. -/
def mXXT : MultiIndex 3 := ![2, 0, 1]

/-- Multi-index `(0, 2, 1)` corresponding to `∂_{yyt}`. -/
def mYYT : MultiIndex 3 := ![0, 2, 1]

/-- Defining vector formula for `mXX`. -/
theorem mXX_def : mXX = ![2, 0, 0] := rfl
/-- Defining vector formula for `mYY`. -/
theorem mYY_def : mYY = ![0, 2, 0] := rfl
/-- Defining vector formula for `mTT`. -/
theorem mTT_def : mTT = ![0, 0, 2] := rfl
/-- Defining vector formula for `mXXT`. -/
theorem mXXT_def : mXXT = ![2, 0, 1] := rfl
/-- Defining vector formula for `mYYT`. -/
theorem mYYT_def : mYYT = ![0, 2, 1] := rfl

@[simp] theorem mXX_zero : mXX 0 = 2 := rfl
@[simp] theorem mXX_one : mXX 1 = 0 := rfl
@[simp] theorem mXX_two : mXX 2 = 0 := rfl
@[simp] theorem mYY_zero : mYY 0 = 0 := rfl
@[simp] theorem mYY_one : mYY 1 = 2 := rfl
@[simp] theorem mYY_two : mYY 2 = 0 := rfl
@[simp] theorem mTT_zero : mTT 0 = 0 := rfl
@[simp] theorem mTT_one : mTT 1 = 0 := rfl
@[simp] theorem mTT_two : mTT 2 = 2 := rfl
@[simp] theorem mXXT_zero : mXXT 0 = 2 := rfl
@[simp] theorem mXXT_one : mXXT 1 = 0 := rfl
@[simp] theorem mXXT_two : mXXT 2 = 1 := rfl
@[simp] theorem mYYT_zero : mYYT 0 = 0 := rfl
@[simp] theorem mYYT_one : mYYT 1 = 2 := rfl
@[simp] theorem mYYT_two : mYYT 2 = 1 := rfl

@[simp] theorem multiIndexToList_mXX : multiIndexToList mXX = [0, 0] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, mXX_def]

@[simp] theorem multiIndexToList_mYY : multiIndexToList mYY = [1, 1] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, mYY_def]

@[simp] theorem multiIndexToList_mTT : multiIndexToList mTT = [2, 2] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, mTT_def]

@[simp] theorem multiIndexToList_mXXT : multiIndexToList mXXT = [0, 0, 2] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, mXXT_def]

@[simp] theorem multiIndexToList_mYYT : multiIndexToList mYYT = [1, 1, 2] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, mYYT_def]

/-- Order-2 jet multi-index for `u_{xx}`. -/
def idxXX : JetMultiIndex 3 2 := (JetMultiIndex.single 0).addSingle 0

/-- Order-2 jet multi-index for `u_{yy}`. -/
def idxYY : JetMultiIndex 3 2 := (JetMultiIndex.single 1).addSingle 1

/-- Order-2 jet multi-index for `u_{tt}`. -/
def idxTT : JetMultiIndex 3 2 := (JetMultiIndex.single 2).addSingle 2

/-- Order-3 jet multi-index cast for `u_{xx}`. -/
def idxXX3 : JetMultiIndex 3 3 := idxXX.castLe (by norm_num)

/-- Order-3 jet multi-index cast for `u_{yy}`. -/
def idxYY3 : JetMultiIndex 3 3 := idxYY.castLe (by norm_num)

/-- Order-3 jet multi-index for `u_{xxt}`. -/
def idxXXT : JetMultiIndex 3 3 := ((JetMultiIndex.single 0).addSingle 0).addSingle 2

/-- Order-3 jet multi-index for `u_{yyt}`. -/
def idxYYT : JetMultiIndex 3 3 := ((JetMultiIndex.single 1).addSingle 1).addSingle 2

/-- Defining expression for `idxXX`. -/
theorem idxXX_eq : idxXX = (JetMultiIndex.single 0).addSingle 0 := rfl
/-- Defining expression for `idxYY`. -/
theorem idxYY_eq : idxYY = (JetMultiIndex.single 1).addSingle 1 := rfl
/-- Defining expression for `idxTT`. -/
theorem idxTT_eq : idxTT = (JetMultiIndex.single 2).addSingle 2 := rfl
/-- Defining expression for `idxXX3`. -/
theorem idxXX3_eq : idxXX3 = idxXX.castLe (by norm_num) := rfl
/-- Defining expression for `idxYY3`. -/
theorem idxYY3_eq : idxYY3 = idxYY.castLe (by norm_num) := rfl
/-- Defining expression for `idxXXT`. -/
theorem idxXXT_eq : idxXXT = ((JetMultiIndex.single 0).addSingle 0).addSingle 2 := rfl
/-- Defining expression for `idxYYT`. -/
theorem idxYYT_eq : idxYYT = ((JetMultiIndex.single 1).addSingle 1).addSingle 2 := rfl

@[simp] theorem coe_idxXX : (idxXX : Fin 3 → ℕ) = mXX := by
  ext i; fin_cases i <;> simp [idxXX_eq]

@[simp] theorem coe_idxYY : (idxYY : Fin 3 → ℕ) = mYY := by
  ext i; fin_cases i <;> simp [idxYY_eq]

@[simp] theorem coe_idxTT : (idxTT : Fin 3 → ℕ) = mTT := by
  ext i; fin_cases i <;> simp [idxTT_eq]

@[simp] theorem coe_idxXX3 : (idxXX3 : Fin 3 → ℕ) = mXX := by
  simp [idxXX3_eq]

@[simp] theorem coe_idxYY3 : (idxYY3 : Fin 3 → ℕ) = mYY := by
  simp [idxYY3_eq]

@[simp] theorem coe_idxXXT : (idxXXT : Fin 3 → ℕ) = mXXT := by
  ext i; fin_cases i <;> simp [idxXXT_eq]

@[simp] theorem coe_idxYYT : (idxYYT : Fin 3 → ℕ) = mYYT := by
  ext i; fin_cases i <;> simp [idxYYT_eq]

/-- Continuous linear 3-jet functional representing the 2D viscoelastic PDE
`u_{tt} - a(u_{xxt} + u_{yyt}) - b(u_{xx} + u_{yy}) - f`. -/
def viscoelasticPdeCLM (a b : ℝ) : JetPoint 3 2 3 →L[ℝ] ℝ :=
  jetCoordCLM (idxTT.castLe (by norm_num)) 0 -
    a • (jetCoordCLM idxXXT 0 + jetCoordCLM idxYYT 0) -
    b • (jetCoordCLM idxXX3 0 + jetCoordCLM idxYY3 0) -
    jetCoordCLM 0 1

@[simp] theorem viscoelasticPdeCLM_apply (a b : ℝ) (w : JetPoint 3 2 3) :
    viscoelasticPdeCLM a b w =
      w.2 (idxTT.castLe (by norm_num)) 0 - a * (w.2 idxXXT 0 + w.2 idxYYT 0) -
        b * (w.2 idxXX3 0 + w.2 idxYY3 0) - w.2 0 1 := by
  simp [viscoelasticPdeCLM]; ring

/-- Scalar 3-jet PDE residual `u_{tt} - a(u_{xxt} + u_{yyt}) - b(u_{xx} + u_{yy}) - f`
on `JetPoint 3 2 3`. -/
def viscoelasticPde (a b : ℝ) (w : JetPoint 3 2 3) : ℝ :=
  viscoelasticPdeCLM a b w

/-- Defining equality `viscoelasticPde a b w = viscoelasticPdeCLM a b w`. -/
theorem viscoelasticPde_def (a b : ℝ) (w : JetPoint 3 2 3) :
    viscoelasticPde a b w = viscoelasticPdeCLM a b w := rfl

/-- Point-free equality `viscoelasticPde a b = viscoelasticPdeCLM a b`. -/
theorem viscoelasticPde_eq_clm (a b : ℝ) :
    viscoelasticPde a b = viscoelasticPdeCLM a b := rfl

@[simp] theorem viscoelasticPde_apply (a b : ℝ) (w : JetPoint 3 2 3) :
    viscoelasticPde a b w =
      w.2 (idxTT.castLe (by norm_num)) 0 - a * (w.2 idxXXT 0 + w.2 idxYYT 0) -
        b * (w.2 idxXX3 0 + w.2 idxYY3 0) - w.2 0 1 := by
  simp [viscoelasticPde_def]

/-- Coordinate-derivative PDE residual `u_{tt} - a(u_{xxt} + u_{yyt}) - b(u_{xx} + u_{yy}) - f`
for scalar functions `u, f : (Fin 3 → ℝ) → ℝ` at `p = (x, y, t)`. -/
noncomputable def viscoelasticResidual (a b : ℝ) (u f : (Fin 3 → ℝ) → ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ mTT u p -
    a * (MultiIndex.iteratedCoordDeriv ℝ mXXT u p + MultiIndex.iteratedCoordDeriv ℝ mYYT u p) -
    b * (MultiIndex.iteratedCoordDeriv ℝ mXX u p + MultiIndex.iteratedCoordDeriv ℝ mYY u p) -
    f p

/-- Defining coordinate-derivative formula for `viscoelasticResidual`. -/
theorem viscoelasticResidual_def (a b : ℝ) (u f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b u f p =
      MultiIndex.iteratedCoordDeriv ℝ mTT u p -
        a * (MultiIndex.iteratedCoordDeriv ℝ mXXT u p +
          MultiIndex.iteratedCoordDeriv ℝ mYYT u p) -
        b * (MultiIndex.iteratedCoordDeriv ℝ mXX u p +
          MultiIndex.iteratedCoordDeriv ℝ mYY u p) -
        f p := rfl

/-- Solution predicate for the 2D viscoelastic PDE `u_{tt} - a ∂_t Δu - b Δu = f`. -/
def IsViscoelasticSolution (a b : ℝ) (u f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ p, viscoelasticResidual a b u f p = 0

/-- Characterization of `IsViscoelasticSolution`. -/
theorem isViscoelasticSolution_iff (a b : ℝ) (u f : (Fin 3 → ℝ) → ℝ) :
    IsViscoelasticSolution a b u f ↔ ∀ p, viscoelasticResidual a b u f p = 0 := Iff.rfl

/-- Evaluating `viscoelasticPde a b` along the 3-jet lift of `(u, f)` recovers
`viscoelasticResidual a b u f`. -/
theorem viscoelasticPde_jetLift (a b : ℝ) (u f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticPde a b (jetLift 3 2 3 (fun q ↦ ![u q, f q]) p) =
      viscoelasticResidual a b u f p := by
  simp [viscoelasticResidual_def]

/-- Equivalence between `IsViscoelasticSolution` and vanishing of `viscoelasticPde` on the
3-jet prolongation `jetLift 3 2 3`. -/
theorem isViscoelasticSolution_iff_viscoelasticPde_jetLift (a b : ℝ)
    (u f : (Fin 3 → ℝ) → ℝ) :
    IsViscoelasticSolution a b u f ↔
      ∀ p, viscoelasticPde a b (jetLift 3 2 3 (fun q ↦ ![u q, f q]) p) = 0 := by
  simp_rw [isViscoelasticSolution_iff, viscoelasticPde_jetLift]

/-- Third-order prolongation action of any point vector field `V` on `viscoelasticPde a b`. -/
theorem prolongAction_viscoelasticPde (a b : ℝ) (V : PdePointVectorField 3 2)
    (w : JetPoint 3 2 3) :
    V.prolongAction 3 (viscoelasticPde a b) w =
      V.prolongCoeff 3 w (idxTT.castLe (by norm_num)) 0 -
        a * (V.prolongCoeff 3 w idxXXT 0 + V.prolongCoeff 3 w idxYYT 0) -
        b * (V.prolongCoeff 3 w idxXX3 0 + V.prolongCoeff 3 w idxYY3 0) -
        V.phi w.1 (w.2 0) 1 := by
  rw [PdePointVectorField.prolongAction_def, viscoelasticPde_eq_clm,
    (viscoelasticPdeCLM a b).fderiv]
  simp

/-- Expanded third-order prolongation action of a `C^3` point vector field `V` on
`viscoelasticPde a b`, substituting `prolong2Coeff_eq` and `prolong3Coeff_eq`. -/
theorem prolongAction_viscoelasticPde_eq (a b : ℝ) (V : PdePointVectorField 3 2)
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (w : JetPoint 3 2 3) :
    V.prolongAction 3 (viscoelasticPde a b) w =
      (totalDeriv 2 (totalDeriv 2 (liftBase (fun p ↦ V.phi p.1 p.2 0)))
          (truncJet (Nat.le_succ 2) w) -
        ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 (JetMultiIndex.single k) 0 *
          totalDeriv 2 (totalDeriv 2 (liftBase (fun p ↦ V.xi p.1 p.2 k)))
            (truncJet (Nat.le_succ 2) w) -
        ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 ((JetMultiIndex.single k).addSingle 2) 0 *
          totalDeriv 2 (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ 2) w) -
        ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 ((JetMultiIndex.single 2).addSingle k) 0 *
          totalDeriv 2 (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ 2) w)) -
      a * ((totalDeriv 2 (totalDeriv 0 (totalDeriv 0
            (liftBase (fun p ↦ V.phi p.1 p.2 0)))) w -
          ∑ k : Fin 3, w.2 (JetMultiIndex.single k) 0 *
            totalDeriv 2 (totalDeriv 0 (totalDeriv 0
              (liftBase (fun p ↦ V.xi p.1 p.2 k)))) w -
          ∑ k : Fin 3, w.2 ((JetMultiIndex.single k).addSingle 2) 0 *
            totalDeriv 0 (totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
          ∑ k : Fin 3, w.2 ((JetMultiIndex.single k).addSingle 0) 0 *
            totalDeriv 2 (totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
          ∑ k : Fin 3, w.2 ((JetMultiIndex.single 0).addSingle k) 0 *
            totalDeriv 2 (totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
          ∑ k : Fin 3, w.2 (((JetMultiIndex.single k).addSingle 0).addSingle 2) 0 *
            totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
          ∑ k : Fin 3, w.2 (((JetMultiIndex.single 0).addSingle k).addSingle 2) 0 *
            totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
          ∑ k : Fin 3, w.2 (((JetMultiIndex.single 0).addSingle 0).addSingle k) 0 *
            totalDeriv 2 (liftBase (fun p ↦ V.xi p.1 p.2 k)) w) +
        (totalDeriv 2 (totalDeriv 1 (totalDeriv 1
            (liftBase (fun p ↦ V.phi p.1 p.2 0)))) w -
          ∑ k : Fin 3, w.2 (JetMultiIndex.single k) 0 *
            totalDeriv 2 (totalDeriv 1 (totalDeriv 1
              (liftBase (fun p ↦ V.xi p.1 p.2 k)))) w -
          ∑ k : Fin 3, w.2 ((JetMultiIndex.single k).addSingle 2) 0 *
            totalDeriv 1 (totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
          ∑ k : Fin 3, w.2 ((JetMultiIndex.single k).addSingle 1) 0 *
            totalDeriv 2 (totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
          ∑ k : Fin 3, w.2 ((JetMultiIndex.single 1).addSingle k) 0 *
            totalDeriv 2 (totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
          ∑ k : Fin 3, w.2 (((JetMultiIndex.single k).addSingle 1).addSingle 2) 0 *
            totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
          ∑ k : Fin 3, w.2 (((JetMultiIndex.single 1).addSingle k).addSingle 2) 0 *
            totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
          ∑ k : Fin 3, w.2 (((JetMultiIndex.single 1).addSingle 1).addSingle k) 0 *
            totalDeriv 2 (liftBase (fun p ↦ V.xi p.1 p.2 k)) w)) -
      b * ((totalDeriv 0 (totalDeriv 0 (liftBase (fun p ↦ V.phi p.1 p.2 0)))
            (truncJet (Nat.le_succ 2) w) -
          ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 (JetMultiIndex.single k) 0 *
            totalDeriv 0 (totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k)))
              (truncJet (Nat.le_succ 2) w) -
          ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 ((JetMultiIndex.single k).addSingle 0) 0 *
            totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ 2) w) -
          ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 ((JetMultiIndex.single 0).addSingle k) 0 *
            totalDeriv 0 (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ 2) w)) +
        (totalDeriv 1 (totalDeriv 1 (liftBase (fun p ↦ V.phi p.1 p.2 0)))
            (truncJet (Nat.le_succ 2) w) -
          ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 (JetMultiIndex.single k) 0 *
            totalDeriv 1 (totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k)))
              (truncJet (Nat.le_succ 2) w) -
          ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 ((JetMultiIndex.single k).addSingle 1) 0 *
            totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ 2) w) -
          ∑ k : Fin 3, (truncJet (Nat.le_succ 2) w).2 ((JetMultiIndex.single 1).addSingle k) 0 *
            totalDeriv 1 (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ 2) w))) -
      V.phi w.1 (w.2 0) 1 := by
  have hxi2 := hxi.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hphi2 := hphi.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  rw [prolongAction_viscoelasticPde, idxXX3_eq, idxYY3_eq,
    V.prolongCoeff_castLe (r := 2) (s := 3) (by norm_num) w idxTT 0,
    V.prolongCoeff_castLe (r := 2) (s := 3) (by norm_num) w idxXX 0,
    V.prolongCoeff_castLe (r := 2) (s := 3) (by norm_num) w idxYY 0,
    idxXX_eq, idxYY_eq, idxTT_eq, idxXXT_eq, idxYYT_eq,
    V.prolong2Coeff_eq hxi2 hphi2 _ 2 2 0, V.prolong2Coeff_eq hxi2 hphi2 _ 0 0 0,
    V.prolong2Coeff_eq hxi2 hphi2 _ 1 1 0, V.prolong3Coeff_eq hxi hphi _ 0 0 2 0,
    V.prolong3Coeff_eq hxi hphi _ 1 1 2 0]

end MultiIndicesAndPde

/-! ### 2. Infinitesimal symmetry generators and Table 1 Lie brackets -/

section GeneratorsAndSymmetries

/-- Spatial `x`-translation generator `X₁ = ∂_x`. -/
def genX1 : PdePointVectorField 3 2 := PdePointVectorField.indepBasis 0

/-- Spatial `y`-translation generator `X₂ = ∂_y`. -/
def genX2 : PdePointVectorField 3 2 := PdePointVectorField.indepBasis 1

/-- Time-translation generator `X₃ = ∂_t`. -/
def genX3 : PdePointVectorField 3 2 := PdePointVectorField.indepBasis 2

/-- Spatial rotation generator `X₄ = y ∂_x - x ∂_y`. -/
def genX4 : PdePointVectorField 3 2 := ⟨fun p _ ↦ ![p 1, -p 0, 0], fun _ _ ↦ 0⟩

/-- Simultaneous dependent-variable scaling generator `X₅ = u ∂_u + f ∂_f`. -/
def genX5 : PdePointVectorField 3 2 := ⟨fun _ _ ↦ 0, fun _ uf ↦ uf⟩

/-- Printed pure-`u` vertical generator `X_α = α ∂_u` for a function `α(x, y, t)`. -/
def genXAlpha (α : (Fin 3 → ℝ) → ℝ) : PdePointVectorField 3 2 :=
  ⟨fun _ _ ↦ 0, fun p _ ↦ ![α p, 0]⟩

/-- Repaired superposition generator `X_{F₂} = F₂ ∂_u + L(F₂) ∂_f`, where `L(F₂)` is the
homogeneous viscoelastic residual `viscoelasticResidual a b F₂ 0`. -/
noncomputable def genF2 (a b : ℝ) (F₂ : (Fin 3 → ℝ) → ℝ) : PdePointVectorField 3 2 :=
  ⟨fun _ _ ↦ 0, fun p _ ↦ ![F₂ p, viscoelasticResidual a b F₂ 0 p]⟩

section GeneratorSimp

variable (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (α : (Fin 3 → ℝ) → ℝ) (a b : ℝ)

@[simp] theorem genX1_xi : genX1.xi p uf = Pi.single 0 1 := rfl
@[simp] theorem genX1_phi : genX1.phi p uf = 0 := rfl
@[simp] theorem genX2_xi : genX2.xi p uf = Pi.single 1 1 := rfl
@[simp] theorem genX2_phi : genX2.phi p uf = 0 := rfl
@[simp] theorem genX3_xi : genX3.xi p uf = Pi.single 2 1 := rfl
@[simp] theorem genX3_phi : genX3.phi p uf = 0 := rfl
@[simp] theorem genX4_xi_zero : genX4.xi p uf 0 = p 1 := rfl
@[simp] theorem genX4_xi_one : genX4.xi p uf 1 = -p 0 := rfl
@[simp] theorem genX4_xi_two : genX4.xi p uf 2 = 0 := rfl
@[simp] theorem genX4_phi : genX4.phi p uf = 0 := rfl
@[simp] theorem genX5_xi : genX5.xi p uf = 0 := rfl
@[simp] theorem genX5_phi : genX5.phi p uf = uf := rfl
@[simp] theorem genXAlpha_xi : (genXAlpha α).xi p uf = 0 := rfl
@[simp] theorem genXAlpha_phi_zero : (genXAlpha α).phi p uf 0 = α p := rfl
@[simp] theorem genXAlpha_phi_one : (genXAlpha α).phi p uf 1 = 0 := rfl
@[simp] theorem genF2_xi : (genF2 a b α).xi p uf = 0 := rfl
@[simp] theorem genF2_phi_zero : (genF2 a b α).phi p uf 0 = α p := rfl
@[simp] theorem genF2_phi_one : (genF2 a b α).phi p uf 1 = viscoelasticResidual a b α 0 p := rfl

end GeneratorSimp

private lemma totalDeriv_liftBase_clm {r : ℕ} (i : Fin 3)
    (L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : JetPoint 3 2 (r + 1)) :
    totalDeriv i (liftBase (r := r) L) w = L (Pi.single i 1, w.2 (JetMultiIndex.single i)) := by
  rw [totalDeriv_liftBase i L.differentiableAt, L.fderiv]

private lemma totalDeriv2_liftBase_clm {r : ℕ} (i j : Fin 3)
    (L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : JetPoint 3 2 (r + 2)) :
    totalDeriv j (totalDeriv i (liftBase (r := r) L)) w =
      L (0, w.2 ((JetMultiIndex.single i).addSingle j)) := by
  rw [totalDeriv_totalDeriv_liftBase j i L.contDiff.contDiffAt,
    show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp

private lemma totalDeriv3_liftBase_clm {r : ℕ} (i j l : Fin 3)
    (L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : JetPoint 3 2 (r + 3)) :
    totalDeriv l (totalDeriv j (totalDeriv i (liftBase (r := r) L))) w =
      L (0, w.2 (((JetMultiIndex.single i).addSingle j).addSingle l)) := by
  rw [totalDeriv_totalDeriv_totalDeriv_liftBase l j i L.contDiff.contDiffAt,
    show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp

private lemma totalDeriv_comp_fst {r : ℕ} (i : Fin 3) {g : (Fin 3 → ℝ) → ℝ}
    {w : JetPoint 3 2 (r + 1)} (hg : DifferentiableAt ℝ g w.1) :
    totalDeriv i (fun z : JetPoint 3 2 r ↦ g z.1) w = MultiIndex.coordDeriv ℝ i g w.1 := by
  rw [totalDeriv_def]
  have hf : HasFDerivAt (fun z : JetPoint 3 2 r ↦ g z.1)
      ((fderiv ℝ g w.1).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _))
      (truncJet (Nat.le_succ r) w) :=
    hg.hasFDerivAt.comp (truncJet (Nat.le_succ r) w) hasFDerivAt_fst
  rw [hf.fderiv, comp_apply, coe_fst', MultiIndex.coordDeriv_apply]

private lemma contDiff_coordDeriv {k : ℕ∞ω} (i : Fin 3) {g : (Fin 3 → ℝ) → ℝ}
    (hg : ContDiff ℝ (k + 1) g) : ContDiff ℝ k (MultiIndex.coordDeriv ℝ i g) := by
  have hfun : MultiIndex.coordDeriv ℝ i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) := rfl
  rw [hfun]
  exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

private lemma totalDeriv2_liftBase_fst {r : ℕ} (i : Fin 3) {g : (Fin 3 → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (w : JetPoint 3 2 (r + 2)) :
    totalDeriv i (totalDeriv i (liftBase (r := r) (fun p ↦ g p.1))) w =
      MultiIndex.iteratedCoordDeriv ℝ (Pi.single i 1 + Pi.single i 1) g w.1 := by
  have h1 : totalDeriv i (liftBase (r := r) (fun p ↦ g p.1)) =
      fun z : JetPoint 3 2 (r + 1) ↦ MultiIndex.coordDeriv ℝ i g z.1 := by
    funext z
    exact totalDeriv_comp_fst i ((hg.of_le (by norm_num)).differentiable one_ne_zero z.1)
  have hg1 : ContDiff ℝ 1 (MultiIndex.coordDeriv ℝ i g) := contDiff_coordDeriv i hg
  rw [h1, totalDeriv_comp_fst i (hg1.differentiable one_ne_zero w.1)]
  have hdeg : MultiIndex.degree (Pi.single i 1 : MultiIndex 3) + 1 ≤ 2 := by
    simp [MultiIndex.degree_single]
  have hstep2 := iteratedCoordDeriv_add_single (Pi.single i 1) i
    (hg.of_le (by exact_mod_cast hdeg)) w.1
  have hfun : MultiIndex.iteratedCoordDeriv ℝ (Pi.single i 1) g = MultiIndex.coordDeriv ℝ i g := by
    funext x
    rw [← zero_add (Pi.single i 1), iteratedCoordDeriv_add_single 0 i (hg.of_le (by norm_num))]
    simp
  rw [hfun] at hstep2
  exact hstep2.symm

private lemma totalDeriv3_liftBase_fst {r : ℕ} (i : Fin 3) {g : (Fin 3 → ℝ) → ℝ}
    (hg : ContDiff ℝ 3 g) (w : JetPoint 3 2 (r + 3)) :
    totalDeriv 2 (totalDeriv i (totalDeriv i (liftBase (r := r) (fun p ↦ g p.1)))) w =
      MultiIndex.iteratedCoordDeriv ℝ ((Pi.single i 1 + Pi.single i 1) + Pi.single 2 1) g w.1 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have h2 : totalDeriv i (totalDeriv i (liftBase (r := r) (fun p ↦ g p.1))) =
      fun z : JetPoint 3 2 (r + 2) ↦
        MultiIndex.iteratedCoordDeriv ℝ (Pi.single i 1 + Pi.single i 1) g z.1 := by
    funext z; exact totalDeriv2_liftBase_fst i hg2 z
  have hdeg2 : MultiIndex.degree (Pi.single i 1 + Pi.single i 1 : MultiIndex 3) + 1 = 3 := by
    simp [MultiIndex.degree_single]
  have hcd : ContDiff ℝ 1 (MultiIndex.iteratedCoordDeriv ℝ (Pi.single i 1 + Pi.single i 1) g) :=
    contDiff_iteratedCoordDeriv hg _ (by simp [MultiIndex.degree_single]; norm_num)
  rw [h2, totalDeriv_comp_fst 2 (hcd.differentiable one_ne_zero w.1),
    ← iteratedCoordDeriv_add_single _ 2 (hg.of_le (by exact_mod_cast hdeg2.le))]

private lemma isPdePointSymmetryOn_const_indep (a b : ℝ) {c : Fin 3 → ℝ}
    (V : PdePointVectorField 3 2) (hxi : ∀ p uf, V.xi p uf = c) (hphi : ∀ p uf, V.phi p uf = 0) :
    IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b) := by
  intro w _ _
  have hxi_eq : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2) = fun _ ↦ c :=
    funext fun p ↦ hxi p.1 p.2
  have hphi_eq : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2) = fun _ ↦ 0 :=
    funext fun p ↦ hphi p.1 p.2
  have hxic : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2) := by
    rw [hxi_eq]; exact contDiff_const
  have hphic : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2) := by
    rw [hphi_eq]; exact contDiff_const
  have hxi_f : ∀ k : Fin 3,
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2 k) = fun _ ↦ c k := fun k ↦ by
    funext p; rw [hxi]
  rw [prolongAction_viscoelasticPde_eq a b V hxic hphic]
  simp [hxi_f, hphi, liftBase_const_fun, totalDeriv_const_fun]

/-- `X₁ = ∂_x` is an infinitesimal Lie point symmetry of the 2D viscoelastic PDE. -/
theorem isPdePointSymmetryOn_genX1 (a b : ℝ) :
    IsPdePointSymmetryOn Set.univ genX1 3 (viscoelasticPde a b) :=
  isPdePointSymmetryOn_const_indep a b genX1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `X₂ = ∂_y` is an infinitesimal Lie point symmetry of the 2D viscoelastic PDE. -/
theorem isPdePointSymmetryOn_genX2 (a b : ℝ) :
    IsPdePointSymmetryOn Set.univ genX2 3 (viscoelasticPde a b) :=
  isPdePointSymmetryOn_const_indep a b genX2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `X₃ = ∂_t` is an infinitesimal Lie point symmetry of the 2D viscoelastic PDE. -/
theorem isPdePointSymmetryOn_genX3 (a b : ℝ) :
    IsPdePointSymmetryOn Set.univ genX3 3 (viscoelasticPde a b) :=
  isPdePointSymmetryOn_const_indep a b genX3 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable def xCoordCLM (k : Fin 3) : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)

private noncomputable def uCoordCLM (α : Fin 2) : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)

private lemma contDiff_genX4_xi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.xi p.1 p.2) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (xCoordCLM 1).contDiff
  · exact (-xCoordCLM 0).contDiff
  · exact contDiff_const

private lemma contDiff_genX5_phi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX5.phi p.1 p.2) :=
  (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).contDiff

/-- `X₄ = y ∂_x - x ∂_y` is an infinitesimal Lie point symmetry of the 2D viscoelastic PDE. -/
theorem isPdePointSymmetryOn_genX4 (a b : ℝ) :
    IsPdePointSymmetryOn Set.univ genX4 3 (viscoelasticPde a b) := by
  intro w _ _
  have hxi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.xi p.1 p.2 0) = ⇑(xCoordCLM 1) := rfl
  have hxi1 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.xi p.1 p.2 1) = ⇑(-xCoordCLM 0) :=
    rfl
  have hxi2 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.xi p.1 p.2 2) =
      ⇑(0 : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) := rfl
  have hphi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.phi p.1 p.2 0) = 0 := rfl
  rw [prolongAction_viscoelasticPde_eq a b genX4 contDiff_genX4_xi contDiff_const,
    hphi0, liftBase_zero_fun]
  simp only [Fin.sum_univ_three, hxi0, hxi1, hxi2,
    totalDeriv_liftBase_clm, totalDeriv2_liftBase_clm, totalDeriv3_liftBase_clm,
    totalDeriv_const_fun]
  have h10 : ((JetMultiIndex.single (m := 3) (r := 1) 1).addSingle 0) =
      (JetMultiIndex.single 0).addSingle 1 := by ext k; fin_cases k <;> simp
  simp only [xCoordCLM, neg_apply, comp_apply, coe_fst', proj_apply, Pi.single_apply,
    Fin.isValue, neg_zero, sub_zero, zero_sub, mul_zero, add_zero, zero_add, h10,
    genX4_phi, Pi.zero_apply]
  norm_num
  ring

/-- `X₅ = u ∂_u + f ∂_f` is an infinitesimal Lie point symmetry of the 2D viscoelastic PDE. -/
theorem isPdePointSymmetryOn_genX5 (a b : ℝ) :
    IsPdePointSymmetryOn Set.univ genX5 3 (viscoelasticPde a b) := by
  intro w _ hw
  have hphi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX5.phi p.1 p.2 0) = ⇑(uCoordCLM 0) := rfl
  have hxi : ∀ k : Fin 3, (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX5.xi p.1 p.2 k) = 0 :=
    fun _ ↦ rfl
  have hXXT : idxXX.addSingle 2 = idxXXT := rfl
  have hYYT : idxYY.addSingle 2 = idxYYT := rfl
  rw [prolongAction_viscoelasticPde_eq a b genX5 contDiff_const contDiff_genX5_phi, hphi0]
  simp only [hxi, liftBase_zero_fun, totalDeriv_const_fun, mul_zero, Finset.sum_const_zero,
    sub_zero, totalDeriv2_liftBase_clm, totalDeriv3_liftBase_clm, uCoordCLM, comp_apply,
    coe_snd', proj_apply, truncJet_snd_apply, JetMultiIndex.castLe_addSingle,
    JetMultiIndex.castLe_single, ← idxXX_eq, ← idxYY_eq, ← idxTT_eq, ← idxXX3_eq, ← idxYY3_eq,
    hXXT, hYYT, genX5_phi]
  rw [viscoelasticPde_apply] at hw
  exact hw

private lemma contDiff_genXAlpha_phi {α : (Fin 3 → ℝ) → ℝ} (hα : ContDiff ℝ 3 α) :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (genXAlpha α).phi p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hα.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).contDiff
  · exact contDiff_const

private lemma mXX_eq_single_add :
    (Pi.single 0 1 + Pi.single 0 1 : MultiIndex 3) = mXX := by
  ext i; fin_cases i <;> simp

private lemma mYY_eq_single_add :
    (Pi.single 1 1 + Pi.single 1 1 : MultiIndex 3) = mYY := by
  ext i; fin_cases i <;> simp

private lemma mTT_eq_single_add :
    (Pi.single 2 1 + Pi.single 2 1 : MultiIndex 3) = mTT := by
  ext i; fin_cases i <;> simp

private lemma mXXT_eq_mXX_add : (mXX + Pi.single 2 1 : MultiIndex 3) = mXXT := by
  ext i; fin_cases i <;> simp

private lemma mYYT_eq_mYY_add : (mYY + Pi.single 2 1 : MultiIndex 3) = mYYT := by
  ext i; fin_cases i <;> simp

/-- Exact formula for the 3rd-order prolongation action of `genXAlpha α` on
`viscoelasticPde a b`: it equals `viscoelasticResidual a b α 0 w.1` everywhere on `J^3`. -/
theorem prolongAction_genXAlpha (a b : ℝ) {α : (Fin 3 → ℝ) → ℝ} (hα : ContDiff ℝ 3 α)
    (w : JetPoint 3 2 3) :
    (genXAlpha α).prolongAction 3 (viscoelasticPde a b) w = viscoelasticResidual a b α 0 w.1 := by
  have hphi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (genXAlpha α).phi p.1 p.2 0) =
      fun p ↦ α p.1 := rfl
  have hxi : ∀ k : Fin 3,
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (genXAlpha α).xi p.1 p.2 k) = 0 :=
    fun _ ↦ rfl
  rw [prolongAction_viscoelasticPde_eq a b (genXAlpha α) contDiff_const (contDiff_genXAlpha_phi hα),
    hphi0]
  simp only [hxi, liftBase_zero_fun, totalDeriv_const_fun, mul_zero, Finset.sum_const_zero,
    sub_zero, totalDeriv2_liftBase_fst _ (hα.of_le (by norm_num)),
    totalDeriv3_liftBase_fst _ hα, truncJet_fst, mXX_eq_single_add, mYY_eq_single_add,
    mTT_eq_single_add, mXXT_eq_mXX_add, mYYT_eq_mYY_add, genXAlpha_phi_one,
    viscoelasticResidual_def, Pi.zero_apply]

/-- Necessary and sufficient condition for `X_α = α ∂_u` to be an on-shell Lie point symmetry of
the 2D viscoelastic PDE: `α` must solve the homogeneous 2D viscoelastic equation. -/
theorem isPdePointSymmetryOn_genXAlpha_iff (a b : ℝ) {α : (Fin 3 → ℝ) → ℝ}
    (hα : ContDiff ℝ 3 α) :
    IsPdePointSymmetryOn Set.univ (genXAlpha α) 3 (viscoelasticPde a b) ↔
      IsViscoelasticSolution a b α 0 := by
  constructor
  · intro h p
    have hw : viscoelasticPde a b (p, 0) = 0 := by simp
    have hact := h (p, 0) (Set.mem_univ _) hw
    rwa [prolongAction_genXAlpha a b hα (p, 0)] at hact
  · intro h w _ _
    rw [prolongAction_genXAlpha a b hα w]
    exact h w.1

private lemma coordDeriv_t_sq (i : Fin 3) :
    MultiIndex.coordDeriv ℝ i (fun p : Fin 3 → ℝ ↦ p 2 ^ 2) =
      if i = 2 then (fun p ↦ 2 * p 2) else (fun _ ↦ 0) := by
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hder : ∀ p : Fin 3 → ℝ, HasFDerivAt (fun q ↦ q 2 ^ 2) ((2 * p 2) • p2) p := fun p ↦ by
    have hm := (p2.hasFDerivAt (x := p)).fun_mul (p2.hasFDerivAt (x := p))
    have hsq : (fun q : Fin 3 → ℝ ↦ p2 q * p2 q) = fun q ↦ q 2 ^ 2 :=
      funext fun q ↦ (pow_two _).symm
    have hclm : p2 p • p2 + p2 p • p2 = (2 * p 2) • p2 := by
      ext v; simp [p2, two_mul, add_mul]
    simpa [hsq, hclm] using hm
  ext p
  rw [MultiIndex.coordDeriv_apply, (hder p).fderiv]
  by_cases hi : i = 2
  · subst hi; simp [p2]
  · simp [hi, p2]

/-- Smooth counterexample showing `X_α = α ∂_u` fails to be a symmetry when `α(x, y, t) = t²`. -/
theorem not_isPdePointSymmetryOn_genXAlpha_t_sq (a b : ℝ) :
    ¬ IsPdePointSymmetryOn Set.univ (genXAlpha fun p ↦ p 2 ^ 2) 3 (viscoelasticPde a b) := by
  let α : (Fin 3 → ℝ) → ℝ := fun p ↦ p 2 ^ 2
  have hα : ContDiff ℝ 3 α :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff (n := ⊤).pow 2).of_le
      (by norm_num)
  rw [isPdePointSymmetryOn_genXAlpha_iff a b hα]
  intro h
  have h0 := h 0
  have h2f : (fun p : Fin 3 → ℝ ↦ 2 * p 2) =
      ⇑((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) := rfl
  have hcd2 : ∀ i : Fin 3, MultiIndex.coordDeriv ℝ i (fun p : Fin 3 → ℝ ↦ 2 * p 2) =
      if i = 2 then (fun _ ↦ (2 : ℝ)) else (0 : (Fin 3 → ℝ) → ℝ) := fun i ↦ by
    ext p; rw [MultiIndex.coordDeriv_apply, h2f, ContinuousLinearMap.fderiv]
    by_cases hi : i = 2 <;> simp [hi]
  have hd2 : ∀ i : Fin 3, (MultiIndex.coordDeriv ℝ i)^[2] α =
      if i = 2 then (fun _ ↦ 2) else (fun _ ↦ 0) := fun i ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one, coordDeriv_t_sq i]
    split_ifs with hi
    · subst hi; simp [hcd2 2]
    · ext p; simp
  have hmXX : MultiIndex.iteratedCoordDeriv ℝ mXX α 0 = 0 := by
    rw [MultiIndex.iteratedCoordDeriv_def]; simp [List.finRange_succ, mXX, hd2 0]
  have hmYY : MultiIndex.iteratedCoordDeriv ℝ mYY α 0 = 0 := by
    rw [MultiIndex.iteratedCoordDeriv_def]; simp [List.finRange_succ, mYY, hd2 1]
  have hmTT : MultiIndex.iteratedCoordDeriv ℝ mTT α 0 = 2 := by
    rw [MultiIndex.iteratedCoordDeriv_def]; simp [List.finRange_succ, mTT, hd2 2]
  have hmXXT : MultiIndex.iteratedCoordDeriv ℝ mXXT α 0 = 0 := by
    rw [MultiIndex.iteratedCoordDeriv_def]; dsimp only [α]
    simp [List.finRange_succ, mXXT, Function.iterate_succ_apply', coordDeriv_t_sq 2, hcd2 0]
  have hmYYT : MultiIndex.iteratedCoordDeriv ℝ mYYT α 0 = 0 := by
    rw [MultiIndex.iteratedCoordDeriv_def]; dsimp only [α]
    simp [List.finRange_succ, mYYT, Function.iterate_succ_apply', coordDeriv_t_sq 2, hcd2 1]
  rw [viscoelasticResidual_def, hmXX, hmYY, hmTT, hmXXT, hmYYT] at h0
  norm_num at h0

private lemma prolongCoeff_add_genF2_eq (V : PdePointVectorField 3 2) (a b : ℝ)
    (F₂ : (Fin 3 → ℝ) → ℝ) (w : JetPoint 3 2 3) (J : JetMultiIndex 3 3) :
    (V + genF2 a b F₂).prolongCoeff 3 w J 0 =
      (V + genXAlpha F₂).prolongCoeff 3 w J 0 := rfl

private lemma prolongAction_add_genF2 (V : PdePointVectorField 3 2) (a b : ℝ)
    {F₂ : (Fin 3 → ℝ) → ℝ} (hF₂ : ContDiff ℝ 3 F₂)
    (hVxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hVphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (w : JetPoint 3 2 3) :
    (V + genF2 a b F₂).prolongAction 3 (viscoelasticPde a b) w =
      V.prolongAction 3 (viscoelasticPde a b) w := by
  rw [prolongAction_viscoelasticPde, prolongAction_viscoelasticPde]
  simp only [prolongCoeff_add_genF2_eq]
  rw [PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi hF₂)]
  have hact := prolongAction_genXAlpha a b hF₂ w
  rw [prolongAction_viscoelasticPde] at hact
  simp only [genXAlpha_phi_one, sub_zero] at hact
  simp only [PdePointVectorField.add_phi, Pi.add_apply, genF2_phi_one]
  linear_combination hact

/-- The superposition generator `X_{F₂} = F₂ ∂_u + L(F₂) ∂_f` is an infinitesimal Lie point
symmetry of the 2D viscoelastic PDE for every `C^3` function `F₂ : (Fin 3 → ℝ) → ℝ`. -/
theorem isPdePointSymmetryOn_genF2 (a b : ℝ) {F₂ : (Fin 3 → ℝ) → ℝ} (hF₂ : ContDiff ℝ 3 F₂) :
    IsPdePointSymmetryOn Set.univ (genF2 a b F₂) 3 (viscoelasticPde a b) := by
  intro w _ _
  have h0 := prolongAction_add_genF2 0 a b hF₂ contDiff_const contDiff_const w
  simpa using h0

/-- Every linear combination `c₁ X₁ + c₂ X₂ + c₃ X₃ + c₄ X₄ + c₅ X₅ + X_{F₂}` (with `F₂` of
class `C^3`) is an on-shell Lie point symmetry of the 2D viscoelastic PDE. -/
theorem isPdePointSymmetryOn_linearComb (a b c₁ c₂ c₃ c₄ c₅ : ℝ) {F₂ : (Fin 3 → ℝ) → ℝ}
    (hF₂ : ContDiff ℝ 3 F₂) :
    IsPdePointSymmetryOn Set.univ
      (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂)
      3 (viscoelasticPde a b) := by
  have h1 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₁ • genX1).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₁ • genX1).xi p.1 p.2) =
      fun _ ↦ c₁ • Pi.single 0 1 from rfl]; exact contDiff_const
  have h2 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₂ • genX2).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₂ • genX2).xi p.1 p.2) =
      fun _ ↦ c₂ • Pi.single 1 1 from rfl]; exact contDiff_const
  have h3 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₃ • genX3).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₃ • genX3).xi p.1 p.2) =
      fun _ ↦ c₃ • Pi.single 2 1 from rfl]; exact contDiff_const
  have h4 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₄ • genX4).xi p.1 p.2) :=
    contDiff_genX4_xi.const_smul c₄
  have h5 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).xi p.1 p.2) =
      fun _ ↦ 0 from funext fun _ ↦ smul_zero c₅]; exact contDiff_const
  have hp1 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₁ • genX1).phi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₁ • genX1).phi p.1 p.2) =
      fun _ ↦ 0 from funext fun _ ↦ smul_zero c₁]; exact contDiff_const
  have hp2 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₂ • genX2).phi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₂ • genX2).phi p.1 p.2) =
      fun _ ↦ 0 from funext fun _ ↦ smul_zero c₂]; exact contDiff_const
  have hp3 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₃ • genX3).phi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₃ • genX3).phi p.1 p.2) =
      fun _ ↦ 0 from funext fun _ ↦ smul_zero c₃]; exact contDiff_const
  have hp4 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₄ • genX4).phi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₄ • genX4).phi p.1 p.2) =
      fun _ ↦ 0 from funext fun _ ↦ smul_zero c₄]; exact contDiff_const
  have hp5 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).phi p.1 p.2) :=
    contDiff_genX5_phi.const_smul c₅
  have hVsym : IsPdePointSymmetryOn Set.univ
      (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5) 3
      (viscoelasticPde a b) :=
    (((((isPdePointSymmetryOn_genX1 a b).smul c₁).add
        ((isPdePointSymmetryOn_genX2 a b).smul c₂) h1 h2 hp1 hp2).add
        ((isPdePointSymmetryOn_genX3 a b).smul c₃) (h1.add h2) h3 (hp1.add hp2) hp3).add
        ((isPdePointSymmetryOn_genX4 a b).smul c₄)
        ((h1.add h2).add h3) h4 ((hp1.add hp2).add hp3) hp4).add
        ((isPdePointSymmetryOn_genX5 a b).smul c₅)
        (((h1.add h2).add h3).add h4) h5 (((hp1.add hp2).add hp3).add hp4) hp5
  have hVxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦
      (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5).xi p.1 p.2) :=
    (((h1.add h2).add h3).add h4).add h5
  have hVphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦
      (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5).phi p.1 p.2) :=
    (((hp1.add hp2).add hp3).add hp4).add hp5
  intro w hw hΔ
  rw [prolongAction_add_genF2 _ a b hF₂ hVxi hVphi w]
  exact hVsym w hw hΔ

/-- Printed Section 2 generator corresponding to `c₁ = 1, c₂ = ⋯ = c₅ = 0, F₂ = 0` in the
printed formula `ξ¹ = c₁ y + c₂ y, ξ² = -c₁ y + c₃`, namely `y ∂_x - y ∂_y`. -/
def printedSec2Generator : PdePointVectorField 3 2 :=
  ⟨fun p _ ↦ ![p 1, -p 1, 0], fun _ _ ↦ 0⟩

private lemma contDiff_printedSec2Generator_xi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ printedSec2Generator.xi p.1 p.2) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (xCoordCLM 1).contDiff
  · exact (-xCoordCLM 1).contDiff
  · exact contDiff_const

/-- Refutation of the printed Section 2 Theorem coefficients `ξ¹ = c₁ y + c₂ y, ξ² = -c₁ y + c₃`:
for `c₁ = 1` (`y ∂_x - y ∂_y`), the 3rd prolongation action on an on-shell `3`-jet evaluates to
`2 b ≠ 0` whenever `b ≠ 0`. -/
theorem not_isPdePointSymmetryOn_printedSec2Generator {a b : ℝ} (hb : b ≠ 0) :
    ¬ IsPdePointSymmetryOn Set.univ printedSec2Generator 3 (viscoelasticPde a b) := by
  intro hsym
  let w₀ : JetPoint 3 2 3 :=
    (0, fun J α ↦ if J 0 = 0 ∧ J 1 = 2 ∧ J 2 = 0 ∧ α = 0 then 1
      else if J 0 = 0 ∧ J 1 = 0 ∧ J 2 = 0 ∧ α = 1 then -b else 0)
  have hw₀ : viscoelasticPde a b w₀ = 0 := by
    rw [viscoelasticPde_apply]
    simp [w₀]
  have hact := hsym w₀ (Set.mem_univ _) hw₀
  have hxi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ printedSec2Generator.xi p.1 p.2 0) =
      ⇑(xCoordCLM 1) := rfl
  have hxi1 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ printedSec2Generator.xi p.1 p.2 1) =
      ⇑(-xCoordCLM 1) := rfl
  have hxi2 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ printedSec2Generator.xi p.1 p.2 2) =
      ⇑(0 : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) := rfl
  have hphi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ printedSec2Generator.phi p.1 p.2 0) = 0 := rfl
  rw [prolongAction_viscoelasticPde_eq a b printedSec2Generator
      contDiff_printedSec2Generator_xi contDiff_const, hphi0, liftBase_zero_fun] at hact
  simp only [Fin.sum_univ_three, hxi0, hxi1, hxi2,
    totalDeriv_liftBase_clm, totalDeriv2_liftBase_clm, totalDeriv3_liftBase_clm,
    totalDeriv_const_fun, xCoordCLM, neg_apply, comp_apply, coe_fst', proj_apply,
    Pi.single_apply, Fin.isValue, neg_zero, zero_sub, mul_zero, add_zero,
    zero_apply, Pi.zero_apply] at hact
  have hc1 : (truncJet (Nat.le_succ 2) w₀).2 ((JetMultiIndex.single 1).addSingle 1) 0 = 1 := by
    rw [truncJet_snd_apply]; simp [w₀]
  have hc0 : (truncJet (Nat.le_succ 2) w₀).2 ((JetMultiIndex.single 0).addSingle 1) 0 = 0 := by
    rw [truncJet_snd_apply]; simp [w₀]
  have hc10 : (truncJet (Nat.le_succ 2) w₀).2 ((JetMultiIndex.single 1).addSingle 0) 0 = 0 := by
    rw [truncJet_snd_apply]; simp [w₀]
  have hc012 :
      w₀.2 (((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle 1).addSingle 2) 0 = 0 := by
    simp [w₀]
  have hc102 :
      w₀.2 (((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle 0).addSingle 2) 0 = 0 := by
    simp [w₀]
  have hc112 :
      w₀.2 (((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle 1).addSingle 2) 0 = 0 := by
    simp [w₀]
  have hphi1 : printedSec2Generator.phi w₀.1 (w₀.2 0) 1 = 0 := rfl
  rw [hc0, hc1, hc10, hc012, hc102, hc112, hphi1] at hact
  norm_num at hact
  exact hb hact

/-! #### Lie bracket relations (Table 1) -/

private lemma lieBracket_const_const {c₁ c₂ : Fin 3 → ℝ} (V W : PdePointVectorField 3 2)
    (hVxi : ∀ p u, V.xi p u = c₁) (hWxi : ∀ p u, W.xi p u = c₂)
    (hVphi : ∀ p u, V.phi p u = 0) (hWphi : ∀ p u, W.phi p u = 0) :
    V.lieBracket W = 0 := by
  ext p u i
  · have h1 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 i) = fun _ ↦ c₂ i :=
      funext fun q ↦ congrFun (hWxi q.1 q.2) i
    have h2 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 i) = fun _ ↦ c₁ i :=
      funext fun q ↦ congrFun (hVxi q.1 q.2) i
    simp [h1, h2]
  · have h1 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.phi q.1 q.2 i) = fun _ ↦ 0 :=
      funext fun q ↦ congrFun (hWphi q.1 q.2) i
    have h2 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 i) = fun _ ↦ 0 :=
      funext fun q ↦ congrFun (hVphi q.1 q.2) i
    simp [h1, h2]

private lemma lieBracket_indep_genX5 {c : Fin 3 → ℝ} (V : PdePointVectorField 3 2)
    (hVxi : ∀ p u, V.xi p u = c) (hVphi : ∀ p u, V.phi p u = 0) :
    V.lieBracket genX5 = 0 := by
  ext p u i
  · have hVx : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 i) = fun _ ↦ c i :=
      funext fun q ↦ congrFun (hVxi q.1 q.2) i
    simp [hVx]
  · simp only [PdePointVectorField.lieBracket_phi, PdePointVectorField.zero_phi, Pi.zero_apply]
    have hWphi : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX5.phi q.1 q.2 i) =
        ⇑(uCoordCLM i) := rfl
    have hVp : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 i) = fun _ ↦ 0 :=
      funext fun q ↦ congrFun (hVphi q.1 q.2) i
    rw [hWphi, hVp, PdePointVectorField.actionBase_def, (uCoordCLM i).fderiv, hVphi,
      PdePointVectorField.actionBase_const_right]
    simp [uCoordCLM]

private lemma actionBase_genX4_xi (V : PdePointVectorField 3 2) (p : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) (i : Fin 3) :
    V.actionBase (fun q ↦ genX4.xi q.1 q.2 i) p u = ![V.xi p u 1, -V.xi p u 0, 0] i := by
  rw [PdePointVectorField.actionBase_def]
  fin_cases i
  · change (fderiv ℝ ⇑(xCoordCLM 1) (p, u)) (V.xi p u, V.phi p u) = V.xi p u 1
    rw [(xCoordCLM 1).fderiv]; simp [xCoordCLM]
  · change (fderiv ℝ ⇑(-xCoordCLM 0) (p, u)) (V.xi p u, V.phi p u) = -V.xi p u 0
    rw [(-xCoordCLM 0).fderiv]; simp [xCoordCLM]
  · change (fderiv ℝ (fun _ : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (0 : ℝ)) (p, u))
        (V.xi p u, V.phi p u) = 0
    simp

private lemma lieBracket_const_genX4 {c : Fin 3 → ℝ} (V : PdePointVectorField 3 2)
    (hVxi : ∀ p u, V.xi p u = c) (hVphi : ∀ p u, V.phi p u = 0) :
    V.lieBracket genX4 = ⟨fun _ _ ↦ ![c 1, -c 0, 0], fun _ _ ↦ 0⟩ := by
  ext p u i
  · rw [PdePointVectorField.lieBracket_xi, actionBase_genX4_xi, hVxi]
    have hV : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 i) = fun _ ↦ c i :=
      funext fun q ↦ congrFun (hVxi q.1 q.2) i
    rw [hV, PdePointVectorField.actionBase_const_right, sub_zero]
  · have hV : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 i) = fun _ ↦ 0 :=
      funext fun q ↦ congrFun (hVphi q.1 q.2) i
    simp [hV, PdePointVectorField.actionBase_def]

/-- `[X₁, X₂] = 0`. -/
theorem genX1_lieBracket_genX2 : genX1.lieBracket genX2 = 0 :=
  lieBracket_const_const genX1 genX2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- `[X₁, X₃] = 0`. -/
theorem genX1_lieBracket_genX3 : genX1.lieBracket genX3 = 0 :=
  lieBracket_const_const genX1 genX3 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- `[X₂, X₃] = 0`. -/
theorem genX2_lieBracket_genX3 : genX2.lieBracket genX3 = 0 :=
  lieBracket_const_const genX2 genX3 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- `[X₁, X₄] = -X₂`. -/
theorem genX1_lieBracket_genX4 : genX1.lieBracket genX4 = -genX2 := by
  rw [lieBracket_const_genX4 genX1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  ext p u i
  · fin_cases i <;> simp
  · simp

/-- `[X₄, X₁] = X₂`. -/
theorem genX4_lieBracket_genX1 : genX4.lieBracket genX1 = genX2 := by
  rw [PdePointVectorField.lieBracket_skew, genX1_lieBracket_genX4, neg_neg]

/-- `[X₂, X₄] = X₁`. -/
theorem genX2_lieBracket_genX4 : genX2.lieBracket genX4 = genX1 := by
  rw [lieBracket_const_genX4 genX2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  ext p u i
  · fin_cases i <;> simp
  · rfl

/-- `[X₄, X₂] = -X₁`. -/
theorem genX4_lieBracket_genX2 : genX4.lieBracket genX2 = -genX1 := by
  rw [PdePointVectorField.lieBracket_skew, genX2_lieBracket_genX4]

/-- `[X₃, X₄] = 0`. -/
theorem genX3_lieBracket_genX4 : genX3.lieBracket genX4 = 0 := by
  rw [lieBracket_const_genX4 genX3 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  ext p u i
  · fin_cases i <;> simp
  · rfl

/-- `[X₁, X₅] = 0`. -/
theorem genX1_lieBracket_genX5 : genX1.lieBracket genX5 = 0 :=
  lieBracket_indep_genX5 genX1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `[X₂, X₅] = 0`. -/
theorem genX2_lieBracket_genX5 : genX2.lieBracket genX5 = 0 :=
  lieBracket_indep_genX5 genX2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `[X₃, X₅] = 0`. -/
theorem genX3_lieBracket_genX5 : genX3.lieBracket genX5 = 0 :=
  lieBracket_indep_genX5 genX3 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `[X₄, X₅] = 0`. -/
theorem genX4_lieBracket_genX5 : genX4.lieBracket genX5 = 0 := by
  ext p u i
  · rw [PdePointVectorField.lieBracket_xi, PdePointVectorField.zero_xi, Pi.zero_apply]
    have hWxi : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX5.xi q.1 q.2 i) = fun _ ↦ 0 := rfl
    rw [hWxi, PdePointVectorField.actionBase_const_right, zero_sub, actionBase_genX4_xi]
    fin_cases i <;> simp
  · simp only [PdePointVectorField.lieBracket_phi, PdePointVectorField.zero_phi, Pi.zero_apply]
    have hWphi : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX5.phi q.1 q.2 i) =
        ⇑(uCoordCLM i) := rfl
    have hVphi : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.phi q.1 q.2 i) = fun _ ↦ 0 := rfl
    rw [hWphi, hVphi, PdePointVectorField.actionBase_const_right, sub_zero,
      PdePointVectorField.actionBase_def, (uCoordCLM i).fderiv]
    simp [uCoordCLM]

/-- Complete Table 1 Lie bracket multiplication table for the 5-dimensional symmetry algebra
spanned by `genX1`, `genX2`, `genX3`, `genX4`, `genX5`. -/
theorem lieBracket_table_genX :
    (genX1.lieBracket genX2 = 0 ∧ genX1.lieBracket genX3 = 0 ∧
      genX1.lieBracket genX4 = -genX2 ∧ genX1.lieBracket genX5 = 0) ∧
    (genX2.lieBracket genX1 = 0 ∧ genX2.lieBracket genX3 = 0 ∧
      genX2.lieBracket genX4 = genX1 ∧ genX2.lieBracket genX5 = 0) ∧
    (genX3.lieBracket genX1 = 0 ∧ genX3.lieBracket genX2 = 0 ∧
      genX3.lieBracket genX4 = 0 ∧ genX3.lieBracket genX5 = 0) ∧
    (genX4.lieBracket genX1 = genX2 ∧ genX4.lieBracket genX2 = -genX1 ∧
      genX4.lieBracket genX3 = 0 ∧ genX4.lieBracket genX5 = 0) ∧
    (genX5.lieBracket genX1 = 0 ∧ genX5.lieBracket genX2 = 0 ∧
      genX5.lieBracket genX3 = 0 ∧ genX5.lieBracket genX4 = 0) := by
  refine ⟨⟨genX1_lieBracket_genX2, genX1_lieBracket_genX3,
      genX1_lieBracket_genX4, genX1_lieBracket_genX5⟩,
    ⟨?_, genX2_lieBracket_genX3, genX2_lieBracket_genX4, genX2_lieBracket_genX5⟩,
    ⟨?_, ?_, genX3_lieBracket_genX4, genX3_lieBracket_genX5⟩,
    ⟨genX4_lieBracket_genX1, genX4_lieBracket_genX2, ?_, genX4_lieBracket_genX5⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    rw [PdePointVectorField.lieBracket_skew]
    simp [genX1_lieBracket_genX2, genX1_lieBracket_genX3, genX2_lieBracket_genX3,
      genX3_lieBracket_genX4, genX1_lieBracket_genX5, genX2_lieBracket_genX5,
      genX3_lieBracket_genX5, genX4_lieBracket_genX5]

end GeneratorsAndSymmetries

/-! ### 3. Rotational flow `Φ_ε` of `X₄` and PDE invariance -/

section FlowX4

/-- One-parameter rotational flow `Φ_ε(x, y, t) = (y sin ε + x cos ε, y cos ε - x sin ε, t)`
generated by `X₄ = y ∂_x - x ∂_y`. -/
noncomputable def flowX4 (ε : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 1 * Real.sin ε + p 0 * Real.cos ε, p 1 * Real.cos ε - p 0 * Real.sin ε, p 2]

/-- Defining coordinate formula for `flowX4`. -/
theorem flowX4_def (ε : ℝ) (p : Fin 3 → ℝ) :
    flowX4 ε p =
      ![p 1 * Real.sin ε + p 0 * Real.cos ε, p 1 * Real.cos ε - p 0 * Real.sin ε, p 2] := rfl

@[simp] theorem flowX4_zero_coord (ε : ℝ) (p : Fin 3 → ℝ) :
    flowX4 ε p 0 = p 1 * Real.sin ε + p 0 * Real.cos ε := rfl

@[simp] theorem flowX4_one_coord (ε : ℝ) (p : Fin 3 → ℝ) :
    flowX4 ε p 1 = p 1 * Real.cos ε - p 0 * Real.sin ε := rfl

@[simp] theorem flowX4_two_coord (ε : ℝ) (p : Fin 3 → ℝ) :
    flowX4 ε p 2 = p 2 := rfl

/-- Identity property of `flowX4`: `Φ_0(p) = p`. -/
@[simp] theorem flowX4_zero (p : Fin 3 → ℝ) : flowX4 0 p = p := by
  ext i; fin_cases i <;> simp

/-- One-parameter group composition law: `Φ_{ε₁ + ε₂}(p) = Φ_{ε₁}(Φ_{ε₂}(p))`. -/
theorem flowX4_add (ε₁ ε₂ : ℝ) (p : Fin 3 → ℝ) :
    flowX4 (ε₁ + ε₂) p = flowX4 ε₁ (flowX4 ε₂ p) := by
  ext i; fin_cases i
  · simp [Real.sin_add, Real.cos_add]; ring
  · simp [Real.sin_add, Real.cos_add]; ring
  · simp

/-- Infinitesimal generator velocity at `ε = 0`: `d/dε|_{ε = 0} Φ_ε(p) = (y, -x, 0)`. -/
theorem hasDerivAt_flowX4_zero (p : Fin 3 → ℝ) :
    HasDerivAt (fun ε ↦ flowX4 ε p) ![p 1, -p 0, 0] 0 := by
  have hpi : ∀ i : Fin 3, HasDerivAt (fun ε ↦ flowX4 ε p i) (![p 1, -p 0, 0] i) 0 := fun i ↦ by
    fin_cases i <;> dsimp only
    · have h := ((Real.hasDerivAt_sin 0).const_mul (p 1)).fun_add
        ((Real.hasDerivAt_cos 0).const_mul (p 0))
      convert h using 1
      · rfl
      · change p 1 = _; simp [Real.sin_zero, Real.cos_zero]
    · have h := ((Real.hasDerivAt_cos 0).const_mul (p 1)).fun_sub
        ((Real.hasDerivAt_sin 0).const_mul (p 0))
      convert h using 1
      · rfl
      · change -p 0 = _; simp [Real.sin_zero, Real.cos_zero]
    · simpa using hasDerivAt_const (0 : ℝ) (p 2)
  have hf := hasFDerivAt_pi.mpr fun i ↦ (hpi i).hasFDerivAt
  convert hf.hasDerivAt
  ext i; simp

/-- Continuous linear map realizing the spatial rotation `flowX4 ε`. -/
noncomputable def flowX4CLM (ε : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => (Real.sin ε) • ContinuousLinearMap.proj 1 +
        (Real.cos ε) • ContinuousLinearMap.proj 0
    | 1 => (Real.cos ε) • ContinuousLinearMap.proj 1 -
        (Real.sin ε) • ContinuousLinearMap.proj 0
    | 2 => ContinuousLinearMap.proj 2

@[simp] theorem flowX4CLM_apply (ε : ℝ) (p : Fin 3 → ℝ) : flowX4CLM ε p = flowX4 ε p := by
  ext i; fin_cases i <;> simp [flowX4CLM, mul_comm]

private lemma flowX4CLM_single_zero (ε : ℝ) :
    flowX4CLM ε (Pi.single 0 (1 : ℝ)) =
      Real.cos ε • Pi.single 0 (1 : ℝ) - Real.sin ε • Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma flowX4CLM_single_one (ε : ℝ) :
    flowX4CLM ε (Pi.single 1 (1 : ℝ)) =
      Real.sin ε • Pi.single 0 (1 : ℝ) + Real.cos ε • Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma flowX4CLM_single_two (ε : ℝ) :
    flowX4CLM ε (Pi.single 2 (1 : ℝ)) = Pi.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma iteratedFDerivAlong_laplacian_rot {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (ε : ℝ) (q : Fin 3 → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ [flowX4CLM ε (Pi.single 0 1), flowX4CLM ε (Pi.single 0 1)] g q +
      TauCeti.iteratedFDerivAlong ℝ [flowX4CLM ε (Pi.single 1 1), flowX4CLM ε (Pi.single 1 1)]
        g q =
      TauCeti.iteratedFDerivAlong ℝ [Pi.single 0 1, Pi.single 0 1] g q +
        TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1, Pi.single 1 1] g q := by
  rw [TauCeti.iteratedFDerivAlong_cons_cons_apply hg _ _ [] (by norm_num),
    TauCeti.iteratedFDerivAlong_cons_cons_apply hg _ _ [] (by norm_num),
    TauCeti.iteratedFDerivAlong_cons_cons_apply hg _ _ [] (by norm_num),
    TauCeti.iteratedFDerivAlong_cons_cons_apply hg _ _ [] (by norm_num),
    flowX4CLM_single_zero, flowX4CLM_single_one]
  simp only [TauCeti.iteratedFDerivAlong_nil, map_sub, map_add, map_smul,
    sub_apply, add_apply, smul_apply, smul_eq_mul]
  have htrig : Real.cos ε ^ 2 + Real.sin ε ^ 2 = 1 := Real.cos_sq_add_sin_sq ε
  linear_combination
    (fderiv ℝ (fderiv ℝ g) q (Pi.single 0 1) (Pi.single 0 1) +
      fderiv ℝ (fderiv ℝ g) q (Pi.single 1 1) (Pi.single 1 1)) * htrig

/-- Rotational invariance of the 2D viscoelastic PDE residual under `flowX4 ε`:
for any `C^3` function `u`, `L(u ∘ Φ_ε) - (f ∘ Φ_ε) = (L u - f) ∘ Φ_ε`. -/
theorem viscoelasticResidual_comp_flowX4 (a b ε : ℝ) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 3 u) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (u ∘ flowX4 ε) (f ∘ flowX4 ε) p =
      viscoelasticResidual a b u f (flowX4 ε p) := by
  have heq : (flowX4 ε) = ⇑(flowX4CLM ε) := funext fun y ↦ (flowX4CLM_apply ε y).symm
  have hφ : ∀ z, HasFDerivAt (flowX4 ε) (flowX4CLM ε) z := fun z ↦ by
    rw [heq]; exact (flowX4CLM ε).hasFDerivAt
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hut : ContDiff ℝ 2 (TauCeti.iteratedFDerivAlong ℝ [Pi.single 2 (1 : ℝ)] u) :=
    hu.iteratedFDerivAlong [Pi.single 2 (1 : ℝ)] (by norm_num)
  have hmTT : MultiIndex.iteratedCoordDeriv ℝ mTT (u ∘ flowX4 ε) p =
      MultiIndex.iteratedCoordDeriv ℝ mTT u (flowX4 ε p) := by
    rw [iteratedCoordDeriv_eq_iteratedFDerivAlong, iteratedCoordDeriv_eq_iteratedFDerivAlong,
      multiIndexToList_mTT]
    dsimp only [List.map]
    change TauCeti.iteratedFDerivAlong ℝ [Pi.single 2 1, Pi.single 2 1]
        (fun z ↦ u (flowX4 ε z)) p = _
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hu [Pi.single 2 1, Pi.single 2 1]
      (by norm_num) p, List.map_cons, List.map_cons, List.map_nil, flowX4CLM_single_two]
  have hmLap :
      MultiIndex.iteratedCoordDeriv ℝ mXX (u ∘ flowX4 ε) p +
        MultiIndex.iteratedCoordDeriv ℝ mYY (u ∘ flowX4 ε) p =
      MultiIndex.iteratedCoordDeriv ℝ mXX u (flowX4 ε p) +
        MultiIndex.iteratedCoordDeriv ℝ mYY u (flowX4 ε p) := by
    rw [iteratedCoordDeriv_eq_iteratedFDerivAlong, iteratedCoordDeriv_eq_iteratedFDerivAlong,
      iteratedCoordDeriv_eq_iteratedFDerivAlong, iteratedCoordDeriv_eq_iteratedFDerivAlong,
      multiIndexToList_mXX, multiIndexToList_mYY]
    dsimp only [List.map]
    change TauCeti.iteratedFDerivAlong ℝ [Pi.single 0 1, Pi.single 0 1]
          (fun z ↦ u (flowX4 ε z)) p +
        TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1, Pi.single 1 1]
          (fun z ↦ u (flowX4 ε z)) p = _
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hu [Pi.single 0 1, Pi.single 0 1]
        (by norm_num) p,
      TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hu [Pi.single 1 1, Pi.single 1 1]
        (by norm_num) p,
      List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil]
    exact iteratedFDerivAlong_laplacian_rot hu2 ε (flowX4 ε p)
  have hmLapT :
      MultiIndex.iteratedCoordDeriv ℝ mXXT (u ∘ flowX4 ε) p +
        MultiIndex.iteratedCoordDeriv ℝ mYYT (u ∘ flowX4 ε) p =
      MultiIndex.iteratedCoordDeriv ℝ mXXT u (flowX4 ε p) +
        MultiIndex.iteratedCoordDeriv ℝ mYYT u (flowX4 ε p) := by
    rw [iteratedCoordDeriv_eq_iteratedFDerivAlong, iteratedCoordDeriv_eq_iteratedFDerivAlong,
      iteratedCoordDeriv_eq_iteratedFDerivAlong, iteratedCoordDeriv_eq_iteratedFDerivAlong,
      multiIndexToList_mXXT, multiIndexToList_mYYT]
    dsimp only [List.map]
    change TauCeti.iteratedFDerivAlong ℝ [Pi.single 0 1, Pi.single 0 1, Pi.single 2 1]
          (fun z ↦ u (flowX4 ε z)) p +
        TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1, Pi.single 1 1, Pi.single 2 1]
          (fun z ↦ u (flowX4 ε z)) p = _
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hu
        [Pi.single 0 1, Pi.single 0 1, Pi.single 2 1] (by norm_num) p,
      TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hu
        [Pi.single 1 1, Pi.single 1 1, Pi.single 2 1] (by norm_num) p,
      List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      List.map_cons, List.map_cons, List.map_cons, List.map_nil, flowX4CLM_single_two]
    have hsplit : ∀ v : Fin 3 → ℝ,
        [v, v, Pi.single 2 (1 : ℝ)] = [v, v] ++ [Pi.single 2 (1 : ℝ)] := fun _ ↦ rfl
    simp_rw [hsplit, TauCeti.iteratedFDerivAlong_append]
    exact iteratedFDerivAlong_laplacian_rot hut ε (flowX4 ε p)
  rw [viscoelasticResidual_def, viscoelasticResidual_def, hmTT, hmLap, hmLapT]; rfl

/-- If `(u, f)` with `u ∈ C^3` is a solution of the 2D viscoelastic PDE, then its pullback
`(u ∘ Φ_ε, f ∘ Φ_ε)` along the rotational flow `Φ_ε` is also a solution. -/
theorem isViscoelasticSolution_comp_flowX4 (a b ε : ℝ) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 3 u) {f : (Fin 3 → ℝ) → ℝ} (hsol : IsViscoelasticSolution a b u f) :
    IsViscoelasticSolution a b (u ∘ flowX4 ε) (f ∘ flowX4 ε) := fun p ↦ by
  rw [viscoelasticResidual_comp_flowX4 a b ε hu f p]
  exact hsol (flowX4 ε p)

end FlowX4

end Papers.arxiv_2110_06849
