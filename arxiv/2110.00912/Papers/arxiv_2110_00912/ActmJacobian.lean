module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_00912.ActmStateSpace
public import Papers.arxiv_2110_00912.ObservabilityGramian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Jacobian of the ACTM Nonlinearity and Smooth-Locus Fréchet Differentiability

Formalization of the analytical `realSign` Jacobian matrix
$\frac{\partial f}{\partial x}(x, u) \in M_{g \times n}(\mathbb{R})$ of the stacked ACTM
nonlinearity `actmNonlinMap` under standard Lean axioms, including the worked on-ramp supply
derivative across smooth and kink regimes, the open smooth locus `IsActmSmoothPoint`, exact $C^1$
and Fréchet differentiability of `actmNonlinMap` and `actmNextState` away from kinks, and
non-vacuity inside the physical operating region.

## Main declarations

- **Absolute-value derivative and `realSign` surrogate**:
  `realSign`, `realSign_def`, `realSign_zero`, `realSign_of_ne_zero`, `realSign_of_pos`,
  `realSign_of_neg`, `abs_realSign_le_one`, `hasDerivAt_abs_of_ne_zero`,
  `hasDerivAt_abs_realSign_of_ne_zero`, `contDiffAt_abs_of_ne_zero`,
  `not_differentiableAt_abs_zero`.
- **Compositional row gradients and stacked Jacobian matrix**:
  `gradCoord`, `gradCoord_def`, `gradCoord_apply`, `gradAbs`, `gradAbs_def`, `gradAbs_apply`,
  `gradMin`, `gradMin_def`, `gradMin_apply`, `actmNonlinJacobianRowNat`, `actmNonlinJacobian`,
  `actmNonlinJacobian_def`, `actmNonlinJacobian_apply`.
- **Worked on-ramp derivative $\partial f_{1,i} / \partial x_i$ in smooth and kink regimes**:
  `actmNonlinJacobian_onRamp_zero_self`, `actmNonlinJacobian_onRamp_zero_self_smooth`,
  `actmNonlinJacobian_onRamp_zero_self_kink_supply`,
  `actmNonlinJacobian_onRamp_zero_self_kink_merge`,
  `actmNonlinJacobian_onRamp_zero_self_kink_both`,
  `actmNonlinJacobian_onRamp_zero_self_kink_outer`.
- **Open smooth locus and exact Fréchet differentiability**:
  `IsActmSmoothPoint`, `isActmSmoothPoint_iff`, `isOpen_isActmSmoothPoint`, `rowFunctional`,
  `rowFunctional_def`, `rowFunctional_apply`, `hasFDerivAt_gradAbs`, `hasFDerivAt_gradMin`,
  `contDiffAt_actmNonlinMap`, `hasFDerivAt_actmNonlinMap`, `hasFDerivAt_actmNextState`,
  `exists_actmSmoothPoint_in_operatingRegion`.

## Source correspondence

In `arXiv:2110.00912v4`:
- Section `\ref{sec:traffic_ssp}` (Jacobian reference $\frac{\partial f}{\partial x}$ in the
  chain-rule state sensitivity): `actmNonlinJacobian`, `hasFDerivAt_actmNonlinMap`,
  `hasFDerivAt_actmNextState`.
- Appendix `\ref{apdx:calc_jacobian}`:
  - Absolute-value derivative convention `\eqref{e:differential_absolute}`: `realSign`,
    `hasDerivAt_abs_of_ne_zero`, `hasDerivAt_abs_realSign_of_ne_zero`,
    `contDiffAt_abs_of_ne_zero`, `not_differentiableAt_abs_zero`.
  - Worked derivative $\frac{\partial f_{1,i}}{\partial x_i}$ for $i \in \Omega_I$ in the smooth
    regime and all four kink regimes: `actmNonlinJacobian_onRamp_zero_self`,
    `actmNonlinJacobian_onRamp_zero_self_smooth`,
    `actmNonlinJacobian_onRamp_zero_self_kink_supply`,
    `actmNonlinJacobian_onRamp_zero_self_kink_merge`,
    `actmNonlinJacobian_onRamp_zero_self_kink_both`,
    `actmNonlinJacobian_onRamp_zero_self_kink_outer`.

## Formalization Notes

In `arXiv:2110.00912v4`, Appendix `\ref{apdx:calc_jacobian}` contains two minor items in the
compiled text:
1. In the introductory sentence of the worked example (`i \in \Omega_I`), the prose writes
   "the element $f_{2,i}$ in $f_i, i \in \Omega_I$" before immediately displaying and
   differentiating $f_{1,i} = \frac{1}{v_f w_c l} |\delta_{i-1} - \sigma_i|$ (`k = 0` in 0-based
   indexing).
2. Setting $\left.\frac{\partial |x|}{\partial x}\right|_{x = 0} = 0$ at non-differentiable kinks
   where an absolute-value argument vanishes defines a piecewise analytical surrogate rather than
   a genuine Fréchet derivative (`not_differentiableAt_abs_zero`), whereas on the open smooth
   locus `IsActmSmoothPoint` where all absolute-value and binary-minimum differences are nonzero,
   `actmNonlinJacobian` induces the exact $C^1$ Fréchet derivative (`contDiffAt_actmNonlinMap`,
   `hasFDerivAt_actmNonlinMap`, `hasFDerivAt_actmNextState`).
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix

/-! ### 1. Absolute-Value Derivative and `realSign` Surrogate -/

/-- Analytical sign function on $\mathbb{R}$ equal to $x / |x|$ for $x \ne 0$ and $0$ at $x = 0$,
matching the piecewise analytical convention for differentiating $|x|$. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if x = 0 then 0 else x / |x|

theorem realSign_def (x : ℝ) :
    realSign x = if x = 0 then 0 else x / |x| := by rfl

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def]

theorem realSign_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    realSign x = x / |x| := by
  rw [realSign_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

theorem realSign_of_pos {x : ℝ} (hx : 0 < x) :
    realSign x = 1 := by
  rw [realSign_of_ne_zero (ne_of_gt hx), abs_of_pos hx, div_self (ne_of_gt hx)]

theorem realSign_of_neg {x : ℝ} (hx : x < 0) :
    realSign x = -1 := by
  rw [realSign_of_ne_zero (ne_of_lt hx), abs_of_neg hx, div_neg, div_self (ne_of_lt hx)]

theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx]; norm_num
  · rw [realSign_zero]; norm_num
  · rw [realSign_of_pos hx]; norm_num

private lemma realSign_eq_sign (x : ℝ) : realSign x = (SignType.sign x : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx, hx]
  · simp
  · simp [realSign_of_pos hx, hx]

/-- At any nonzero real `x ≠ 0`, `abs` has classical derivative `x / |x|`. -/
theorem hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (x / |x|) x := by
  rw [← realSign_of_ne_zero hx, realSign_eq_sign]
  exact hasDerivAt_abs hx

/-- At any nonzero real `x ≠ 0`, `abs` has classical derivative `realSign x`. -/
theorem hasDerivAt_abs_realSign_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (realSign x) x := by
  rw [realSign_eq_sign]
  exact hasDerivAt_abs hx

/-- At any nonzero real `x ≠ 0`, `abs` is $C^1$. -/
theorem contDiffAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 abs x :=
  contDiffAt_abs hx

/-- Non-differentiability of `abs` at `0`, confirming that setting `realSign 0 = 0` at `x = 0` is
a convention rather than a classical derivative. -/
theorem not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ abs (0 : ℝ) :=
  _root_.not_differentiableAt_abs_zero

/-! ### 2. Compositional Row Gradients and Stacked Jacobian Matrix -/

/-- Coordinate unit row gradient `col ↦ if col = j then 1 else 0` on a finite index type `ι`. -/
def gradCoord {ι : Type*} [DecidableEq ι] (j : ι) : ι → ℝ :=
  fun col ↦ if col = j then 1 else 0

theorem gradCoord_def {ι : Type*} [DecidableEq ι] (j : ι) :
    gradCoord j = fun col ↦ if col = j then 1 else 0 := by rfl

@[simp, grind =]
theorem gradCoord_apply {ι : Type*} [DecidableEq ι] (j col : ι) :
    gradCoord j col = if col = j then 1 else 0 := by rfl

/-- Analytical row gradient of `|g(x)|` with value `v = g(x)` and row gradient `dv`. -/
noncomputable def gradAbs {ι : Type*} (v : ℝ) (dv : ι → ℝ) : ι → ℝ :=
  realSign v • dv

theorem gradAbs_def {ι : Type*} (v : ℝ) (dv : ι → ℝ) :
    gradAbs v dv = realSign v • dv := by rfl

@[simp, grind =]
theorem gradAbs_apply {ι : Type*} (v : ℝ) (dv : ι → ℝ) (col : ι) :
    gradAbs v dv col = realSign v * dv col := by rfl

/-- Analytical row gradient of `min(a(x), b(x)) = (a(x) + b(x) - |a(x) - b(x)|) / 2`. -/
noncomputable def gradMin {ι : Type*} (a b : ℝ) (da db : ι → ℝ) : ι → ℝ :=
  (1 / 2 : ℝ) • (da + db - realSign (a - b) • (da - db))

theorem gradMin_def {ι : Type*} (a b : ℝ) (da db : ι → ℝ) :
    gradMin a b da db = (1 / 2 : ℝ) • (da + db - realSign (a - b) • (da - db)) := by rfl

@[simp, grind =]
theorem gradMin_apply {ι : Type*} (a b : ℝ) (da db : ι → ℝ) (col : ι) :
    gradMin a b da db col =
      (1 / 2) * (da col + db col - realSign (a - b) * (da col - db col)) := by rfl

private noncomputable def gradSupplyNoRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (col : ActmStateIdx m) : ActmStateIdx m → ℝ :=
  gradMin (H.wc * (H.rhom - x col)) (H.vf * H.rhoc) ((-H.wc) • gradCoord col) 0

private noncomputable def gradDemandNoRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (col : ActmStateIdx m) : ActmStateIdx m → ℝ :=
  gradMin (H.vf * x col) (H.vf * H.rhoc) (H.vf • gradCoord col) 0

private noncomputable def gradMergeFlow {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (q : Fin m) : ActmStateIdx m → ℝ :=
  let i := onRampMainlineIdx q
  let j := Sum.inr (Sum.inl q)
  let sMain := min (H.wc * (H.rhom - x (Sum.inl i))) (H.vf * H.rhoc)
  gradMin (H.vf * x j) ((H.xi q / H.wc) * sMain)
    (H.vf • gradCoord j) ((H.xi q / H.wc) • gradSupplyNoRamp H x (Sum.inl i))

private noncomputable def gradSegSupply {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (i : ActmMainlineIdx m) : ActmStateIdx m → ℝ :=
  if _ : i.val % 3 = 1 then
    let q : Fin m := ⟨i.val / 3, by omega⟩
    gradSupplyNoRamp H x (Sum.inl i) - gradMergeFlow H x q
  else
    gradSupplyNoRamp H x (Sum.inl i)

private noncomputable def gradDemandOffRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (q : Fin m) : ActmStateIdx m → ℝ :=
  let i := offRampMainlineIdx q
  let jCheck := Sum.inr (Sum.inr q)
  let β := H.beta q
  let βBar := H.barBeta q
  let dBase := min (H.vf * x (Sum.inl i)) (H.vf * H.rhoc)
  gradMin (βBar * dBase) ((βBar / β) * (H.wc * (H.rhom - x jCheck)))
    (βBar • gradDemandNoRamp H x (Sum.inl i))
    ((-(βBar / β * H.wc)) • gradCoord jCheck)

private noncomputable def gradSegDemand {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (i : ActmMainlineIdx m) : ActmStateIdx m → ℝ :=
  if _ : i.val % 3 = 2 then
    let q : Fin m := ⟨i.val / 3, by omega⟩
    gradDemandOffRamp H x q
  else
    gradDemandNoRamp H x (Sum.inl i)

private noncomputable def gradSupplyDiff {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (col : ActmStateIdx m) : ActmStateIdx m → ℝ :=
  (1 / (H.wc * H.segLen)) •
    gradAbs (H.wc * (H.rhom - x col) - H.vf * H.rhoc) ((-H.wc) • gradCoord col)

private noncomputable def gradDemandDiff {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (col : ActmStateIdx m) : ActmStateIdx m → ℝ :=
  (1 / (H.vf * H.segLen)) •
    gradAbs (H.vf * x col - H.vf * H.rhoc) (H.vf • gradCoord col)

private noncomputable def gradInterfaceDiff {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (i ip1 : ActmMainlineIdx m) : ActmStateIdx m → ℝ :=
  (1 / (H.vf * H.wc * H.segLen)) •
    gradAbs (actmSegDemand H x i - actmSegSupply H x ip1)
      (gradSegDemand H x i - gradSegSupply H x ip1)

private noncomputable def gradMergeDiff {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (q : Fin m) : ActmStateIdx m → ℝ :=
  let i := onRampMainlineIdx q
  let j := Sum.inr (Sum.inl q)
  (1 / (H.vf * H.wc * H.segLen)) •
    gradAbs (H.vf * x j -
        (H.xi q / H.wc) * min (H.wc * (H.rhom - x (Sum.inl i))) (H.vf * H.rhoc))
      (H.vf • gradCoord j - (H.xi q / H.wc) • gradSupplyNoRamp H x (Sum.inl i))

private noncomputable def gradDivergeBarDiff {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (q : Fin m) : ActmStateIdx m → ℝ :=
  let im1 := offRampMainlineIdx q
  let jCheck := Sum.inr (Sum.inr q)
  let β := H.beta q
  let βBar := H.barBeta q
  (1 / (H.vf * H.wc * H.segLen)) •
    gradAbs (βBar * min (H.vf * x (Sum.inl im1)) (H.vf * H.rhoc) -
        (βBar / β) * (H.wc * (H.rhom - x jCheck)))
      (βBar • gradDemandNoRamp H x (Sum.inl im1) + (βBar / β * H.wc) • gradCoord jCheck)

private noncomputable def gradDivergeUnitDiff {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (q : Fin m) : ActmStateIdx m → ℝ :=
  let i := offRampMainlineIdx q
  let jCheck := Sum.inr (Sum.inr q)
  let β := H.beta q
  (1 / (H.vf * H.wc * H.segLen)) •
    gradAbs (min (H.vf * x (Sum.inl i)) (H.vf * H.rhoc) -
        (1 / β) * (H.wc * (H.rhom - x jCheck)))
      (gradDemandNoRamp H x (Sum.inl i) + (1 / β * H.wc) • gradCoord jCheck)

/-- Natural-indexed analytical row gradient of $f_{k+1, \mathrm{idx}}(x, u)$ across all seven
ACTM mainline and ramp row types. -/
noncomputable def actmNonlinJacobianRowNat {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (idx : ActmStateIdx m) (k : ℕ) : ActmStateIdx m → ℝ :=
  let l := H.segLen
  match idx with
  | Sum.inl i =>
    if i.val = 0 then
      if hm : 0 < m then
        let q0 : Fin m := ⟨0, hm⟩
        let ip1 := onRampMainlineIdx q0
        match k with
        | 0 => (1 / (H.wc * l)) •
            gradAbs (u (Sum.inl 0) - actmSegSupply H x i) (-gradSegSupply H x i)
        | 1 => gradInterfaceDiff H x i ip1
        | 2 => gradSupplyDiff H x (Sum.inl i)
        | 3 => gradDemandDiff H x (Sum.inl i)
        | 4 => gradSupplyDiff H x (Sum.inl ip1)
        | 5 => gradMergeDiff H x q0
        | _ => 0
      else 0
    else if _ : i.val = 3 * m then
      if hm : 0 < m then
        let qm1 : Fin m := ⟨m - 1, by omega⟩
        let im1 := offRampMainlineIdx qm1
        match k with
        | 0 => gradInterfaceDiff H x im1 i
        | 1 => (1 / (H.vf * l)) •
            gradAbs (actmSegDemand H x i - u (Sum.inl 1)) (gradSegDemand H x i)
        | 2 => gradDivergeBarDiff H x qm1
        | 3 => gradSupplyDiff H x (Sum.inl i)
        | 4 => gradDemandDiff H x (Sum.inl i)
        | 5 => gradDemandDiff H x (Sum.inl im1)
        | _ => 0
      else 0
    else if _ : i.val % 3 = 1 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      let im1 := noRampMainlineIdx q.castSucc
      let ip1 := offRampMainlineIdx q
      match k with
      | 0 => gradInterfaceDiff H x im1 i
      | 1 => gradInterfaceDiff H x i ip1
      | 2 => gradDemandDiff H x (Sum.inl im1)
      | 3 => gradSupplyDiff H x (Sum.inl i)
      | 4 => gradDemandDiff H x (Sum.inl i)
      | 5 => gradSupplyDiff H x (Sum.inl ip1)
      | 6 => gradMergeDiff H x q
      | 7 => gradSupplyDiff H x (Sum.inl i)
      | _ => 0
    else if _ : i.val % 3 = 2 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      let im1 := onRampMainlineIdx q
      let ip1 := noRampMainlineIdx q.succ
      match k with
      | 0 => gradInterfaceDiff H x im1 i
      | 1 => gradInterfaceDiff H x i ip1
      | 2 => gradDemandDiff H x (Sum.inl im1)
      | 3 => gradSupplyDiff H x (Sum.inl i)
      | 4 => gradDivergeUnitDiff H x q
      | 5 => gradSupplyDiff H x (Sum.inl ip1)
      | 6 => gradDemandDiff H x (Sum.inl i)
      | _ => 0
    else
      let qm1 : Fin m := ⟨i.val / 3 - 1, by omega⟩
      let q0 : Fin m := ⟨i.val / 3, by omega⟩
      let im1 := offRampMainlineIdx qm1
      let ip1 := onRampMainlineIdx q0
      match k with
      | 0 => gradInterfaceDiff H x im1 i
      | 1 => gradInterfaceDiff H x i ip1
      | 2 => gradDivergeBarDiff H x qm1
      | 3 => gradSupplyDiff H x (Sum.inl i)
      | 4 => gradDemandDiff H x (Sum.inl i)
      | 5 => gradSupplyDiff H x (Sum.inl ip1)
      | 6 => gradMergeDiff H x q0
      | 7 => gradDemandDiff H x (Sum.inl im1)
      | _ => 0
  | Sum.inr (Sum.inl q) =>
    let j := onRampMainlineIdx q
    let ρHat := x (Sum.inr (Sum.inl q))
    let fHat := u (Sum.inr (Sum.inl q))
    match k with
    | 0 => (1 / (H.wc * l)) •
        gradAbs (mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc ρHat - fHat)
          (gradSupplyNoRamp H x (Sum.inr (Sum.inl q)))
    | 1 => gradMergeDiff H x q
    | 2 => gradSupplyDiff H x (Sum.inr (Sum.inl q))
    | 3 => gradSupplyDiff H x (Sum.inl j)
    | _ => 0
  | Sum.inr (Sum.inr q) =>
    let j := offRampMainlineIdx q
    let jp1 := noRampMainlineIdx q.succ
    let ρCheck := x (Sum.inr (Sum.inr q))
    let fCheck := u (Sum.inr (Sum.inr q))
    match k with
    | 0 => gradInterfaceDiff H x j jp1
    | 1 => (1 / (H.vf * l)) •
        gradAbs (mainlineDemandNoRamp H.vf H.rhoc ρCheck - fCheck)
          (gradDemandNoRamp H x (Sum.inr (Sum.inr q)))
    | 2 => gradDivergeUnitDiff H x q
    | 3 => gradSupplyDiff H x (Sum.inl jp1)
    | 4 => gradDemandDiff H x (Sum.inr (Sum.inr q))
    | 5 => gradDemandDiff H x (Sum.inl j)
    | _ => 0

/-- Analytical `realSign` Jacobian matrix
$\frac{\partial f}{\partial x}(x, u) \in M_{g \times n}(\mathbb{R})$ of the stacked ACTM
nonlinearity `actmNonlinMap` across all seven mainline and ramp block types. -/
noncomputable def actmNonlinJacobian {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) : Matrix (ActmNonlinIdx m) (ActmStateIdx m) ℝ :=
  Matrix.of fun p col ↦ actmNonlinJacobianRowNat H x u p.1 p.2.val col

theorem actmNonlinJacobian_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m) :
    actmNonlinJacobian H x u =
      Matrix.of fun p col ↦ actmNonlinJacobianRowNat H x u p.1 p.2.val col := by rfl

@[simp]
theorem actmNonlinJacobian_apply {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (p : ActmNonlinIdx m) (col : ActmStateIdx m) :
    actmNonlinJacobian H x u p col = actmNonlinJacobianRowNat H x u p.1 p.2.val col := by rfl

/-! ### 3. Worked On-Ramp Derivative $\partial f_{1,i} / \partial x_i$ Across Kink Regimes -/

/-- Exact unified `realSign` formula for the worked derivative $\partial f_{1,i} / \partial x_i$
on an on-ramp mainline segment `i = onRampMainlineIdx q` (`j = Sum.inr (Sum.inl q)`). -/
theorem actmNonlinJacobian_onRamp_zero_self {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x : ActmState m) (u : ActmInput m) (q : Fin m) :
    actmNonlinJacobian H x u
        ⟨Sum.inl (onRampMainlineIdx q), ⟨0, by simp⟩⟩ (Sum.inl (onRampMainlineIdx q)) =
      (1 / (2 * H.vf * H.segLen)) *
        realSign (actmSegDemand H x (noRampMainlineIdx q.castSucc) -
          actmSegSupply H x (onRampMainlineIdx q)) *
        (1 - realSign (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) - H.vf * H.rhoc)) *
        (1 - (H.xi q / (2 * H.wc)) *
          (1 + realSign (H.vf * x (Sum.inr (Sum.inl q)) -
            (H.xi q / H.wc) *
              min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)))) := by
  have hvf := hH.vf_ne_zero
  have hwc := hH.wc_ne_zero
  have hl := hH.segLen_ne_zero
  have h0 : (onRampMainlineIdx q).val ≠ 0 := by rw [val_onRampMainlineIdx]; omega
  have hN : (onRampMainlineIdx q).val ≠ 3 * m := by rw [val_onRampMainlineIdx]; omega
  have h1 : (onRampMainlineIdx q).val % 3 = 1 := onRampMainlineIdx_mod_three q
  have hdiv : (⟨(onRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
    Fin.ext (by simp only [val_onRampMainlineIdx]; omega)
  have h2_im1 : (noRampMainlineIdx q.castSucc).val % 3 ≠ 2 := by
    rw [noRampMainlineIdx_mod_three]; decide
  have hne_prev : (Sum.inl (onRampMainlineIdx q) : ActmStateIdx m) ≠
      Sum.inl (noRampMainlineIdx q.castSucc) := by simp
  have hne_hat : (Sum.inl (onRampMainlineIdx q) : ActmStateIdx m) ≠
      Sum.inr (Sum.inl q) := by simp
  rw [actmNonlinJacobian_apply]
  simp only [actmNonlinJacobianRowNat, h0, ↓reduceIte,
    dite_eq_right_of_eq_false (eq_false hN), dite_eq_left_of_eq_true (eq_true h1), hdiv,
    gradInterfaceDiff, gradSegDemand, dite_eq_right_of_eq_false (eq_false h2_im1),
    gradSegSupply, gradDemandNoRamp, gradMergeFlow, gradSupplyNoRamp,
    Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
    gradAbs_apply, gradMin_apply, gradCoord_apply, hne_prev, hne_hat]
  set s0 := realSign (actmSegDemand H x (noRampMainlineIdx q.castSucc) -
    actmSegSupply H x (onRampMainlineIdx q))
  set s1 := realSign (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) - H.vf * H.rhoc)
  set s2 := realSign (H.vf * x (Sum.inr (Sum.inl q)) -
    (H.xi q / H.wc) *
      min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc))
  field_simp [hvf, hwc, hl]
  ring

/-- Smooth-regime formula for $\partial f_{1,i} / \partial x_i$ (`i = onRampMainlineIdx q`) when
all three absolute-value differences are nonzero. -/
theorem actmNonlinJacobian_onRamp_zero_self_smooth {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (x : ActmState m) (u : ActmInput m) (q : Fin m)
    (hd0 : actmSegDemand H x (noRampMainlineIdx q.castSucc) ≠
      actmSegSupply H x (onRampMainlineIdx q))
    (hd1 : H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) ≠ H.vf * H.rhoc)
    (hd2 : H.vf * x (Sum.inr (Sum.inl q)) ≠
      (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)) :
    let d0 := actmSegDemand H x (noRampMainlineIdx q.castSucc) -
      actmSegSupply H x (onRampMainlineIdx q)
    let d1 := H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) - H.vf * H.rhoc
    let d2 := H.vf * x (Sum.inr (Sum.inl q)) -
      (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)
    actmNonlinJacobian H x u
        ⟨Sum.inl (onRampMainlineIdx q), ⟨0, by simp⟩⟩ (Sum.inl (onRampMainlineIdx q)) =
      (1 / (2 * H.vf * H.segLen)) * (d0 / |d0|) * (1 - d1 / |d1|) *
        (1 - (H.xi q / (2 * H.wc)) * (1 + d2 / |d2|)) := by
  dsimp only
  rw [actmNonlinJacobian_onRamp_zero_self hH,
    realSign_of_ne_zero (sub_ne_zero.mpr hd0),
    realSign_of_ne_zero (sub_ne_zero.mpr hd1),
    realSign_of_ne_zero (sub_ne_zero.mpr hd2)]

/-- First kink-regime formula for $\partial f_{1,i} / \partial x_i$: when
$w_c(\rho_m - x_i) = v_f \rho_c$ while the outer and merge differences remain nonzero. -/
theorem actmNonlinJacobian_onRamp_zero_self_kink_supply {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (x : ActmState m) (u : ActmInput m) (q : Fin m)
    (hd0 : actmSegDemand H x (noRampMainlineIdx q.castSucc) ≠
      actmSegSupply H x (onRampMainlineIdx q))
    (hd1 : H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) = H.vf * H.rhoc)
    (hd2 : H.vf * x (Sum.inr (Sum.inl q)) ≠
      (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)) :
    let d0 := actmSegDemand H x (noRampMainlineIdx q.castSucc) -
      actmSegSupply H x (onRampMainlineIdx q)
    let d2 := H.vf * x (Sum.inr (Sum.inl q)) -
      (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)
    actmNonlinJacobian H x u
        ⟨Sum.inl (onRampMainlineIdx q), ⟨0, by simp⟩⟩ (Sum.inl (onRampMainlineIdx q)) =
      (1 / (2 * H.vf * H.segLen)) * (d0 / |d0|) *
        (1 - (H.xi q / (2 * H.wc)) * (1 + d2 / |d2|)) := by
  dsimp only
  rw [actmNonlinJacobian_onRamp_zero_self hH,
    realSign_of_ne_zero (sub_ne_zero.mpr hd0),
    sub_eq_zero.mpr hd1, realSign_zero, sub_zero, mul_one,
    realSign_of_ne_zero (sub_ne_zero.mpr hd2)]

/-- Second kink-regime formula for $\partial f_{1,i} / \partial x_i$: when
$v_f x_j = (\xi_q / w_c) \min(w_c(\rho_m - x_i), v_f \rho_c)$ while the outer and supply
differences remain nonzero. -/
theorem actmNonlinJacobian_onRamp_zero_self_kink_merge {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (x : ActmState m) (u : ActmInput m) (q : Fin m)
    (hd0 : actmSegDemand H x (noRampMainlineIdx q.castSucc) ≠
      actmSegSupply H x (onRampMainlineIdx q))
    (hd1 : H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) ≠ H.vf * H.rhoc)
    (hd2 : H.vf * x (Sum.inr (Sum.inl q)) =
      (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)) :
    let d0 := actmSegDemand H x (noRampMainlineIdx q.castSucc) -
      actmSegSupply H x (onRampMainlineIdx q)
    let d1 := H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) - H.vf * H.rhoc
    actmNonlinJacobian H x u
        ⟨Sum.inl (onRampMainlineIdx q), ⟨0, by simp⟩⟩ (Sum.inl (onRampMainlineIdx q)) =
      (1 / (2 * H.vf * H.segLen)) * (d0 / |d0|) * (1 - H.xi q / (2 * H.wc)) *
        (1 - d1 / |d1|) := by
  dsimp only
  rw [actmNonlinJacobian_onRamp_zero_self hH,
    realSign_of_ne_zero (sub_ne_zero.mpr hd0),
    realSign_of_ne_zero (sub_ne_zero.mpr hd1),
    sub_eq_zero.mpr hd2, realSign_zero, add_zero, mul_one]
  ring

/-- Third kink-regime formula for $\partial f_{1,i} / \partial x_i$: when both inner supply and
merge differences vanish while $\delta_{i-1} \ne \sigma_i$. -/
theorem actmNonlinJacobian_onRamp_zero_self_kink_both {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (x : ActmState m) (u : ActmInput m) (q : Fin m)
    (hd0 : actmSegDemand H x (noRampMainlineIdx q.castSucc) ≠
      actmSegSupply H x (onRampMainlineIdx q))
    (hd1 : H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))) = H.vf * H.rhoc)
    (hd2 : H.vf * x (Sum.inr (Sum.inl q)) =
      (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)) :
    let d0 := actmSegDemand H x (noRampMainlineIdx q.castSucc) -
      actmSegSupply H x (onRampMainlineIdx q)
    actmNonlinJacobian H x u
        ⟨Sum.inl (onRampMainlineIdx q), ⟨0, by simp⟩⟩ (Sum.inl (onRampMainlineIdx q)) =
      (1 / (2 * H.vf * H.segLen)) * (d0 / |d0|) * (1 - H.xi q / (2 * H.wc)) := by
  dsimp only
  rw [actmNonlinJacobian_onRamp_zero_self hH,
    realSign_of_ne_zero (sub_ne_zero.mpr hd0),
    sub_eq_zero.mpr hd1, sub_eq_zero.mpr hd2, realSign_zero]
  ring

/-- Fourth kink-regime formula for $\partial f_{1,i} / \partial x_i$: when
$\delta_{i-1} = \sigma_i$, the outer `realSign` convention yields `0`. -/
theorem actmNonlinJacobian_onRamp_zero_self_kink_outer {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (x : ActmState m) (u : ActmInput m) (q : Fin m)
    (hd0 : actmSegDemand H x (noRampMainlineIdx q.castSucc) =
      actmSegSupply H x (onRampMainlineIdx q)) :
    actmNonlinJacobian H x u
        ⟨Sum.inl (onRampMainlineIdx q), ⟨0, by simp⟩⟩ (Sum.inl (onRampMainlineIdx q)) = 0 := by
  rw [actmNonlinJacobian_onRamp_zero_self hH, sub_eq_zero.mpr hd0, realSign_zero]
  ring

/-! ### 4. Open Smooth Locus and Exact Fréchet Differentiability -/

/-- Open smooth locus of `actmNonlinMap H · u`: all absolute-value and binary-minimum difference
arguments appearing across all mainline and ramp blocks of `actmNonlinBlockNat H x u` are
nonzero. -/
def IsActmSmoothPoint {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m) : Prop :=
  (∀ i : ActmMainlineIdx m, H.wc * (H.rhom - x (Sum.inl i)) ≠ H.vf * H.rhoc) ∧
  (∀ i : ActmMainlineIdx m, H.vf * x (Sum.inl i) ≠ H.vf * H.rhoc) ∧
  (∀ q : Fin m, H.wc * (H.rhom - x (Sum.inr (Sum.inl q))) ≠ H.vf * H.rhoc) ∧
  (∀ q : Fin m, H.vf * x (Sum.inr (Sum.inr q)) ≠ H.vf * H.rhoc) ∧
  (∀ q : Fin m, H.vf * x (Sum.inr (Sum.inl q)) ≠
    (H.xi q / H.wc) * min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)) ∧
  (∀ q : Fin m, min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) ≠
    (1 / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q))))) ∧
  (∀ q : Fin m, H.barBeta q * min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) ≠
    (H.barBeta q / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q))))) ∧
  (u (Sum.inl 0) ≠ actmSegSupply H x (noRampMainlineIdx 0)) ∧
  (actmSegDemand H x (noRampMainlineIdx (Fin.last m)) ≠ u (Sum.inl 1)) ∧
  (∀ q : Fin m, actmSegDemand H x (noRampMainlineIdx q.castSucc) ≠
    actmSegSupply H x (onRampMainlineIdx q)) ∧
  (∀ q : Fin m, actmSegDemand H x (onRampMainlineIdx q) ≠
    actmSegSupply H x (offRampMainlineIdx q)) ∧
  (∀ q : Fin m, actmSegDemand H x (offRampMainlineIdx q) ≠
    actmSegSupply H x (noRampMainlineIdx q.succ)) ∧
  (∀ q : Fin m, mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inr (Sum.inl q))) ≠
    u (Sum.inr (Sum.inl q))) ∧
  (∀ q : Fin m, mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inr (Sum.inr q))) ≠
    u (Sum.inr (Sum.inr q)))

@[simp, grind =]
theorem isActmSmoothPoint_iff {m : ℕ} {H : ActmHighway m} {x : ActmState m} {u : ActmInput m} :
    IsActmSmoothPoint H x u ↔
      (∀ i : ActmMainlineIdx m, H.wc * (H.rhom - x (Sum.inl i)) ≠ H.vf * H.rhoc) ∧
      (∀ i : ActmMainlineIdx m, H.vf * x (Sum.inl i) ≠ H.vf * H.rhoc) ∧
      (∀ q : Fin m, H.wc * (H.rhom - x (Sum.inr (Sum.inl q))) ≠ H.vf * H.rhoc) ∧
      (∀ q : Fin m, H.vf * x (Sum.inr (Sum.inr q)) ≠ H.vf * H.rhoc) ∧
      (∀ q : Fin m, H.vf * x (Sum.inr (Sum.inl q)) ≠ (H.xi q / H.wc) *
        min (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))) (H.vf * H.rhoc)) ∧
      (∀ q : Fin m, min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) ≠
        (1 / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q))))) ∧
      (∀ q : Fin m,
        H.barBeta q * min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) ≠
          (H.barBeta q / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q))))) ∧
      (u (Sum.inl 0) ≠ actmSegSupply H x (noRampMainlineIdx 0)) ∧
      (actmSegDemand H x (noRampMainlineIdx (Fin.last m)) ≠ u (Sum.inl 1)) ∧
      (∀ q : Fin m, actmSegDemand H x (noRampMainlineIdx q.castSucc) ≠
        actmSegSupply H x (onRampMainlineIdx q)) ∧
      (∀ q : Fin m, actmSegDemand H x (onRampMainlineIdx q) ≠
        actmSegSupply H x (offRampMainlineIdx q)) ∧
      (∀ q : Fin m, actmSegDemand H x (offRampMainlineIdx q) ≠
        actmSegSupply H x (noRampMainlineIdx q.succ)) ∧
      (∀ q : Fin m, mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inr (Sum.inl q))) ≠
        u (Sum.inr (Sum.inl q))) ∧
      (∀ q : Fin m, mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inr (Sum.inr q))) ≠
        u (Sum.inr (Sum.inr q))) := Iff.rfl

private lemma continuous_coord {m : ℕ} (col : ActmStateIdx m) :
    Continuous (fun x : ActmState m ↦ x col) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ActmStateIdx m ↦ ℝ) col).continuous

private lemma continuous_actmSegDemand {m : ℕ} (H : ActmHighway m) (i : ActmMainlineIdx m) :
    Continuous (fun x : ActmState m ↦ actmSegDemand H x i) := by
  by_cases h : i.val % 3 = 2
  · simp only [actmSegDemand_def, dite_eq_left_of_eq_true (eq_true h), mainlineDemandOffRamp_def,
      offRampSupply_def]
    have := continuous_coord (m := m) (Sum.inl i)
    have := continuous_coord (m := m) (Sum.inr (Sum.inr ⟨i.val / 3, by omega⟩)); fun_prop
  · simp only [actmSegDemand_def, dite_eq_right_of_eq_false (eq_false h),
      mainlineDemandNoRamp_def]
    have := continuous_coord (m := m) (Sum.inl i); fun_prop

private lemma continuous_actmSegSupply {m : ℕ} (H : ActmHighway m) (i : ActmMainlineIdx m) :
    Continuous (fun x : ActmState m ↦ actmSegSupply H x i) := by
  by_cases h : i.val % 3 = 1
  · simp only [actmSegSupply_def, dite_eq_left_of_eq_true (eq_true h), mainlineSupplyOnRamp_def,
      mainlineSupplyNoRamp_def, onRampMergeFlow_def]
    have := continuous_coord (m := m) (Sum.inl i)
    have := continuous_coord (m := m) (Sum.inr (Sum.inl ⟨i.val / 3, by omega⟩)); fun_prop
  · simp only [actmSegSupply_def, dite_eq_right_of_eq_false (eq_false h),
      mainlineSupplyNoRamp_def]
    have := continuous_coord (m := m) (Sum.inl i); fun_prop

private lemma isOpen_forall_ne {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {f g : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsOpen {x : α | ∀ i, f i x ≠ g i x} := by
  have heq : {x : α | ∀ i, f i x ≠ g i x} = ⋂ i, {x : α | f i x ≠ g i x} := by ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (hf i) (hg i)

/-- For any highway `H` and external input `u`, the smooth locus
`{x : ActmState m | IsActmSmoothPoint H x u}` is an open subset of `ActmState m`. -/
theorem isOpen_isActmSmoothPoint {m : ℕ} (H : ActmHighway m) (u : ActmInput m) :
    IsOpen {x : ActmState m | IsActmSmoothPoint H x u} := by
  simp only [isActmSmoothPoint_iff, Set.ofPred_and]
  repeat' refine IsOpen.inter ?_ ?_
  · exact isOpen_forall_ne (fun i ↦ by have := continuous_coord (Sum.inl i); fun_prop)
      (fun _ ↦ continuous_const)
  · exact isOpen_forall_ne (fun i ↦ by have := continuous_coord (Sum.inl i); fun_prop)
      (fun _ ↦ continuous_const)
  · exact isOpen_forall_ne (fun q ↦ by have := continuous_coord (Sum.inr (Sum.inl q)); fun_prop)
      (fun _ ↦ continuous_const)
  · exact isOpen_forall_ne (fun q ↦ by have := continuous_coord (Sum.inr (Sum.inr q)); fun_prop)
      (fun _ ↦ continuous_const)
  · exact isOpen_forall_ne (fun q ↦ by have := continuous_coord (Sum.inr (Sum.inl q)); fun_prop)
      (fun q ↦ by have := continuous_coord (Sum.inl (onRampMainlineIdx q)); fun_prop)
  · exact isOpen_forall_ne
      (fun q ↦ by have := continuous_coord (Sum.inl (offRampMainlineIdx q)); fun_prop)
      (fun q ↦ by have := continuous_coord (Sum.inr (Sum.inr q)); fun_prop)
  · exact isOpen_forall_ne
      (fun q ↦ by have := continuous_coord (Sum.inl (offRampMainlineIdx q)); fun_prop)
      (fun q ↦ by have := continuous_coord (Sum.inr (Sum.inr q)); fun_prop)
  · exact isOpen_ne_fun continuous_const (continuous_actmSegSupply H _)
  · exact isOpen_ne_fun (continuous_actmSegDemand H _) continuous_const
  · exact isOpen_forall_ne (fun _ ↦ continuous_actmSegDemand H _)
      (fun _ ↦ continuous_actmSegSupply H _)
  · exact isOpen_forall_ne (fun _ ↦ continuous_actmSegDemand H _)
      (fun _ ↦ continuous_actmSegSupply H _)
  · exact isOpen_forall_ne (fun _ ↦ continuous_actmSegDemand H _)
      (fun _ ↦ continuous_actmSegSupply H _)
  · exact isOpen_forall_ne
      (fun q ↦ by
        simp only [mainlineSupplyNoRamp_def]
        have := continuous_coord (Sum.inr (Sum.inl q)); fun_prop)
      (fun _ ↦ continuous_const)
  · exact isOpen_forall_ne
      (fun q ↦ by
        simp only [mainlineDemandNoRamp_def]
        have := continuous_coord (Sum.inr (Sum.inr q)); fun_prop)
      (fun _ ↦ continuous_const)

/-- Continuous linear functional on `EuclideanSpace ℝ ι` induced by a row vector `v : ι → ℝ`. -/
noncomputable def rowFunctional {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ col : ι, v col • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) col

theorem rowFunctional_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    rowFunctional v = ∑ col : ι, v col • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) col := by rfl

@[simp]
theorem rowFunctional_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    rowFunctional v y = ∑ col : ι, v col * y col := by simp [rowFunctional_def]

private lemma rowFunctional_zero {ι : Type*} [Fintype ι] : rowFunctional (0 : ι → ℝ) = 0 := by
  ext y; simp

private lemma rowFunctional_add {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    rowFunctional (v + w) = rowFunctional v + rowFunctional w := by
  ext y; simp [add_mul, Finset.sum_add_distrib]

private lemma rowFunctional_sub {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    rowFunctional (v - w) = rowFunctional v - rowFunctional w := by
  ext y; simp [sub_mul, Finset.sum_sub_distrib]

private lemma rowFunctional_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    rowFunctional (c • v) = c • rowFunctional v := by
  ext y; simp [Finset.mul_sum, mul_assoc]

private lemma rowFunctional_gradCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    rowFunctional (gradCoord j) = PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) j := by
  ext y; simp [gradCoord_apply]

/-- Compositional Fréchet derivative of `x' ↦ |g x'|` via `gradAbs` away from `g x = 0`. -/
theorem hasFDerivAt_gradAbs {ι : Type*} [Fintype ι] {g : EuclideanSpace ℝ ι → ℝ}
    {dg : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hg : HasFDerivAt g (rowFunctional dg) x) (h0 : g x ≠ 0) :
    HasFDerivAt (fun x' ↦ |g x'|) (rowFunctional (gradAbs (g x) dg)) x := by
  rw [gradAbs_def, rowFunctional_smul, realSign_eq_sign]; exact hg.abs h0

/-- Compositional Fréchet derivative of `x' ↦ min (a x') (b x')` via `gradMin` away from
`a x = b x`. -/
theorem hasFDerivAt_gradMin {ι : Type*} [Fintype ι] {a b : EuclideanSpace ℝ ι → ℝ}
    {da db : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (ha : HasFDerivAt a (rowFunctional da) x) (hb : HasFDerivAt b (rowFunctional db) x)
    (hab : a x ≠ b x) :
    HasFDerivAt (fun x' ↦ min (a x') (b x'))
      (rowFunctional (gradMin (a x) (b x) da db)) x := by
  have hsub : HasFDerivAt (fun x' ↦ a x' - b x') (rowFunctional (da - db)) x := by
    rw [rowFunctional_sub]; exact ha.sub hb
  have habs := hasFDerivAt_gradAbs hsub (sub_ne_zero.mpr hab)
  have hcomb : HasFDerivAt (fun x' ↦ (1 / 2 : ℝ) * (a x' + b x' - |a x' - b x'|))
      ((1 / 2 : ℝ) • (rowFunctional da + rowFunctional db -
        rowFunctional (gradAbs (a x - b x) (da - db)))) x :=
    ((ha.add hb).sub habs).const_mul (1 / 2 : ℝ)
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_) |>.congr_fderiv ?_
  · rw [min_eq_half_add_sub_abs]; ring
  · rw [gradMin_def, rowFunctional_smul, rowFunctional_sub, rowFunctional_add, ← gradAbs_def]

private def HasSmoothRow {m : ℕ} (g : ActmState m → ℝ) (dg : ActmStateIdx m → ℝ)
    (x : ActmState m) : Prop :=
  ContDiffAt ℝ 1 g x ∧ HasFDerivAt g (rowFunctional dg) x

private lemma hasSmoothRow_const {m : ℕ} (c : ℝ) (x : ActmState m) :
    HasSmoothRow (fun _ ↦ c) 0 x :=
  ⟨contDiffAt_const, by rw [rowFunctional_zero]; exact hasFDerivAt_const c x⟩

private lemma hasSmoothRow_coord {m : ℕ} (col : ActmStateIdx m) (x : ActmState m) :
    HasSmoothRow (fun x' ↦ x' col) (gradCoord col) x :=
  ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : ActmStateIdx m ↦ ℝ) col).contDiff.contDiffAt,
    by rw [rowFunctional_gradCoord]; exact (PiLp.proj (𝕜 := ℝ) 2 _ col).hasFDerivAt⟩

private lemma HasSmoothRow.smul {m : ℕ} {g : ActmState m → ℝ} {dg : ActmStateIdx m → ℝ}
    {x : ActmState m} (c : ℝ) (hg : HasSmoothRow g dg x) :
    HasSmoothRow (fun x' ↦ c * g x') (c • dg) x :=
  ⟨contDiffAt_const.mul hg.1, by rw [rowFunctional_smul]; exact hg.2.const_mul c⟩

private lemma HasSmoothRow.add {m : ℕ} {a b : ActmState m → ℝ} {da db : ActmStateIdx m → ℝ}
    {x : ActmState m} (ha : HasSmoothRow a da x) (hb : HasSmoothRow b db x) :
    HasSmoothRow (fun x' ↦ a x' + b x') (da + db) x :=
  ⟨ha.1.add hb.1, by rw [rowFunctional_add]; exact ha.2.add hb.2⟩

private lemma HasSmoothRow.sub {m : ℕ} {a b : ActmState m → ℝ} {da db : ActmStateIdx m → ℝ}
    {x : ActmState m} (ha : HasSmoothRow a da x) (hb : HasSmoothRow b db x) :
    HasSmoothRow (fun x' ↦ a x' - b x') (da - db) x :=
  ⟨ha.1.sub hb.1, by rw [rowFunctional_sub]; exact ha.2.sub hb.2⟩

private lemma HasSmoothRow.congr_fun {m : ℕ} {f g : ActmState m → ℝ} {dg : ActmStateIdx m → ℝ}
    {x : ActmState m} (hg : HasSmoothRow g dg x) (hfg : ∀ x', f x' = g x') :
    HasSmoothRow f dg x := funext hfg ▸ hg

private lemma HasSmoothRow.abs {m : ℕ} {g : ActmState m → ℝ} {dg : ActmStateIdx m → ℝ}
    {x : ActmState m} (hg : HasSmoothRow g dg x) (h0 : g x ≠ 0) :
    HasSmoothRow (fun x' ↦ |g x'|) (gradAbs (g x) dg) x :=
  ⟨hg.1.abs h0, hasFDerivAt_gradAbs hg.2 h0⟩

private lemma HasSmoothRow.minRow {m : ℕ} {a b : ActmState m → ℝ} {da db : ActmStateIdx m → ℝ}
    {x : ActmState m} (ha : HasSmoothRow a da x) (hb : HasSmoothRow b db x) (hab : a x ≠ b x) :
    HasSmoothRow (fun x' ↦ min (a x') (b x')) (gradMin (a x) (b x) da db) x := by
  refine ⟨?_, hasFDerivAt_gradMin ha.2 hb.2 hab⟩
  have hmin : (fun x' ↦ min (a x') (b x')) =
      fun x' ↦ (1 / 2 : ℝ) * (a x' + b x' - |a x' - b x'|) := by
    funext x'; rw [min_eq_half_add_sub_abs]; ring
  rw [hmin]
  exact contDiffAt_const.mul ((ha.1.add hb.1).sub ((ha.1.sub hb.1).abs (sub_ne_zero.mpr hab)))

private lemma hasSmoothRow_affSupply {m : ℕ} (H : ActmHighway m) (col : ActmStateIdx m)
    (x : ActmState m) :
    HasSmoothRow (fun x' ↦ H.wc * (H.rhom - x' col)) ((-H.wc) • gradCoord col) x := by
  have h := ((hasSmoothRow_const H.rhom x).sub (hasSmoothRow_coord col x)).smul H.wc
  exact ⟨h.1, h.2.congr_fderiv (by ext y; simp [gradCoord_apply])⟩

private lemma hasSmoothRow_supplyNoRamp {m : ℕ} (H : ActmHighway m) {col : ActmStateIdx m}
    {x : ActmState m} (hkink : H.wc * (H.rhom - x col) ≠ H.vf * H.rhoc) :
    HasSmoothRow (fun x' ↦ mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x' col))
      (gradSupplyNoRamp H x col) x :=
  (hasSmoothRow_affSupply H col x).minRow (hasSmoothRow_const (H.vf * H.rhoc) x) hkink

private lemma hasSmoothRow_demandNoRamp {m : ℕ} (H : ActmHighway m) {col : ActmStateIdx m}
    {x : ActmState m} (hkink : H.vf * x col ≠ H.vf * H.rhoc) :
    HasSmoothRow (fun x' ↦ mainlineDemandNoRamp H.vf H.rhoc (x' col))
      (gradDemandNoRamp H x col) x :=
  ((hasSmoothRow_coord col x).smul H.vf).minRow (hasSmoothRow_const (H.vf * H.rhoc) x) hkink

private lemma hasSmoothRow_segSupply {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u) (i : ActmMainlineIdx m) :
    HasSmoothRow (fun x' ↦ actmSegSupply H x' i) (gradSegSupply H x i) x := by
  by_cases h1 : i.val % 3 = 1
  · obtain ⟨q, rfl⟩ : ∃ q : Fin m, i = onRampMainlineIdx q :=
      ⟨⟨i.val / 3, by omega⟩, Fin.ext (by simp [val_onRampMainlineIdx]; omega)⟩
    have hqdiv : (⟨(onRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
      Fin.ext (by simp [val_onRampMainlineIdx]; omega)
    simp only [gradSegSupply, dite_eq_left_of_eq_true (eq_true h1), hqdiv]
    have hmain := hasSmoothRow_supplyNoRamp H (hs.1 (onRampMainlineIdx q))
    have hmerge : HasSmoothRow
        (fun x' ↦ onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
          (x' (Sum.inl (onRampMainlineIdx q))) (x' (Sum.inr (Sum.inl q))))
        (gradMergeFlow H x q) x :=
      (((hasSmoothRow_coord (Sum.inr (Sum.inl q)) x).smul H.vf).minRow
        (hmain.smul (H.xi q / H.wc)) (hs.2.2.2.2.1 q)).congr_fun fun x' ↦ by
        rw [onRampMergeFlow_eq_min_supply (hH.xi_nonneg q) hH.wc_pos, mainlineSupplyNoRamp_def]
    exact (hmain.sub hmerge).congr_fun fun x' ↦ by
      rw [actmSegSupply_onRamp, mainlineSupplyOnRamp_def]
  · simp only [gradSegSupply, dite_eq_right_of_eq_false (eq_false h1)]
    exact (hasSmoothRow_supplyNoRamp H (hs.1 i)).congr_fun fun x' ↦ by
      rw [actmSegSupply_def, dite_eq_right_of_eq_false (eq_false h1)]

private lemma hasSmoothRow_segDemand {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u) (i : ActmMainlineIdx m) :
    HasSmoothRow (fun x' ↦ actmSegDemand H x' i) (gradSegDemand H x i) x := by
  by_cases h2 : i.val % 3 = 2
  · obtain ⟨q, rfl⟩ : ∃ q : Fin m, i = offRampMainlineIdx q :=
      ⟨⟨i.val / 3, by omega⟩, Fin.ext (by simp [val_offRampMainlineIdx]; omega)⟩
    have hqdiv : (⟨(offRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
      Fin.ext (by simp [val_offRampMainlineIdx]; omega)
    simp only [gradSegDemand, dite_eq_left_of_eq_true (eq_true h2), hqdiv]
    have hbase := hasSmoothRow_demandNoRamp H (hs.2.1 (offRampMainlineIdx q))
    have h := (hasSmoothRow_affSupply H (Sum.inr (Sum.inr q)) x).smul (H.barBeta q / H.beta q)
    have hcheck : HasSmoothRow
        (fun x' ↦ (H.barBeta q / H.beta q) * (H.wc * (H.rhom - x' (Sum.inr (Sum.inr q)))))
        ((-(H.barBeta q / H.beta q * H.wc)) • gradCoord (Sum.inr (Sum.inr q))) x :=
      ⟨h.1, h.2.congr_fderiv (by ext y; simp [gradCoord_apply])⟩
    refine ((hbase.smul (H.barBeta q)).minRow hcheck (hs.2.2.2.2.2.2.1 q)).congr_fun fun x' ↦ ?_
    rw [actmSegDemand_offRamp, mainlineDemandOffRamp_eq_unclamped (hH.beta_mem q)
      (le_of_lt hH.peak_pos), ← min_assoc, mainlineDemandNoRamp_def]
    simp only [ActmHighway.barBeta_apply]
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (le_of_lt (hH.beta_mem q).2))]
    simp only [mul_assoc]
  · simp only [gradSegDemand, dite_eq_right_of_eq_false (eq_false h2)]
    exact (hasSmoothRow_demandNoRamp H (hs.2.1 i)).congr_fun fun x' ↦ by
      rw [actmSegDemand_def, dite_eq_right_of_eq_false (eq_false h2)]

private lemma hasSmoothRow_supplyDiff {m : ℕ} (H : ActmHighway m) {col : ActmStateIdx m}
    {x : ActmState m} (h0 : H.wc * (H.rhom - x col) ≠ H.vf * H.rhoc) :
    HasSmoothRow
      (fun x' ↦ (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - x' col) - H.vf * H.rhoc|)
      (gradSupplyDiff H x col) x := by
  have hsub := (hasSmoothRow_affSupply H col x).sub (hasSmoothRow_const (H.vf * H.rhoc) x)
  rw [sub_zero] at hsub
  exact (hsub.abs (sub_ne_zero.mpr h0)).smul (1 / (H.wc * H.segLen))

private lemma hasSmoothRow_demandDiff {m : ℕ} (H : ActmHighway m) {col : ActmStateIdx m}
    {x : ActmState m} (h0 : H.vf * x col ≠ H.vf * H.rhoc) :
    HasSmoothRow (fun x' ↦ (1 / (H.vf * H.segLen)) * |H.vf * x' col - H.vf * H.rhoc|)
      (gradDemandDiff H x col) x := by
  have hsub := ((hasSmoothRow_coord col x).smul H.vf).sub (hasSmoothRow_const (H.vf * H.rhoc) x)
  rw [sub_zero] at hsub
  exact (hsub.abs (sub_ne_zero.mpr h0)).smul (1 / (H.vf * H.segLen))

private lemma hasSmoothRow_interfaceDiff {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u)
    (i ip1 : ActmMainlineIdx m) (h0 : actmSegDemand H x i ≠ actmSegSupply H x ip1) :
    HasSmoothRow
      (fun x' ↦ (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x' i - actmSegSupply H x' ip1|)
      (gradInterfaceDiff H x i ip1) x :=
  (((hasSmoothRow_segDemand hH hs i).sub (hasSmoothRow_segSupply hH hs ip1)).abs
    (sub_ne_zero.mpr h0)).smul (1 / (H.vf * H.wc * H.segLen))

private lemma hasSmoothRow_mergeDiff {m : ℕ} (H : ActmHighway m) {x : ActmState m}
    {u : ActmInput m} (hs : IsActmSmoothPoint H x u) (q : Fin m) :
    HasSmoothRow
      (fun x' ↦ (1 / (H.vf * H.wc * H.segLen)) *
        |H.vf * x' (Sum.inr (Sum.inl q)) -
          (H.xi q / H.wc) * min (H.wc * (H.rhom - x' (Sum.inl (onRampMainlineIdx q))))
            (H.vf * H.rhoc)|)
      (gradMergeDiff H x q) x := by
  have hsup := hasSmoothRow_supplyNoRamp H (hs.1 (onRampMainlineIdx q))
  have hsub := ((hasSmoothRow_coord (Sum.inr (Sum.inl q)) x).smul H.vf).sub
    (hsup.smul (H.xi q / H.wc))
  exact (hsub.abs (sub_ne_zero.mpr (hs.2.2.2.2.1 q))).smul (1 / (H.vf * H.wc * H.segLen))

private lemma hasSmoothRow_divergeBarDiff {m : ℕ} (H : ActmHighway m) {x : ActmState m}
    {u : ActmInput m} (hs : IsActmSmoothPoint H x u) (q : Fin m) :
    HasSmoothRow
      (fun x' ↦ (1 / (H.vf * H.wc * H.segLen)) *
        |H.barBeta q * min (H.vf * x' (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) -
          (H.barBeta q / H.beta q) * (H.wc * (H.rhom - x' (Sum.inr (Sum.inr q))))|)
      (gradDivergeBarDiff H x q) x := by
  have hdem := (hasSmoothRow_demandNoRamp H (hs.2.1 (offRampMainlineIdx q))).smul (H.barBeta q)
  have haff := (hasSmoothRow_affSupply H (Sum.inr (Sum.inr q)) x).smul (H.barBeta q / H.beta q)
  have hsub := hdem.sub haff
  have hgrad : H.barBeta q • gradDemandNoRamp H x (Sum.inl (offRampMainlineIdx q)) -
      (H.barBeta q / H.beta q) • (-H.wc) • gradCoord (Sum.inr (Sum.inr q)) =
      H.barBeta q • gradDemandNoRamp H x (Sum.inl (offRampMainlineIdx q)) +
        (H.barBeta q / H.beta q * H.wc) • gradCoord (Sum.inr (Sum.inr q)) := by
    ext col; simp [gradCoord_apply, mul_assoc, div_eq_mul_inv]
  rw [hgrad] at hsub
  exact (hsub.abs (sub_ne_zero.mpr (hs.2.2.2.2.2.2.1 q))).smul (1 / (H.vf * H.wc * H.segLen))

private lemma hasSmoothRow_divergeUnitDiff {m : ℕ} (H : ActmHighway m) {x : ActmState m}
    {u : ActmInput m} (hs : IsActmSmoothPoint H x u) (q : Fin m) :
    HasSmoothRow
      (fun x' ↦ (1 / (H.vf * H.wc * H.segLen)) *
        |min (H.vf * x' (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) -
          (1 / H.beta q) * (H.wc * (H.rhom - x' (Sum.inr (Sum.inr q))))|)
      (gradDivergeUnitDiff H x q) x := by
  have hdem := hasSmoothRow_demandNoRamp H (hs.2.1 (offRampMainlineIdx q))
  have haff := (hasSmoothRow_affSupply H (Sum.inr (Sum.inr q)) x).smul (1 / H.beta q)
  have hsub := hdem.sub haff
  have hgrad : gradDemandNoRamp H x (Sum.inl (offRampMainlineIdx q)) -
      (1 / H.beta q) • (-H.wc) • gradCoord (Sum.inr (Sum.inr q)) =
      gradDemandNoRamp H x (Sum.inl (offRampMainlineIdx q)) +
        (1 / H.beta q * H.wc) • gradCoord (Sum.inr (Sum.inr q)) := by
    ext col; simp [gradCoord_apply]
  rw [hgrad] at hsub
  exact (hsub.abs (sub_ne_zero.mpr (hs.2.2.2.2.2.1 q))).smul (1 / (H.vf * H.wc * H.segLen))

private lemma hasSmoothRow_actmNonlinBlockNat {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u)
    (idx : ActmStateIdx m) (k : ℕ) :
    HasSmoothRow (fun x' ↦ actmNonlinBlockNat H x' u idx k)
      (actmNonlinJacobianRowNat H x u idx k) x := by
  have hm := hH.hm
  have hm0 : 0 < m := hm
  rcases idx with i | (q | q)
  · rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, hq, _⟩ | ⟨q, hq, _⟩ | ⟨q, hq, _⟩
    · subst hq
      by_cases hq0 : q.val = 0
      · have hqe : q = 0 := Fin.ext hq0; subst hqe
        refine (?_ : HasSmoothRow _ _ x).congr_fun fun x' ↦
          actmNonlinBlockNat_noRamp_zero H x' u hm k
        simp only [actmNonlinJacobianRowNat, val_noRampMainlineIdx, Fin.val_zero, Nat.mul_zero,
          ↓reduceIte, dite_eq_left_of_eq_true (eq_true hm0)]
        match k with
        | 0 =>
          have hsub := (hasSmoothRow_const (u (Sum.inl 0)) x).sub
            (hasSmoothRow_segSupply hH hs (noRampMainlineIdx 0))
          rw [zero_sub] at hsub
          exact (hsub.abs (sub_ne_zero.mpr hs.2.2.2.2.2.2.2.1)).smul (1 / (H.wc * H.segLen))
        | 1 =>
          have h0 := hs.2.2.2.2.2.2.2.2.2.1 ⟨0, hm0⟩
          have hc : (⟨0, hm0⟩ : Fin m).castSucc = 0 := Fin.ext rfl
          rw [hc] at h0; exact hasSmoothRow_interfaceDiff hH hs _ _ h0
        | 2 => exact hasSmoothRow_supplyDiff H (hs.1 _)
        | 3 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
        | 4 => exact hasSmoothRow_supplyDiff H (hs.1 _)
        | 5 => exact hasSmoothRow_mergeDiff H hs ⟨0, hm0⟩
        | 6 => exact hasSmoothRow_const _ x
        | _ + 7 => exact hasSmoothRow_const 0 x
      · by_cases hqm : q.val = m
        · have hqe : q = Fin.last m := Fin.ext hqm; subst hqe
          have hi0 : (noRampMainlineIdx (Fin.last m)).val ≠ 0 := by
            rw [val_noRampMainlineIdx, Fin.val_last]; omega
          have hiN : (noRampMainlineIdx (Fin.last m)).val = 3 * m := by
            rw [val_noRampMainlineIdx, Fin.val_last]
          refine (?_ : HasSmoothRow _ _ x).congr_fun fun x' ↦
            actmNonlinBlockNat_noRamp_last H x' u hm k
          simp only [actmNonlinJacobianRowNat, hi0, ↓reduceIte,
            dite_eq_left_of_eq_true (eq_true hiN), dite_eq_left_of_eq_true (eq_true hm0)]
          let qm1 : Fin m := ⟨m - 1, by omega⟩
          match k with
          | 0 =>
            have h0 := hs.2.2.2.2.2.2.2.2.2.2.2.1 qm1
            have hs1 : qm1.succ = Fin.last m := Fin.ext (by simp [qm1]; omega)
            rw [hs1] at h0; exact hasSmoothRow_interfaceDiff hH hs _ _ h0
          | 1 =>
            have hsub := (hasSmoothRow_segDemand hH hs (noRampMainlineIdx (Fin.last m))).sub
              (hasSmoothRow_const (u (Sum.inl 1)) x)
            rw [sub_zero] at hsub
            exact (hsub.abs (sub_ne_zero.mpr hs.2.2.2.2.2.2.2.2.1)).smul (1 / (H.vf * H.segLen))
          | 2 => exact hasSmoothRow_divergeBarDiff H hs qm1
          | 3 => exact hasSmoothRow_supplyDiff H (hs.1 _)
          | 4 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
          | 5 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
          | 6 => exact hasSmoothRow_const _ x
          | _ + 7 => exact hasSmoothRow_const 0 x
        · have hqp : 0 < q.val := Nat.pos_of_ne_zero hq0
          have hql : q.val < m := by omega
          have hi0 : (noRampMainlineIdx q).val ≠ 0 := by rw [val_noRampMainlineIdx]; omega
          have hiN : (noRampMainlineIdx q).val ≠ 3 * m := by rw [val_noRampMainlineIdx]; omega
          have h1 : (noRampMainlineIdx q).val % 3 ≠ 1 := by
            rw [noRampMainlineIdx_mod_three]; decide
          have h2 : (noRampMainlineIdx q).val % 3 ≠ 2 := by
            rw [noRampMainlineIdx_mod_three]; decide
          have hdiv : (noRampMainlineIdx q).val / 3 = q.val := by
            rw [val_noRampMainlineIdx]; omega
          refine (?_ : HasSmoothRow _ _ x).congr_fun fun x' ↦
            actmNonlinBlockNat_noRamp_interior H x' u hqp hql k
          simp only [actmNonlinJacobianRowNat, hi0, ↓reduceIte,
            dite_eq_right_of_eq_false (eq_false hiN), dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2), hdiv]
          let qm1 : Fin m := ⟨q.val - 1, by omega⟩
          let q0 : Fin m := ⟨q.val, hql⟩
          match k with
          | 0 =>
            have h0 := hs.2.2.2.2.2.2.2.2.2.2.2.1 qm1
            have hs1 : qm1.succ = q := Fin.ext (by simp [qm1]; omega)
            rw [hs1] at h0; exact hasSmoothRow_interfaceDiff hH hs _ _ h0
          | 1 =>
            have h0 := hs.2.2.2.2.2.2.2.2.2.1 q0
            have hc : q0.castSucc = q := Fin.ext rfl
            rw [hc] at h0; exact hasSmoothRow_interfaceDiff hH hs _ _ h0
          | 2 => exact hasSmoothRow_divergeBarDiff H hs qm1
          | 3 => exact hasSmoothRow_supplyDiff H (hs.1 _)
          | 4 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
          | 5 => exact hasSmoothRow_supplyDiff H (hs.1 _)
          | 6 => exact hasSmoothRow_mergeDiff H hs q0
          | 7 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
          | 8 => exact hasSmoothRow_const _ x
          | _ + 9 => exact hasSmoothRow_const 0 x
    · subst hq
      have hi0 : (onRampMainlineIdx q).val ≠ 0 := by rw [val_onRampMainlineIdx]; omega
      have hiN : (onRampMainlineIdx q).val ≠ 3 * m := by rw [val_onRampMainlineIdx]; omega
      have h1 : (onRampMainlineIdx q).val % 3 = 1 := onRampMainlineIdx_mod_three q
      have hqdiv : (⟨(onRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
        Fin.ext (by simp [val_onRampMainlineIdx]; omega)
      simp only [actmNonlinBlockNat_onRamp, actmNonlinJacobianRowNat, hi0, ↓reduceIte,
        dite_eq_right_of_eq_false (eq_false hiN), dite_eq_left_of_eq_true (eq_true h1), hqdiv]
      match k with
      | 0 => exact hasSmoothRow_interfaceDiff hH hs _ _ (hs.2.2.2.2.2.2.2.2.2.1 q)
      | 1 => exact hasSmoothRow_interfaceDiff hH hs _ _ (hs.2.2.2.2.2.2.2.2.2.2.1 q)
      | 2 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
      | 3 => exact hasSmoothRow_supplyDiff H (hs.1 _)
      | 4 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
      | 5 => exact hasSmoothRow_supplyDiff H (hs.1 _)
      | 6 => exact hasSmoothRow_mergeDiff H hs q
      | 7 => exact hasSmoothRow_supplyDiff H (hs.1 _)
      | 8 => exact hasSmoothRow_const _ x
      | _ + 9 => exact hasSmoothRow_const 0 x
    · subst hq
      have hi0 : (offRampMainlineIdx q).val ≠ 0 := by rw [val_offRampMainlineIdx]; omega
      have hiN : (offRampMainlineIdx q).val ≠ 3 * m := by rw [val_offRampMainlineIdx]; omega
      have h1 : (offRampMainlineIdx q).val % 3 ≠ 1 := by rw [offRampMainlineIdx_mod_three]; decide
      have h2 : (offRampMainlineIdx q).val % 3 = 2 := offRampMainlineIdx_mod_three q
      have hqdiv : (⟨(offRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
        Fin.ext (by simp [val_offRampMainlineIdx]; omega)
      simp only [actmNonlinBlockNat_offRamp, actmNonlinJacobianRowNat, hi0, ↓reduceIte,
        dite_eq_right_of_eq_false (eq_false hiN), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_left_of_eq_true (eq_true h2), hqdiv]
      match k with
      | 0 => exact hasSmoothRow_interfaceDiff hH hs _ _ (hs.2.2.2.2.2.2.2.2.2.2.1 q)
      | 1 => exact hasSmoothRow_interfaceDiff hH hs _ _ (hs.2.2.2.2.2.2.2.2.2.2.2.1 q)
      | 2 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
      | 3 => exact hasSmoothRow_supplyDiff H (hs.1 _)
      | 4 => exact hasSmoothRow_divergeUnitDiff H hs q
      | 5 => exact hasSmoothRow_supplyDiff H (hs.1 _)
      | 6 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
      | 7 => exact hasSmoothRow_const _ x
      | _ + 8 => exact hasSmoothRow_const 0 x
  · simp only [actmNonlinBlockNat_onRampCell, actmNonlinJacobianRowNat]
    match k with
    | 0 =>
      have hsub := (hasSmoothRow_supplyNoRamp H (hs.2.2.1 q)).sub
        (hasSmoothRow_const (u (Sum.inr (Sum.inl q))) x)
      rw [sub_zero] at hsub
      exact (hsub.abs (sub_ne_zero.mpr (hs.2.2.2.2.2.2.2.2.2.2.2.2.1 q))).smul
        (1 / (H.wc * H.segLen))
    | 1 => exact hasSmoothRow_mergeDiff H hs q
    | 2 => exact hasSmoothRow_supplyDiff H (hs.2.2.1 q)
    | 3 => exact hasSmoothRow_supplyDiff H (hs.1 _)
    | 4 => exact hasSmoothRow_const _ x
    | _ + 5 => exact hasSmoothRow_const 0 x
  · simp only [actmNonlinBlockNat_offRampCell, actmNonlinJacobianRowNat]
    match k with
    | 0 => exact hasSmoothRow_interfaceDiff hH hs _ _ (hs.2.2.2.2.2.2.2.2.2.2.2.1 q)
    | 1 =>
      have hsub := (hasSmoothRow_demandNoRamp H (hs.2.2.2.1 q)).sub
        (hasSmoothRow_const (u (Sum.inr (Sum.inr q))) x)
      rw [sub_zero] at hsub
      exact (hsub.abs (sub_ne_zero.mpr (hs.2.2.2.2.2.2.2.2.2.2.2.2.2 q))).smul
        (1 / (H.vf * H.segLen))
    | 2 => exact hasSmoothRow_divergeUnitDiff H hs q
    | 3 => exact hasSmoothRow_supplyDiff H (hs.1 _)
    | 4 => exact hasSmoothRow_demandDiff H (hs.2.2.2.1 q)
    | 5 => exact hasSmoothRow_demandDiff H (hs.2.1 _)
    | 6 => exact hasSmoothRow_const _ x
    | _ + 7 => exact hasSmoothRow_const 0 x

/-- On the open smooth locus `IsActmSmoothPoint H x u` of any well-posed highway `H`, the stacked
nonlinearity `x' ↦ actmNonlinMap H x' u` is $C^1$ at `x`. -/
theorem contDiffAt_actmNonlinMap {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u) :
    ContDiffAt ℝ 1 (fun x' ↦ actmNonlinMap H x' u) x := by
  have hpi : ContDiffAt ℝ 1
      (fun (x' : ActmState m) (p : ActmNonlinIdx m) ↦ actmNonlinBlock H x' u p.1 p.2) x := by
    rw [contDiffAt_pi]; exact fun p ↦ (hasSmoothRow_actmNonlinBlockNat hH hs p.1 p.2.val).1
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ActmNonlinIdx m ↦ ℝ)).symm
  exact e.contDiff.contDiffAt.comp x hpi

/-- On the open smooth locus `IsActmSmoothPoint H x u` of any well-posed highway `H`, the stacked
nonlinearity `x' ↦ actmNonlinMap H x' u` has exact Fréchet derivative
`euclidCLMOfMatrix (actmNonlinJacobian H x u)` at `x`. -/
theorem hasFDerivAt_actmNonlinMap {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u) :
    HasFDerivAt (fun x' ↦ actmNonlinMap H x' u)
      (euclidCLMOfMatrix (actmNonlinJacobian H x u)) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro p; rw [hasFDerivWithinAt_univ]
  refine (hasSmoothRow_actmNonlinBlockNat hH hs p.1 p.2.val).2.congr_fderiv ?_
  ext y; simp [ofLp_euclidCLMOfMatrix_apply, Matrix.mulVec, dotProduct]

/-- On the open smooth locus `IsActmSmoothPoint H x u` of any well-posed highway `H`, the one-step
ACTM evolution `x' ↦ actmNextState H x' u` has exact Fréchet derivative
`euclidCLMOfMatrix (actmLinearMatrix H + actmNonlinDistMatrix H * actmNonlinJacobian H x u)`
at `x`. -/
theorem hasFDerivAt_actmNextState {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    {x : ActmState m} {u : ActmInput m} (hs : IsActmSmoothPoint H x u) :
    HasFDerivAt (fun x' ↦ actmNextState H x' u)
      (euclidCLMOfMatrix
        (actmLinearMatrix H + actmNonlinDistMatrix H * actmNonlinJacobian H x u)) x := by
  have hA := (euclidCLMOfMatrix (actmLinearMatrix H)).hasFDerivAt (x := x)
  have hG := (euclidCLMOfMatrix (actmNonlinDistMatrix H)).hasFDerivAt.comp x
    (hasFDerivAt_actmNonlinMap hH hs)
  have hsum := (hA.add hG).add_const (WithLp.toLp 2 (actmInputMatrix H *ᵥ u.ofLp))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_) |>.congr_fderiv ?_
  · rw [actmNextState_eq_stateSpace hH x' u]; ext idx; simp
  · rw [euclidCLMOfMatrix_add, euclidCLMOfMatrix_mul]

/-- Intended-domain non-vacuity: for every well-posed stretched highway `H`, there exist an
admissible state `x ∈ actmStateRegion H` and an admissible input `u ∈ actmInputRegion H` lying in
the open smooth locus `IsActmSmoothPoint H x u`. -/
theorem exists_actmSmoothPoint_in_operatingRegion {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) :
    ∃ x ∈ actmStateRegion H, ∃ u ∈ actmInputRegion H, IsActmSmoothPoint H x u := by
  let x : ActmState m := WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inr (Sum.inl q) => if H.xi q = 0 then H.rhoc / 2 else 0
    | _ => 0
  let u : ActmInput m := WithLp.toLp 2 fun _ ↦ (1 / 2) * (H.vf * H.rhoc)
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hrhoc := hH.rhoc_pos
  have hrhom := hH.rhom_pos; have hlt := hH.rhoc_lt_rhom; have hfd := hH.fd_eq
  have hpeak := hH.peak_pos
  have hcap_gt : H.vf * H.rhoc < H.wc * H.rhom := by
    have := mul_lt_mul_of_pos_left (by linarith : H.rhom - H.rhoc < H.rhom) hwc; linarith
  have hm_sup0 : min (H.wc * (H.rhom - 0)) (H.vf * H.rhoc) = H.vf * H.rhoc := by
    rw [sub_zero, min_eq_right (le_of_lt hcap_gt)]
  have hm_dem0 : min (H.vf * 0) (H.vf * H.rhoc) = 0 := by
    rw [mul_zero, min_eq_left (le_of_lt hpeak)]
  have hx_mem : x ∈ actmStateRegion H := by
    rintro (i | q | q)
    · exact ⟨le_rfl, le_of_lt hrhom⟩
    · change (if H.xi q = 0 then H.rhoc / 2 else 0) ∈ Set.Icc 0 H.rhom
      split_ifs <;> constructor <;> linarith
    · exact ⟨le_rfl, le_of_lt hrhom⟩
  have hu_mem : u ∈ actmInputRegion H := fun _ ↦ by
    change (1 / 2) * (H.vf * H.rhoc) ∈ Set.Icc 0 (H.vf * H.rhoc); constructor <;> linarith
  have hsup_hat : ∀ q : Fin m, H.vf * H.rhoc < H.wc * (H.rhom - x (Sum.inr (Sum.inl q))) := by
    intro q; change H.vf * H.rhoc < H.wc * (H.rhom - if H.xi q = 0 then H.rhoc / 2 else 0)
    split_ifs
    · have := mul_lt_mul_of_pos_left (by linarith : H.rhom - H.rhoc < H.rhom - H.rhoc / 2) hwc
      linarith
    · rw [sub_zero]; exact hcap_gt
  have hdem_zero : ∀ i : ActmMainlineIdx m, actmSegDemand H x i = 0 := by
    intro i; rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
    · simp only [actmSegDemand_noRamp, mainlineDemandNoRamp_def]; exact hm_dem0
    · simp only [actmSegDemand_onRamp, mainlineDemandNoRamp_def]; exact hm_dem0
    · simp only [actmSegDemand_offRamp, mainlineDemandOffRamp_def, offRampSupply_def]
      change min ((1 - H.beta q) * H.vf * 0) _ = 0; rw [mul_zero]
      refine min_eq_left (le_min (mul_nonneg (mul_nonneg (le_of_lt (hH.barBeta_pos q))
        (le_of_lt hvf)) (le_of_lt hrhoc)) ?_)
      exact mul_nonneg (div_nonneg (le_of_lt (hH.barBeta_pos q)) (le_of_lt (hH.beta_pos q)))
        (le_min (by change 0 ≤ H.wc * (H.rhom - 0); linarith) (le_of_lt hpeak))
  have hsup_cap : ∀ i : ActmMainlineIdx m, actmSegSupply H x i = H.vf * H.rhoc := by
    intro i; rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
    · simp only [actmSegSupply_noRamp, mainlineSupplyNoRamp_def]; exact hm_sup0
    · simp only [actmSegSupply_onRamp, mainlineSupplyOnRamp_def, mainlineSupplyNoRamp_def]
      rw [onRampMergeFlow_eq_min_supply (hH.xi_nonneg q) hwc]
      change min (H.wc * (H.rhom - 0)) (H.vf * H.rhoc) -
        min (H.vf * (if H.xi q = 0 then H.rhoc / 2 else 0))
          ((H.xi q / H.wc) * min (H.wc * (H.rhom - 0)) (H.vf * H.rhoc)) = H.vf * H.rhoc
      rw [hm_sup0]
      have hm0 : min (H.vf * (if H.xi q = 0 then H.rhoc / 2 else 0))
          ((H.xi q / H.wc) * (H.vf * H.rhoc)) = 0 := by
        split_ifs with hxi
        · rw [hxi, zero_div, zero_mul]; exact min_eq_right (by linarith)
        · rw [mul_zero]; exact min_eq_left (mul_nonneg
            (div_nonneg (hH.xi_nonneg q) (le_of_lt hwc)) (le_of_lt hpeak))
      rw [hm0, sub_zero]
    · simp only [actmSegSupply_offRamp, mainlineSupplyNoRamp_def]; exact hm_sup0
  refine ⟨x, hx_mem, u, hu_mem, isActmSmoothPoint_iff.mpr
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; change H.wc * (H.rhom - 0) ≠ H.vf * H.rhoc; linarith
  · intro i; change H.vf * 0 ≠ H.vf * H.rhoc; linarith
  · exact fun q ↦ ne_of_gt (hsup_hat q)
  · intro q; change H.vf * 0 ≠ H.vf * H.rhoc; linarith
  · intro q
    change H.vf * (if H.xi q = 0 then H.rhoc / 2 else 0) ≠
      (H.xi q / H.wc) * min (H.wc * (H.rhom - 0)) (H.vf * H.rhoc)
    rw [hm_sup0]; split_ifs with hxi
    · rw [hxi, zero_div, zero_mul]
      have : H.vf * (H.rhoc / 2) = (1 / 2) * (H.vf * H.rhoc) := by ring
      linarith
    · rw [mul_zero]
      exact ne_of_lt (mul_pos (div_pos (lt_of_le_of_ne (hH.xi_nonneg q) (Ne.symm hxi)) hwc) hpeak)
  · intro q; change min (H.vf * 0) (H.vf * H.rhoc) ≠ (1 / H.beta q) * (H.wc * (H.rhom - 0))
    rw [hm_dem0, sub_zero]
    exact ne_of_lt (mul_pos (one_div_pos.mpr (hH.beta_pos q)) (mul_pos hwc hrhom))
  · intro q
    change H.barBeta q * min (H.vf * 0) (H.vf * H.rhoc) ≠
      (H.barBeta q / H.beta q) * (H.wc * (H.rhom - 0))
    rw [hm_dem0, mul_zero, sub_zero]
    exact ne_of_lt (mul_pos (div_pos (hH.barBeta_pos q) (hH.beta_pos q)) (mul_pos hwc hrhom))
  · rw [hsup_cap]; change (1 / 2) * (H.vf * H.rhoc) ≠ H.vf * H.rhoc; linarith
  · rw [hdem_zero]; change 0 ≠ (1 / 2) * (H.vf * H.rhoc); linarith
  · intro q; rw [hdem_zero, hsup_cap]; linarith
  · intro q; rw [hdem_zero, hsup_cap]; linarith
  · intro q; rw [hdem_zero, hsup_cap]; linarith
  · intro q; rw [mainlineSupplyNoRamp_def, min_eq_right (le_of_lt (hsup_hat q))]
    change H.vf * H.rhoc ≠ (1 / 2) * (H.vf * H.rhoc); linarith
  · intro q; rw [mainlineDemandNoRamp_def]
    change min (H.vf * 0) (H.vf * H.rhoc) ≠ (1 / 2) * (H.vf * H.rhoc)
    rw [hm_dem0]; linarith

end Papers.arxiv_2110_00912
