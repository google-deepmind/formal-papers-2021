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
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2103_17029.OrthogonalModel
public import Papers.arxiv_2103_17029.UnitaryHeteroEstimates
public import Papers.arxiv_2103_17029.UnitaryRelativeEstimates
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.IsBounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heterogeneous DSOM Differential Bounds & Practical Aggregation (`arXiv:2103.17029v1` App. C.2)

Formalization of the first half of Appendix C.2 (`ll. 1864–1948`) of Ha–Kim–Park
(*Existence and emergent dynamics of quadratically separable states to the Lohe tensor model*,
`arXiv:2103.17029v1`):
- Repaired `Lemma C.1` (`Eq. (C.11)`), with `M = max(L, L̃)`, Frobenius frequency diameters
  `D_F(Ω), D_F(Ψ)`, and sharp `(8|n| + 18) M F` linear-in-`M` coefficient.
- Auxiliary cubic `dsomCubicG` (`Eq. (C.13)`), critical point `dsomCritS` (`l. 1938`), critical
  coupling `dsomKappaC` (`Eq. (C.14)`), unique positive root pair `0 ≤ ν₁ < s_* < ν₂`
  (`Eq. (C.15)`), finite-time entrance barrier `L(t) < b` (`b ∈ (ν₁, ν₂)`), and
  `Proposition C.1` (`lim_{κ → ∞} limsup_{t → ∞} L(t) = 0`).

## Main declarations

- **Differential inequalities (`Lemma C.1`)**: `repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt`,
  `repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt_slack`,
  `repaired_lemmaC_1_dsomRelAgg_hasDerivWithinAt`.
- **Cubic thresholds & `Proposition C.1`**: `dsomCubicG`, `dsomCritS`, `dsomKappaC`,
  `IsDSOMCubicRootPair`, `dsomCritS_pos_and_dsomCubicG_pos`, `existsUnique_dsomCubicRootPair`,
  `dsomTotalAgg_nonneg`, `dsomTotalAgg_upper_bound`, `dsomSkew_eq_half_sq_dsomDiam`,
  `dsomTotalAgg_eventually_lt_of_lt_nu2`, `dsomTotalAgg_eventually_lt_of_le_nu2`,
  `propC_1_practical_aggregation`.

## Source correspondence

- Repaired `Lemma C.1` (`main.tex` ll. 1891–1899):
  `repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt`,
  `repaired_lemmaC_1_dsomRelAgg_hasDerivWithinAt`.
- `Proposition C.1` & Remark C.2 (`main.tex` ll. 1904–1948):
  `dsomCubicG`, `dsomCritS`, `dsomKappaC`, `IsDSOMCubicRootPair`,
  `existsUnique_dsomCubicRootPair`, `dsomTotalAgg_eventually_lt_of_lt_nu2`,
  `propC_1_practical_aggregation`.

## Formalization Notes

- `Lemma C.1(2)` (`Eq. (C.11)_2`, `main.tex:1896`) writes `L` instead of `M = max(L, L̃)`,
  `(4n + 22)` instead of `(8n + 18)` (inherited from `Lemma B.2` / `Lemma 4.2`), and `‖·‖_∞`
  instead of Frobenius frequency diameter `D_F` (counterexample to single-`L` on `SO(2) × SO(2)`
  in `ErrataEstimates.lean`).
- `Proposition C.1` (`Eq. (C.12)`) uses `1 ≤ m ≤ n` from `Lemma C.1(1)`.
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### 1. Differential Inequalities for Heterogeneous DSOM -/

section LemmaC1

variable {N : ℕ} {n m : Type u} [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Along any heterogeneous double-sphere special-orthogonal trajectory with `0 ≤ κ`,
`|m| ≤ |n|`, and `dsomFreqDiam Ψ ≤ dsomFreqDiam Ω`, the total aggregation functional
`L(t) = dsomTotalAgg (U t) (V t)` has right-hand derivative bounded by
`2(1 + 3√|n|) D_F(Ω) - 2κ|m| L + κ(4|n| + 9) L^2 + κ(2|n| + 8/3) L^3`. -/
theorem repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n) (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dsomTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ 2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dsomFreqDiam Ω -
        2 * κ * (Fintype.card m : ℝ) * dsomTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dsomTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dsomTotalAgg (U t) (V t) ^ 3 := by
  have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
  have hFG : dmFreqDiam (fun j ↦ Complex.I • realToComplexMat (Ψ j)) ≤
      dmFreqDiam (fun j ↦ Complex.I • realToComplexMat (Ω j)) := by
    rwa [dmFreqDiam_I_smul_realToComplexMat, dmFreqDiam_I_smul_realToComplexMat]
  obtain ⟨dL, hdL, hle⟩ := symm_hetero_dmTotalAgg_hasDerivWithinAt hκ hmn hFG hdum ht
    (fun a b ↦ realToComplexMat_inner_comm (U t a) (U t b))
    (fun a b ↦ realToComplexMat_inner_comm (V t a) (V t b))
  have hcongr : (fun s ↦ dmTotalAgg (fun j ↦ realToComplexMat (U s j))
      (fun j ↦ realToComplexMat (V s j))) = fun s ↦ dsomTotalAgg (U s) (V s) :=
    funext fun s ↦ dmTotalAgg_realToComplexMat (U s) (V s)
  rw [hcongr] at hdL
  rw [dmTotalAgg_realToComplexMat, dmFreqDiam_I_smul_realToComplexMat] at hle
  exact ⟨dL, hdL, hle⟩

/-- Heterogeneous DSOM `Lemma C.1(1)` derivative bound retaining the quadratic slack
`-2 κ |n| (dsomSkew (U t) + dsomSkew (V t))^2`. -/
theorem repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt_slack
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n) (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dsomTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ 2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dsomFreqDiam Ω -
        2 * κ * (Fintype.card m : ℝ) * dsomTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dsomTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dsomTotalAgg (U t) (V t) ^ 3 -
        2 * κ * (Fintype.card n : ℝ) * (dsomSkew (U t) + dsomSkew (V t)) ^ 2 := by
  have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
  have hFG : dmFreqDiam (fun j ↦ Complex.I • realToComplexMat (Ψ j)) ≤
      dmFreqDiam (fun j ↦ Complex.I • realToComplexMat (Ω j)) := by
    rwa [dmFreqDiam_I_smul_realToComplexMat, dmFreqDiam_I_smul_realToComplexMat]
  obtain ⟨dL, hdL, hle⟩ := symm_hetero_dmTotalAgg_hasDerivWithinAt_slack hκ hmn hFG hdum ht
    (fun a b ↦ realToComplexMat_inner_comm (U t a) (U t b))
    (fun a b ↦ realToComplexMat_inner_comm (V t a) (V t b))
  have hcongr : (fun s ↦ dmTotalAgg (fun j ↦ realToComplexMat (U s j))
      (fun j ↦ realToComplexMat (V s j))) = fun s ↦ dsomTotalAgg (U s) (V s) :=
    funext fun s ↦ dmTotalAgg_realToComplexMat (U s) (V s)
  rw [hcongr] at hdL
  rw [dmTotalAgg_realToComplexMat, dmSkew_realToComplexMat, dmSkew_realToComplexMat,
    dmFreqDiam_I_smul_realToComplexMat] at hle
  exact ⟨dL, hdL, hle⟩

/-- Along any two heterogeneous double-sphere special-orthogonal trajectories with `0 ≤ κ` and
`|m| ≤ |n|`, the two-solution relative functional
`F(t) = dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)` has right-hand derivative bounded by
`(-2|m|κ + max(D_F(Ω), D_F(Ψ))) F + κ(8|n| + 18) M F + 20 κ M^2 F`, where `M = max(L, L̃)`. -/
theorem repaired_lemmaC_1_dsomRelAgg_hasDerivWithinAt
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n)
    {U Utilde : ℝ → Fin N → Matrix n n ℝ} {V Vtilde : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hUVt : IsDSOMSol Ω Ψ κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let M := max (dsomTotalAgg (U t) (V t)) (dsomTotalAgg (Utilde t) (Vtilde t))
    let F := dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)
    ∃ dF : ℝ,
      HasDerivWithinAt (fun s ↦ dsomRelAgg (U s) (Utilde s) (V s) (Vtilde s)) dF (Set.Ici t) t ∧
      dF ≤ (-2 * (Fintype.card m : ℝ) * κ + max (dsomFreqDiam Ω) (dsomFreqDiam Ψ)) * F +
        κ * (8 * (Fintype.card n : ℝ) + 18) * M * F +
        20 * κ * M ^ 2 * F := by
  intro M F
  have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
  have hdumt := isDUMSol_realToComplexMat_of_isDSOMSol hUVt
  obtain ⟨dF, hdF, hle⟩ := symm_dmRelAgg_hasDerivWithinAt hκ hmn hdum hdumt ht
    (fun a b ↦ realToComplexMat_inner_comm (U t a) (U t b))
    (fun a b ↦ realToComplexMat_inner_comm (Utilde t a) (Utilde t b))
    (fun a b ↦ realToComplexMat_inner_comm (V t a) (V t b))
    (fun a b ↦ realToComplexMat_inner_comm (Vtilde t a) (Vtilde t b))
  have hcongr : (fun s ↦ dmRelAgg (fun j ↦ realToComplexMat (U s j))
      (fun j ↦ realToComplexMat (Utilde s j)) (fun j ↦ realToComplexMat (V s j))
      (fun j ↦ realToComplexMat (Vtilde s j))) =
      fun s ↦ dsomRelAgg (U s) (Utilde s) (V s) (Vtilde s) :=
    funext fun s ↦ dmRelAgg_realToComplexMat (U s) (Utilde s) (V s) (Vtilde s)
  rw [hcongr] at hdF
  rw [dmTotalAgg_realToComplexMat, dmTotalAgg_realToComplexMat, dmRelAgg_realToComplexMat,
    dmFreqDiam_I_smul_realToComplexMat, dmFreqDiam_I_smul_realToComplexMat] at hle
  exact ⟨dF, hdF, hle⟩

end LemmaC1

/-! ### 2. Cubic Polynomial, Entrance-Time Barrier & Practical Aggregation -/

/-- Auxiliary cubic polynomial `g(s) = 2 m s - (4n + 9) s^2 - (2n + 8/3) s^3` governing
dissipation of the special-orthogonal total aggregation functional. -/
noncomputable def dsomCubicG (n m : ℕ) (s : ℝ) : ℝ :=
  2 * (m : ℝ) * s - (4 * (n : ℝ) + 9) * s ^ 2 - (2 * (n : ℝ) + 8 / 3) * s ^ 3

theorem dsomCubicG_def (n m : ℕ) (s : ℝ) :
    dsomCubicG n m s =
      2 * (m : ℝ) * s - (4 * (n : ℝ) + 9) * s ^ 2 - (2 * (n : ℝ) + 8 / 3) * s ^ 3 := by rfl

/-- Positive local-maximum abscissa `s_*` of `dsomCubicG n m`. -/
noncomputable def dsomCritS (n m : ℕ) : ℝ :=
  (-(4 * (n : ℝ) + 9) +
    Real.sqrt ((4 * (n : ℝ) + 9) ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
    (6 * (n : ℝ) + 8)

theorem dsomCritS_def (n m : ℕ) :
    dsomCritS n m =
      (-(4 * (n : ℝ) + 9) +
        Real.sqrt ((4 * (n : ℝ) + 9) ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
        (6 * (n : ℝ) + 8) := by rfl

/-- Critical coupling threshold `κ_c = 2(1 + 3√n) DΩ / dsomCubicG n m (dsomCritS n m)`. -/
noncomputable def dsomKappaC (n m : ℕ) (DΩ : ℝ) : ℝ :=
  2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / dsomCubicG n m (dsomCritS n m)

theorem dsomKappaC_def (n m : ℕ) (DΩ : ℝ) :
    dsomKappaC n m DΩ =
      2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / dsomCubicG n m (dsomCritS n m) := by rfl

/-- Characterization of the non-negative root pair `(ν₁, ν₂)` of
`dsomCubicG n m s = 2(1 + 3√n) DΩ / κ` straddling `dsomCritS n m`. -/
def IsDSOMCubicRootPair (n m : ℕ) (DΩ κ ν₁ ν₂ : ℝ) : Prop :=
  0 ≤ ν₁ ∧ ν₁ < dsomCritS n m ∧ dsomCritS n m < ν₂ ∧ ν₂ ≤ dsomAlpha n m ∧
    dsomCubicG n m ν₁ = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ ∧
    dsomCubicG n m ν₂ = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ ∧
    (∀ s ∈ Set.Ioo ν₁ ν₂, 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ < dsomCubicG n m s) ∧
    (∀ s > 0, dsomCubicG n m s = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ → s ≤ ν₂)

theorem isDSOMCubicRootPair_iff (n m : ℕ) (DΩ κ ν₁ ν₂ : ℝ) :
    IsDSOMCubicRootPair n m DΩ κ ν₁ ν₂ ↔
      0 ≤ ν₁ ∧ ν₁ < dsomCritS n m ∧ dsomCritS n m < ν₂ ∧ ν₂ ≤ dsomAlpha n m ∧
        dsomCubicG n m ν₁ = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ ∧
        dsomCubicG n m ν₂ = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ ∧
        (∀ s ∈ Set.Ioo ν₁ ν₂, 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ < dsomCubicG n m s) ∧
        (∀ s > 0, dsomCubicG n m s = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ → s ≤ ν₂) := by rfl

private lemma dsomCritS_quad_eq (n m : ℕ) :
    (6 * (n : ℝ) + 8) * dsomCritS n m ^ 2 + 2 * (4 * (n : ℝ) + 9) * dsomCritS n m =
      2 * (m : ℝ) := by
  set b := 4 * (n : ℝ) + 9
  set a := 6 * (n : ℝ) + 8
  have ha : a ≠ 0 := by positivity
  have hdisc : 0 ≤ b ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4) := by positivity
  have hs : a * dsomCritS n m + b = Real.sqrt (b ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
    rw [dsomCritS_def]
    change a * ((-b + Real.sqrt (b ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4))) / a) + b = _
    rw [mul_div_cancel₀ _ ha]; ring
  have hsq := congrArg (· ^ 2) hs
  rw [Real.sq_sqrt hdisc] at hsq
  have hid : a * ((6 * (n : ℝ) + 8) * dsomCritS n m ^ 2 +
      2 * (4 * (n : ℝ) + 9) * dsomCritS n m - 2 * (m : ℝ)) =
      (a * dsomCritS n m + b) ^ 2 - (b ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
    dsimp [a, b]; ring
  have h0 : a * ((6 * (n : ℝ) + 8) * dsomCritS n m ^ 2 +
      2 * (4 * (n : ℝ) + 9) * dsomCritS n m - 2 * (m : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h ha
  · linarith

/-- Positivity, monotonicity, and secant lower bound of `dsomCubicG n m` relative to `dsomCritS n m`
when `1 ≤ m`. -/
theorem dsomCritS_pos_and_dsomCubicG_pos {n m : ℕ} (hm : 1 ≤ m) :
    0 < dsomCritS n m ∧ 0 < dsomCubicG n m (dsomCritS n m) ∧ dsomCritS n m < dsomAlpha n m ∧
      StrictMonoOn (dsomCubicG n m) (Set.Icc 0 (dsomCritS n m)) ∧
      StrictAntiOn (dsomCubicG n m) (Set.Ici (dsomCritS n m)) ∧
      ∀ s ∈ Set.Icc 0 (dsomCritS n m),
        (dsomCubicG n m (dsomCritS n m) / dsomCritS n m) * s ≤ dsomCubicG n m s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hquad := dsomCritS_quad_eq n m
  have hs_pos : 0 < dsomCritS n m := by
    rw [dsomCritS_def]
    refine div_pos ?_ (by positivity)
    have h1 : (4 * (n : ℝ) + 9) ^ 2 <
        (4 * (n : ℝ) + 9) ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4) := by
      have h2 : 0 < 3 * (n : ℝ) + 4 := by positivity
      nlinarith
    have hsqrt : 4 * (n : ℝ) + 9 <
        Real.sqrt ((4 * (n : ℝ) + 9) ^ 2 + 4 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
      calc 4 * (n : ℝ) + 9 = Real.sqrt ((4 * (n : ℝ) + 9) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ < _ := Real.sqrt_lt_sqrt (by positivity) h1
    linarith
  have hg_pos : 0 < dsomCubicG n m (dsomCritS n m) := by
    rw [dsomCubicG_def]
    have hid : 2 * (m : ℝ) * dsomCritS n m - (4 * (n : ℝ) + 9) * dsomCritS n m ^ 2 -
        (2 * (n : ℝ) + 8 / 3) * dsomCritS n m ^ 3 =
        dsomCritS n m * ((4 * (n : ℝ) + 9) * dsomCritS n m +
          (4 * (n : ℝ) + 16 / 3) * dsomCritS n m ^ 2) := by
      linear_combination dsomCritS n m * hquad.symm
    rw [hid]
    have ha : 0 < 4 * (n : ℝ) + 9 := by positivity
    have hb : 0 < 4 * (n : ℝ) + 16 / 3 := by positivity
    positivity
  have hmono : StrictMonoOn (dsomCubicG n m) (Set.Icc 0 (dsomCritS n m)) := by
    intro x hx y hy hxy
    have hdiff : dsomCubicG n m y - dsomCubicG n m x =
        (y - x) * ((4 * (n : ℝ) + 9) * (2 * dsomCritS n m - (x + y)) +
          (2 * (n : ℝ) + 8 / 3) * (3 * dsomCritS n m ^ 2 - (x ^ 2 + x * y + y ^ 2))) := by
      rw [dsomCubicG_def, dsomCubicG_def]
      linear_combination (y - x) * hquad.symm
    have hxy_sub : 0 < y - x := sub_pos.mpr hxy
    have h1 : 0 < 2 * dsomCritS n m - (x + y) := by linarith [hx.1, hy.2]
    have h2 : 0 < 3 * dsomCritS n m ^ 2 - (x ^ 2 + x * y + y ^ 2) := by
      nlinarith [hx.1, hy.2]
    have hfac : 0 < (4 * (n : ℝ) + 9) * (2 * dsomCritS n m - (x + y)) +
        (2 * (n : ℝ) + 8 / 3) * (3 * dsomCritS n m ^ 2 - (x ^ 2 + x * y + y ^ 2)) := by positivity
    linarith [mul_pos hxy_sub hfac]
  have hanti : StrictAntiOn (dsomCubicG n m) (Set.Ici (dsomCritS n m)) := by
    intro x hx y _ hxy
    have hx_pos : 0 < x := hs_pos.trans_le hx
    have hdiff : dsomCubicG n m x - dsomCubicG n m y =
        (y - x) * ((4 * (n : ℝ) + 9) * (x + y - 2 * dsomCritS n m) +
          (2 * (n : ℝ) + 8 / 3) * (x ^ 2 + x * y + y ^ 2 - 3 * dsomCritS n m ^ 2)) := by
      rw [dsomCubicG_def, dsomCubicG_def]
      linear_combination (x - y) * hquad.symm
    have hxy_sub : 0 < y - x := sub_pos.mpr hxy
    have h1 : 0 < x + y - 2 * dsomCritS n m := by linarith [Set.mem_Ici.mp hx]
    have h2 : 0 < x ^ 2 + x * y + y ^ 2 - 3 * dsomCritS n m ^ 2 := by
      nlinarith [Set.mem_Ici.mp hx]
    have hfac : 0 < (4 * (n : ℝ) + 9) * (x + y - 2 * dsomCritS n m) +
        (2 * (n : ℝ) + 8 / 3) * (x ^ 2 + x * y + y ^ 2 - 3 * dsomCritS n m ^ 2) := by positivity
    linarith [mul_pos hxy_sub hfac]
  have hg_α : dsomCubicG n m (dsomAlpha n m) = 0 := by
    rw [dsomCubicG_def]
    linear_combination -dsomAlpha n m * dsomAlpha_quad_eq n m
  have hs_lt_α : dsomCritS n m < dsomAlpha n m := by
    have hα_pos : 0 < dsomAlpha n m := dsomAlpha_pos hm
    by_contra! hle
    have hg0 : dsomCubicG n m 0 = 0 := by rw [dsomCubicG_def]; ring
    have hpos := hmono ⟨le_rfl, hs_pos.le⟩ ⟨hα_pos.le, hle⟩ hα_pos
    linarith
  refine ⟨hs_pos, hg_pos, hs_lt_α, hmono, hanti, fun s hs ↦ ?_⟩
  have hs1 : 0 ≤ s := hs.1
  have hsec : dsomCubicG n m s * dsomCritS n m - dsomCubicG n m (dsomCritS n m) * s =
      s * dsomCritS n m * (dsomCritS n m - s) * ((4 * (n : ℝ) + 9) +
        (2 * (n : ℝ) + 8 / 3) * (s + dsomCritS n m)) := by
    rw [dsomCubicG_def, dsomCubicG_def]; ring
  have hrhs_nn : 0 ≤ s * dsomCritS n m * (dsomCritS n m - s) * ((4 * (n : ℝ) + 9) +
      (2 * (n : ℝ) + 8 / 3) * (s + dsomCritS n m)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hs1 hs_pos.le) (sub_nonneg.mpr hs.2)) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
  linarith

/-- When `1 ≤ m`, `0 ≤ DΩ`, `0 < κ`, and `dsomKappaC n m DΩ < κ`, there exists a unique root pair
`(ν₁, ν₂)` satisfying `IsDSOMCubicRootPair n m DΩ κ ν₁ ν₂`, together with the linear upper bound
`ν₁ ≤ dsomCritS n m * (dsomKappaC n m DΩ / κ)`. -/
theorem existsUnique_dsomCubicRootPair {n m : ℕ} (hm : 1 ≤ m)
    {DΩ κ : ℝ} (hDΩ : 0 ≤ DΩ) (hκ : 0 < κ) (hκc : dsomKappaC n m DΩ < κ) :
    ∃ ν₁ ν₂ : ℝ, IsDSOMCubicRootPair n m DΩ κ ν₁ ν₂ ∧
      ν₁ ≤ dsomCritS n m * (dsomKappaC n m DΩ / κ) ∧
      ∀ ν₁' ν₂' : ℝ, IsDSOMCubicRootPair n m DΩ κ ν₁' ν₂' → ν₁' = ν₁ ∧ ν₂' = ν₂ := by
  obtain ⟨hs_pos, hg_pos, hs_lt_α, hmono, hanti, hsec⟩ := dsomCritS_pos_and_dsomCubicG_pos hm
  set rhs := 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DΩ / κ
  have hrhs_nn : 0 ≤ rhs := by positivity
  have hrhs_lt : rhs < dsomCubicG n m (dsomCritS n m) := by
    rw [dsomKappaC_def, div_lt_iff₀ hg_pos] at hκc
    dsimp [rhs]; rw [div_lt_iff₀ hκ]; linarith
  have hcont : Continuous (dsomCubicG n m) := by rw [funext (dsomCubicG_def n m)]; fun_prop
  have hg0 : dsomCubicG n m 0 = 0 := by rw [dsomCubicG_def]; ring
  have hgα : dsomCubicG n m (dsomAlpha n m) = 0 := by
    rw [dsomCubicG_def]; linear_combination -dsomAlpha n m * dsomAlpha_quad_eq n m
  obtain ⟨ν₁, hν₁_mem, hν₁_eq⟩ := intermediate_value_Icc hs_pos.le hcont.continuousOn
    ⟨by rw [hg0]; exact hrhs_nn, hrhs_lt.le⟩
  obtain ⟨ν₂, hν₂_mem, hν₂_eq⟩ := intermediate_value_Icc' hs_lt_α.le hcont.continuousOn
    ⟨by rw [hgα]; exact hrhs_nn, hrhs_lt.le⟩
  have hν₁_lt : ν₁ < dsomCritS n m := by
    rcases hν₁_mem.2.eq_or_lt with heq | hlt
    · rw [heq] at hν₁_eq; linarith
    · exact hlt
  have hν₂_gt : dsomCritS n m < ν₂ := by
    rcases hν₂_mem.1.eq_or_lt with heq | hlt
    · rw [← heq] at hν₂_eq; linarith
    · exact hlt
  have hpair : IsDSOMCubicRootPair n m DΩ κ ν₁ ν₂ := by
    refine ⟨hν₁_mem.1, hν₁_lt, hν₂_gt, hν₂_mem.2, hν₁_eq, hν₂_eq,
      fun s hs ↦ ?_, fun s _ hs_eq ↦ ?_⟩
    · change rhs < dsomCubicG n m s
      rcases le_or_gt s (dsomCritS n m) with hle | hgt
      · rw [← hν₁_eq]; exact hmono hν₁_mem ⟨hν₁_mem.1.trans hs.1.le, hle⟩ hs.1
      · rw [← hν₂_eq]; exact hanti (Set.mem_Ici.mpr hgt.le) (Set.mem_Ici.mpr hν₂_gt.le) hs.2
    · by_contra! hgt
      have hlt := hanti (Set.mem_Ici.mpr hν₂_gt.le) (Set.mem_Ici.mpr (hν₂_gt.le.trans hgt.le)) hgt
      linarith
  have hν₁_bound : ν₁ ≤ dsomCritS n m * (dsomKappaC n m DΩ / κ) := by
    have h1 := hsec ν₁ hν₁_mem
    rw [hν₁_eq] at h1
    have hpos_ratio : 0 < dsomCubicG n m (dsomCritS n m) / dsomCritS n m :=
      div_pos hg_pos hs_pos
    rw [← mul_le_mul_iff_right₀ hpos_ratio]
    refine h1.trans_eq ?_
    rw [dsomKappaC_def]; dsimp [rhs]
    field_simp [hs_pos.ne', hg_pos.ne', hκ.ne']
  refine ⟨ν₁, ν₂, hpair, hν₁_bound, fun ν₁' ν₂' hp' ↦ ⟨?_, ?_⟩⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hmono ⟨hp'.1, hp'.2.1.le⟩ hν₁_mem hlt; linarith [hp'.2.2.2.2.1]
    · have h := hmono hν₁_mem ⟨hp'.1, hp'.2.1.le⟩ hgt; linarith [hp'.2.2.2.2.1]
  · exact le_antisymm
      (hpair.2.2.2.2.2.2.2 ν₂' (hs_pos.trans hp'.2.2.1) hp'.2.2.2.2.2.1)
      (hp'.2.2.2.2.2.2.2 ν₂ (hs_pos.trans hν₂_gt) hν₂_eq)

private lemma stay_lt_barrier_of_strict_drift {L L' : ℝ → ℝ} {a B δ : ℝ}
    (hδ : 0 < δ) (hL : ContinuousOn L (Set.Ici a))
    (hLd : ∀ s ∈ Set.Ici a, HasDerivWithinAt L (L' s) (Set.Ici s) s)
    (hLa : L a < B) (hdec : ∀ s ∈ Set.Ici a, |L s - B| < δ → L' s < 0) :
    ∀ t ≥ a, L t < B := by
  intro t ht
  by_contra hnot
  have hge : B ≤ L t := not_lt.mp hnot
  let S : Set ℝ := {s ∈ Set.Icc a t | B ≤ L s}
  have hS_closed : IsClosed S :=
    (hL.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Set.Ico a tstar, L s < B := fun s hs ↦ by
    by_contra hnb
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnb⟩)
  have hEq : L tstar = B := by
    have hcont_l : ContinuousWithinAt L (Set.Ico a tstar) tstar :=
      (hL tstar hmem.1.1).mono fun _ hs ↦ hs.1
    have hne : (𝓝[Set.Ico a tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_antisymm
      (le_of_tendsto hcont_l (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le))
      hmem.2
  have hcont_r : ContinuousWithinAt L (Set.Ici a) tstar := hL tstar hmem.1.1
  obtain ⟨r, hr, hLr⟩ := Metric.continuousWithinAt_iff.mp hcont_r δ hδ
  let c := max a (tstar - r / 2)
  have hct : c < tstar := max_lt hlt (by linarith)
  have hca : a ≤ c := le_max_left _ _
  have hnonpos : ∀ s ∈ Set.Ico c tstar, L' s ≤ 0 := fun s hs ↦ by
    have hdist : dist s tstar < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le)]
      linarith [hs.1, le_max_right a (tstar - r / 2)]
    have hLs := hLr (hca.trans hs.1) hdist
    rw [Real.dist_eq, hEq] at hLs
    exact (hdec s (hca.trans hs.1) hLs).le
  have hL_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hL.mono fun _ hs ↦ hca.trans hs.1) (fun s hs ↦ hLd s (hca.trans hs.1))
    (fun s hs ↦ by simpa using hnonpos s hs) ⟨hct.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hL_le
  linarith [hneg c ⟨hca, hct⟩, hEq]

/-- Non-negativity of the real double-sphere total aggregation functional `dsomTotalAgg U V`. -/
theorem dsomTotalAgg_nonneg {N : ℕ} {n m : Type u} [NeZero N] [Fintype n] [Fintype m]
    (U : Fin N → Matrix n n ℝ) (V : Fin N → Matrix m m ℝ) :
    0 ≤ dsomTotalAgg U V := by
  have h1 : 0 ≤ dsomDiam U := by
    rw [dsomDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have h2 : 0 ≤ dsomDiam V := by
    rw [dsomDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have h3 : 0 ≤ dsomSkew U := by
    rw [dsomSkew_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
  have h4 : 0 ≤ dsomSkew V := by
    rw [dsomSkew_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
  rw [dsomTotalAgg_def]; linarith

/-- Uniform upper bound `2√|n| + 2√|m| + 2|n| + 2|m|` on `dsomTotalAgg (U t) (V t)` along any
double-sphere special-orthogonal trajectory. -/
theorem dsomTotalAgg_upper_bound {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    dsomTotalAgg (U t) (V t) ≤
      2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
        2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ) := by
  have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
  have hmem := fun j ↦ mem_unitaryGroup_of_isDUMSol hdum ht j
  rw [← dmTotalAgg_realToComplexMat, dmTotalAgg_def]
  linarith [dmDiam_le_two_sqrt_card (fun j ↦ (hmem j).1),
    dmDiam_le_two_sqrt_card (fun j ↦ (hmem j).2),
    dmSkew_le_two_card (fun j ↦ (hmem j).1),
    dmSkew_le_two_card (fun j ↦ (hmem j).2)]

/-- Finite-time entrance barrier for heterogeneous double-sphere special-orthogonal trajectories:
under `|m| ≤ |n|`, `dsomFreqDiam Ψ ≤ dsomFreqDiam Ω`, `0 < κ`, `IsDSOMCubicRootPair`, and
`L(0) < ν₂`, for every `b ∈ (ν₁, ν₂)` there exists `T_* ≥ 0` such that `L(t) < b` for all `t ≥ T_*`,
and consequently `limsup_{t → ∞} L(t) ≤ ν₁`. -/
theorem dsomTotalAgg_eventually_lt_of_lt_nu2 {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ ν₁ ν₂ : ℝ}
    (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω) (hκ : 0 < κ)
    (hpair : IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hL0 : dsomTotalAgg (U 0) (V 0) < ν₂) :
    (∀ b ∈ Set.Ioo ν₁ ν₂, ∃ Tstar ≥ 0, ∀ t ≥ Tstar, dsomTotalAgg (U t) (V t) < b) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t ↦ dsomTotalAgg (U t) (V t)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ dsomTotalAgg (U t) (V t)) ∧
      Filter.limsup (fun t ↦ dsomTotalAgg (U t) (V t)) atTop ≤ ν₁ := by
  let p : ℝ → ℝ := fun s ↦
    2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dsomFreqDiam Ω / κ -
      dsomCubicG (Fintype.card n) (Fintype.card m) s
  have hp_neg : ∀ s ∈ Set.Ioo ν₁ ν₂, p s < 0 := fun s hs ↦
    sub_neg.mpr (hpair.2.2.2.2.2.2.1 s hs)
  have hd_ex : ∀ t ∈ Set.Ici (0 : ℝ), ∃ dL : ℝ,
      HasDerivWithinAt (fun s ↦ dsomTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ κ * p (dsomTotalAgg (U t) (V t)) := fun t ht ↦ by
    obtain ⟨dL, hdL, hle⟩ := repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt hκ.le hmn hFΨ hUV ht
    refine ⟨dL, hdL, hle.trans_eq ?_⟩
    dsimp [p]; rw [dsomCubicG_def]; field_simp [hκ.ne']; ring
  let L : ℝ → ℝ := fun t ↦ dsomTotalAgg (U t) (V t)
  let L' : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Ici (0 : ℝ) then Classical.choose (hd_ex t ht) else 0
  have hLd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt L (L' s) (Set.Ici s) s := fun s hs ↦ by
    dsimp [L']; simp only [hs, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex s hs)).1
  have hL'_le : ∀ s ∈ Set.Ici (0 : ℝ), L' s ≤ κ * p (L s) := fun s hs ↦ by
    dsimp [L']; simp only [hs, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex s hs)).2
  have hL_cont : ContinuousOn L (Set.Ici 0) := continuousOn_dsomTotalAgg hUV
  have hentrance : ∀ b ∈ Set.Ioo ν₁ ν₂, ∃ Tstar ≥ 0, ∀ t ≥ Tstar, L t < b := by
    intro b hb
    let B := max ((L 0 + ν₂) / 2) ((b + ν₂) / 2)
    have hL0_lt_B : L 0 < B := (by linarith : L 0 < (L 0 + ν₂) / 2).trans_le (le_max_left _ _)
    have hb_lt_B : b < B := (by linarith [hb.2] : b < (b + ν₂) / 2).trans_le (le_max_right _ _)
    have hB_lt_ν₂ : B < ν₂ := max_lt (by linarith) (by linarith [hb.2])
    let δ₁ := min (B - ν₁) (ν₂ - B) / 2
    have hδ₁ : 0 < δ₁ := half_pos (lt_min (by linarith [hb.1]) (by linarith))
    have hstay_B : ∀ t ≥ 0, L t < B :=
      stay_lt_barrier_of_strict_drift hδ₁ hL_cont hLd hL0_lt_B fun s hs hdist ↦ by
        have hmem : L s ∈ Set.Ioo ν₁ ν₂ := by
          have ha := abs_lt.mp hdist
          have hm1 : δ₁ ≤ (B - ν₁) / 2 :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have hm2 : δ₁ ≤ (ν₂ - B) / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          exact ⟨by linarith, by linarith⟩
        exact (hL'_le s hs).trans_lt (mul_neg_of_pos_of_neg hκ (hp_neg (L s) hmem))
    have hp_cont : Continuous p := by dsimp [p]; rw [funext (dsomCubicG_def _ _)]; fun_prop
    obtain ⟨smax, hsmax_mem, hsmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hb_lt_B.le) hp_cont.continuousOn
    have hp_max_neg : p smax < 0 :=
      hp_neg smax ⟨hb.1.trans_le hsmax_mem.1, hsmax_mem.2.trans_lt hB_lt_ν₂⟩
    let γ := -κ * p smax
    have hγ_pos : 0 < γ := by dsimp [γ]; nlinarith
    have hB_pos : 0 < B := (dsomTotalAgg_nonneg (U 0) (V 0)).trans_lt hL0_lt_B
    let T₁ := B / γ + 1
    have hT₁_pos : 0 < T₁ := by positivity
    have hex_hit : ∃ t₀ ∈ Set.Icc 0 T₁, L t₀ < b := by
      by_contra! hall_ge
      let g : ℝ → ℝ := fun s ↦ L s + γ * s
      have hg_cont : ContinuousOn g (Set.Icc 0 T₁) :=
        (hL_cont.mono Set.Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id)
      have hg_deriv : ∀ s ∈ Set.Ico 0 T₁, HasDerivWithinAt g (L' s + γ) (Set.Ici s) s :=
        fun s hs ↦ by
          have hd_lin : HasDerivWithinAt (fun r ↦ γ * r) γ (Set.Ici s) s := by
            simpa using ((hasDerivAt_id s).const_mul γ).hasDerivWithinAt
          exact (hLd s hs.1).add hd_lin
      have hg_nonpos : ∀ s ∈ Set.Ico 0 T₁, L' s + γ ≤ -0 * g s := fun s hs ↦ by
        have hLs_mem : L s ∈ Set.Icc b B :=
          ⟨hall_ge s ⟨hs.1, hs.2.le⟩, (hstay_B s hs.1).le⟩
        have hp_le : p (L s) ≤ p smax := hsmax hLs_mem
        have h1 : L' s ≤ κ * p smax :=
          (hL'_le s hs.1).trans (mul_le_mul_of_nonneg_left hp_le hκ.le)
        dsimp [γ]; linarith
      have hg_end := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        hg_cont hg_deriv hg_nonpos ⟨hT₁_pos.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hg_end
      have hγT : γ * T₁ = B + γ := by dsimp [T₁]; field_simp [hγ_pos.ne']
      have hLT_nn : 0 ≤ L T₁ := dsomTotalAgg_nonneg (U T₁) (V T₁)
      dsimp [g] at hg_end
      linarith
    obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := hex_hit
    let δ₂ := min (b - ν₁) (ν₂ - b) / 2
    have hδ₂ : 0 < δ₂ := half_pos (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
    refine ⟨t₀, ht₀_mem.1,
      stay_lt_barrier_of_strict_drift hδ₂ (hL_cont.mono (Set.Ici_subset_Ici.mpr ht₀_mem.1))
        (fun s hs ↦ hLd s (ht₀_mem.1.trans hs)) ht₀_lt fun s hs hdist ↦ ?_⟩
    have hmem : L s ∈ Set.Ioo ν₁ ν₂ := by
      have ha := abs_lt.mp hdist
      have hm1 : δ₂ ≤ (b - ν₁) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hm2 : δ₂ ≤ (ν₂ - b) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith, by linarith⟩
    exact (hL'_le s (ht₀_mem.1.trans hs)).trans_lt (mul_neg_of_pos_of_neg hκ (hp_neg (L s) hmem))
  have hbdd : IsBoundedUnder (· ≤ ·) atTop L :=
    ⟨2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
      2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ),
      Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ dsomTotalAgg_upper_bound hUV ht⟩⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop L :=
    Filter.isCoboundedUnder_le_of_le atTop fun t ↦ dsomTotalAgg_nonneg (U t) (V t)
  refine ⟨hentrance, hbdd, hcobdd, ?_⟩
  by_contra! hgt
  let b := min ((ν₁ + Filter.limsup L atTop) / 2) ((ν₁ + ν₂) / 2)
  have hb_mem : b ∈ Set.Ioo ν₁ ν₂ := by
    have hν₁_lt_ν₂ : ν₁ < ν₂ := hpair.2.1.trans hpair.2.2.1
    exact ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨Tstar, _, hTstar⟩ := hentrance b hb_mem
  have hls_le : Filter.limsup L atTop ≤ b :=
    Filter.limsup_le_of_le hcobdd (Filter.eventually_atTop.mpr ⟨Tstar, fun t ht ↦ (hTstar t ht).le⟩)
  have hb_le : b ≤ (ν₁ + Filter.limsup L atTop) / 2 := min_le_left _ _
  linarith

/-- On `SO(n)`, `dsomSkew U = (1 / 2) * dsomDiam U ^ 2` because
`n - ⟪U_i, U_j⟫_ℝ = (1 / 2) * ‖U_i - U_j‖_F ^ 2 ≥ 0`. -/
theorem dsomSkew_eq_half_sq_dsomDiam {N : ℕ} {n : Type u} [NeZero N] [Fintype n] [DecidableEq n]
    {U : Fin N → Matrix n n ℝ} (hU : ∀ i, U i ∈ Matrix.specialUnitaryGroup n ℝ) :
    dsomSkew U = (1 / 2 : ℝ) * dsomDiam U ^ 2 := by
  have hpair : ∀ p : Fin N × Fin N,
      |(Fintype.card n : ℝ) - ⟪U p.1, U p.2⟫_ℝ| = (1 / 2 : ℝ) * ‖U p.1 - U p.2‖ ^ 2 := by
    intro p
    have hmem1 : (U p.1)ᵀ * U p.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp (hU p.1).1
    have hmem2 : (U p.2)ᵀ * U p.2 = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp (hU p.2).1
    have h1 : ⟪U p.1, U p.1⟫_ℝ = (Fintype.card n : ℝ) := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hmem1, Matrix.trace_one]
    have h2 : ⟪U p.2, U p.2⟫_ℝ = (Fintype.card n : ℝ) := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hmem2, Matrix.trace_one]
    have hnorm : ‖U p.1 - U p.2‖ ^ 2 = 2 * ((Fintype.card n : ℝ) - ⟪U p.1, U p.2⟫_ℝ) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        h1, h2, real_inner_comm (U p.2) (U p.1)]
      ring
    have hnn : 0 ≤ (Fintype.card n : ℝ) - ⟪U p.1, U p.2⟫_ℝ := by
      nlinarith [sq_nonneg ‖U p.1 - U p.2‖]
    rw [abs_of_nonneg hnn, hnorm]
    ring
  apply le_antisymm
  · rw [dsomSkew_def, Finset.sup'_le_iff]
    intro p _
    rw [hpair p]
    have hp_le : ‖U p.1 - U p.2‖ ≤ dsomDiam U := by
      rw [dsomDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U q.1 - U q.2‖) (Finset.mem_univ p)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp_le 2) (by norm_num)
  · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun q : Fin N × Fin N ↦ ‖U q.1 - U q.2‖
    rw [dsomDiam_def, hp₀]
    have hle : |(Fintype.card n : ℝ) - ⟪U p₀.1, U p₀.2⟫_ℝ| ≤ dsomSkew U := by
      rw [dsomSkew_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ |(Fintype.card n : ℝ) - ⟪U q.1, U q.2⟫_ℝ|)
        (Finset.mem_univ p₀)
    rwa [hpair p₀] at hle

private lemma isDSOMSol_shift_het {N : ℕ} {n m : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsDSOMSol Ω Ψ κ (fun t ↦ U (t + τ)) (fun t ↦ V (t + τ)) := by
  obtain ⟨hΩ, hΨ, _, _, hdUV⟩ := (isDSOMSol_iff Ω Ψ κ U V).mp hUV
  rw [isDSOMSol_iff]
  refine ⟨hΩ, hΨ,
    fun j ↦ by rw [zero_add]; exact (mem_specialUnitaryGroup_of_isDSOMSol hUV hτ j).1,
    fun j ↦ by rw [zero_add]; exact (mem_specialUnitaryGroup_of_isDSOMSol hUV hτ j).2,
    fun t ht ↦ ?_⟩
  have htτ : t + τ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (add_nonneg ht hτ)
  have hshift : HasDerivWithinAt (fun s : ℝ ↦ s + τ) 1 (Set.Ici 0) t := by
    simpa using ((hasDerivAt_id t).add_const τ).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s + τ) (Set.Ici 0) (Set.Ici 0) :=
    fun s hs ↦ Set.mem_Ici.mpr (add_nonneg hs hτ)
  have hdU := (hdUV (t + τ) htτ).1.scomp t hshift hmaps
  have hdV := (hdUV (t + τ) htτ).2.scomp t hshift hmaps
  exact ⟨hdU.congr_deriv (one_smul ℝ _), hdV.congr_deriv (one_smul ℝ _)⟩

/-- Extension of `dsomTotalAgg_eventually_lt_of_lt_nu2` to the boundary `L(0) ≤ ν₂` when
`1 ≤ |m| ≤ |n|`: at `L(0) = ν₂ > 0`, `S(U 0) + S(V 0) > 0` forces strict negative drift
`L'(0+) < 0`, so `L(t₁) < ν₂` for some `t₁ > 0` and finite-time entrance still holds. -/
theorem dsomTotalAgg_eventually_lt_of_le_nu2 {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ ν₁ ν₂ : ℝ}
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω) (hκ : 0 < κ)
    (hpair : IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hL0 : dsomTotalAgg (U 0) (V 0) ≤ ν₂) :
    (∀ b ∈ Set.Ioo ν₁ ν₂, ∃ Tstar ≥ 0, ∀ t ≥ Tstar, dsomTotalAgg (U t) (V t) < b) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t ↦ dsomTotalAgg (U t) (V t)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ dsomTotalAgg (U t) (V t)) ∧
      Filter.limsup (fun t ↦ dsomTotalAgg (U t) (V t)) atTop ≤ ν₁ := by
  rcases hL0.lt_or_eq with hlt | heq
  · exact dsomTotalAgg_eventually_lt_of_lt_nu2 hmn hFΨ hκ hpair hUV hlt
  · let L : ℝ → ℝ := fun t ↦ dsomTotalAgg (U t) (V t)
    have hs_pos := (dsomCritS_pos_and_dsomCubicG_pos (n := Fintype.card n) (m := Fintype.card m)
      hm).1
    have hL0_pos : 0 < L 0 := by dsimp [L]; rw [heq]; exact hs_pos.trans hpair.2.2.1
    have hskew_pos : 0 < dsomSkew (U 0) + dsomSkew (V 0) := by
      have hSU_nn : 0 ≤ dsomSkew (U 0) := by
        rw [dsomSkew_def]
        exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
      have hSV_nn : 0 ≤ dsomSkew (V 0) := by
        rw [dsomSkew_def]
        exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
      by_contra! hle
      have hSU0 : dsomSkew (U 0) = 0 := by linarith
      have hSV0 : dsomSkew (V 0) = 0 := by linarith
      have hU_mem := fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV le_rfl i).1
      have hV_mem := fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV le_rfl i).2
      rw [dsomSkew_eq_half_sq_dsomDiam hU_mem] at hSU0
      rw [dsomSkew_eq_half_sq_dsomDiam hV_mem] at hSV0
      have hDU0 : dsomDiam (U 0) = 0 := sq_eq_zero_iff.mp (by linarith)
      have hDV0 : dsomDiam (V 0) = 0 := sq_eq_zero_iff.mp (by linarith)
      have hL0_zero : L 0 = 0 := by
        dsimp [L]; rw [dsomTotalAgg_def, hDU0, hDV0,
          dsomSkew_eq_half_sq_dsomDiam hU_mem, dsomSkew_eq_half_sq_dsomDiam hV_mem, hDU0, hDV0]
        ring
      linarith
    obtain ⟨dL, hdL, hdL_le⟩ :=
      repaired_lemmaC_1_dsomTotalAgg_hasDerivWithinAt_slack hκ.le hmn hFΨ hUV
        (Set.mem_Ici.mpr le_rfl)
    have hdL_neg : dL < 0 := by
      have hcubic := hpair.2.2.2.2.2.1
      have hroot : 2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dsomFreqDiam Ω =
          κ * dsomCubicG (Fintype.card n) (Fintype.card m) ν₂ := by
        rw [hcubic]; field_simp [hκ.ne']
      have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (hm.trans hmn)
      have hslack_pos : 0 < 2 * κ * (Fintype.card n : ℝ) * (dsomSkew (U 0) + dsomSkew (V 0)) ^ 2 :=
        by positivity
      have hL_eq : dsomTotalAgg (U 0) (V 0) = ν₂ := heq
      rw [hL_eq, hroot, dsomCubicG_def] at hdL_le
      linarith
    have htend_slope : Tendsto (slope L 0) (𝓝[>] 0) (𝓝 dL) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hdL).mono_left
        (nhdsWithin_mono 0 fun x hx ↦ ⟨hx.le, hx.ne'⟩)
    have hev_neg : ∀ᶠ t in 𝓝[>] 0, slope L 0 t < 0 := htend_slope (Iio_mem_nhds hdL_neg)
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨t₁, ht₁_pos, hslope_neg⟩ := (hev_pos.and hev_neg).exists
    have hLt₁ : L t₁ < ν₂ := by
      rw [slope_def_field, sub_zero] at hslope_neg
      have hsub : L t₁ - L 0 < 0 := by
        rw [← div_mul_cancel₀ (L t₁ - L 0) ht₁_pos.ne']
        exact mul_neg_of_neg_of_pos hslope_neg ht₁_pos
      linarith [heq]
    have hUV_shift := isDSOMSol_shift_het hUV ht₁_pos.le
    have hshift_L0 : dsomTotalAgg (U (0 + t₁)) (V (0 + t₁)) < ν₂ := by
      simpa [zero_add] using hLt₁
    have hentrance :=
      (dsomTotalAgg_eventually_lt_of_lt_nu2 hmn hFΨ hκ hpair hUV_shift hshift_L0).1
    have hentrance' : ∀ b ∈ Set.Ioo ν₁ ν₂, ∃ Tstar ≥ 0, ∀ t ≥ Tstar, L t < b := by
      intro b hb
      obtain ⟨T₀, hT₀, hLT₀⟩ := hentrance b hb
      refine ⟨T₀ + t₁, by linarith, fun t ht ↦ ?_⟩
      have hsub : t - t₁ ≥ T₀ := by linarith
      have h := hLT₀ (t - t₁) hsub
      simpa [sub_add_cancel] using h
    have hbdd : IsBoundedUnder (· ≤ ·) atTop L :=
      ⟨2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
        2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ),
        Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ dsomTotalAgg_upper_bound hUV ht⟩⟩
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop L :=
      Filter.isCoboundedUnder_le_of_le atTop fun t ↦ dsomTotalAgg_nonneg (U t) (V t)
    refine ⟨hentrance', hbdd, hcobdd, ?_⟩
    by_contra! hgt
    let b := min ((ν₁ + Filter.limsup L atTop) / 2) ((ν₁ + ν₂) / 2)
    have hb_mem : b ∈ Set.Ioo ν₁ ν₂ := by
      have hν₁_lt_ν₂ : ν₁ < ν₂ := hpair.2.1.trans hpair.2.2.1
      exact ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨Tstar, _, hTstar⟩ := hentrance' b hb_mem
    have hls_le : Filter.limsup L atTop ≤ b :=
      Filter.limsup_le_of_le hcobdd
        (Filter.eventually_atTop.mpr ⟨Tstar, fun t ht ↦ (hTstar t ht).le⟩)
    have hb_le : b ≤ (ν₁ + Filter.limsup L atTop) / 2 := min_le_left _ _
    linarith

/-- Practical aggregation in the strong-coupling limit: for `1 ≤ |m| ≤ |n|` and
`dsomFreqDiam Ψ ≤ dsomFreqDiam Ω`, along any family of double-sphere special-orthogonal
trajectories `(U κ, V κ)` satisfying `L_κ(0) < ν₂(κ)` for `κ > max 0 dsomKappaC`,
`lim_{κ → ∞} limsup_{t → ∞} dsomTotalAgg (U κ t) (V κ t) = 0`. -/
theorem propC_1_practical_aggregation {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ}
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω)
    {U : ℝ → ℝ → Fin N → Matrix n n ℝ} {V : ℝ → ℝ → Fin N → Matrix m m ℝ}
    (hsol : ∀ κ > max 0 (dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω)),
      IsDSOMSol Ω Ψ κ (U κ) (V κ))
    (hinit : ∀ {κ ν₁ ν₂ : ℝ}, 0 < κ →
      dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) < κ →
      IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂ →
        dsomTotalAgg (U κ 0) (V κ 0) < ν₂) :
    Tendsto (fun κ : ℝ ↦ Filter.limsup (fun t ↦ dsomTotalAgg (U κ t) (V κ t)) atTop)
      atTop (nhds 0) := by
  have hDΩ_nn : 0 ≤ dsomFreqDiam Ω := by
    rw [dsomFreqDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  let κ₀ := max 1 (dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) + 1)
  let C := dsomCritS (Fintype.card n) (Fintype.card m) *
    dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω)
  have htend_upper : Tendsto (fun κ : ℝ ↦ C / κ) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Filter.eventually_atTop.mpr ⟨κ₀, fun κ hκ₀ ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨κ₀, fun κ hκ₀ ↦ ?_⟩)
  · have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hκ₀)
    have hκ_gt : max 0 (dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω)) < κ := by
      refine max_lt hκ_pos ?_
      linarith [(le_max_right 1 _).trans hκ₀]
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ dsomTotalAgg (U κ t) (V κ t)) :=
      ⟨2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
        2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ),
        Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ dsomTotalAgg_upper_bound (hsol κ hκ_gt) ht⟩⟩
    exact Filter.le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Eventually.of_forall fun t ↦
        dsomTotalAgg_nonneg (U κ t) (V κ t))) hbdd
  · have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hκ₀)
    have hκc : dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) < κ := by
      linarith [(le_max_right 1 _).trans hκ₀]
    have hκ_max : max 0 (dsomKappaC (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω)) < κ :=
      max_lt hκ_pos hκc
    obtain ⟨ν₁, ν₂, hpair, hν₁_bd, _⟩ := existsUnique_dsomCubicRootPair hm hDΩ_nn hκ_pos hκc
    have hls := (dsomTotalAgg_eventually_lt_of_lt_nu2 hmn hFΨ hκ_pos hpair (hsol κ hκ_max)
      (hinit hκ_pos hκc hpair)).2.2.2
    refine hls.trans (hν₁_bd.trans_eq ?_)
    dsimp [C]; ring

end Papers.arxiv_2103_17029
