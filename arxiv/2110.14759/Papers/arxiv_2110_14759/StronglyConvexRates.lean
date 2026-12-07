module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14759.ConvergenceRates

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.PSeries

/-!
# Generalized Frank-Wolfe Convergence Rates (Strongly Convex `g` & Concave `f` Regimes)

Formalization of the remaining two rows (strongly convex regularizer `σg > 0`, Cells 5–9;
concave objective `Lf = 0`, Cells 10–13) of Theorem 1 (`theorem:convergence`) from Section 4.1
and Appendix B.2.2–B.2.4 of Lê-Huu and Alahari (`arXiv:2110.14759v2`). All results hold under
standard Lean axioms.

## Main declarations

- **Constants**: `gfwOmega`, `gfwRho`, `gfwEta`.
- **Strongly convex `g` (`σg > 0`)**: `compositeObj_sub_succ_ge_const_strongConvex_lt`,
  `min_condGradNorm_le_const_strongConvex_lt`,
  `tendsto_condGradNorm_zero_of_const_strongConvex_lt`,
  `compositeObj_sub_succ_ge_const_strongConvex_ge`,
  `min_condGradNorm_le_const_strongConvex_ge`,
  `compositeObj_sub_succ_ge_constLen_strongConvex`,
  `min_condGradNorm_le_constLen_strongConvex`,
  `theorem1_k_omega_counterexample`,
  `min_condGradNorm_le_nonsummable_strongConvex`,
  `min_condGradNorm_le_nonsummable_strongConvex_of_lt_two_omega`,
  `tendsto_condGradNorm_zero_of_nonsummable_strongConvex`,
  `compositeObj_sub_adaptive_ge_strongConvex`,
  `min_condGradNorm_le_adaptive_strongConvex`,
  `min_condGradNorm_le_lineSearch_strongConvex`,
  `tendsto_condGradNorm_zero_of_adaptive_strongConvex`,
  `tendsto_condGradNorm_zero_of_lineSearch_strongConvex`.
- **Concave `f` (`Lf = 0`)**:
  `compositeObj_sub_succ_ge_const_concave`, `min_condGradNorm_le_const_concave`,
  `tendsto_condGradNorm_zero_of_const_concave`,
  `compositeObj_sub_succ_ge_constLen_concave`, `min_condGradNorm_le_constLen_concave`,
  `tendsto_condGradNorm_zero_of_constLen_concave`,
  `compositeObj_sub_succ_ge_nonsummable_concave`, `min_condGradNorm_le_nonsummable_concave`,
  `tendsto_condGradNorm_zero_of_nonsummable_concave`,
  `adaptiveStepSize_zero_eq_one`, `compositeObj_sub_adaptive_ge_concave`,
  `min_condGradNorm_le_adaptive_concave`, `min_condGradNorm_le_lineSearch_concave`,
  `tendsto_condGradNorm_zero_of_adaptive_concave`,
  `tendsto_condGradNorm_zero_of_lineSearch_concave`.

## Source correspondence

- `neurips_2021_regularizedFW.tex`, Section 4.1 (`theorem:convergence`, inline convergence-rate
  table Rows 2–3), Appendix B.2.2 (Strongly-convex `g`, `eq:decrease-strongly-convex`,
  `eq:bound-S-constant`), Appendix B.2.3 (Concave `f`), and Appendix B.2.4 (Table 5
  `tab:convergence-summary`, Rows 2–3).

## Formalization notes

- Section 4.1 (`theorem:convergence`, inline convergence-rate table Cell `(2, 3)`) defines the
  tail cutoff for diminishing non-summable stepsizes as
  `k(ω) = min {k : α_i < 2ω ∀ i ≥ k}`, while stating
  `min_{0 ≤ i ≤ k} S(x^{(i)}) ≤ Δ_{k(ω)} / ∑_{i=k(ω)}^k α_i`. When `ω < α_{k(ω)} < 2ω`, the
  one-step decrease factor is `ρ(α_i) = α_i (2 - α_i / ω) < α_i` rather than `α_i`, so the bound
  can fail (`theorem1_k_omega_counterexample`). The sharp repair used in Appendix B.2.2
  (`α_i ≤ ω` for all `i ≥ k(ω)`) is formalized in
  `min_condGradNorm_le_nonsummable_strongConvex`, and keeping the `2ω` cutoff remains valid when
  replacing `∑ α_i` by `∑ ρ(α_i)`
  (`min_condGradNorm_le_nonsummable_strongConvex_of_lt_two_omega`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_14759

private lemma sum_range_sub_succ (u : ℕ → ℝ) (k : ℕ) :
    u 0 - u (k + 1) = ∑ i ∈ Finset.range (k + 1), (u i - u (i + 1)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma sum_Icc_sub_succ (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    u a - u (b + 1) = ∑ i ∈ Finset.Icc a b, (u i - u (i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ← ih]; ring

private lemma telescope_const_le_sub_bound (u : ℕ → ℝ) (Fstar c : ℝ) (k : ℕ)
    (hFstar : Fstar ≤ u (k + 1)) (hstep : ∀ i ∈ Finset.range (k + 1), c ≤ u i - u (i + 1)) :
    ((k : ℝ) + 1) * c ≤ u 0 - Fstar := by
  have htele := sum_range_sub_succ u k
  calc ((k : ℝ) + 1) * c
      = ∑ _i ∈ Finset.range (k + 1), c := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ i ∈ Finset.range (k + 1), (u i - u (i + 1)) := Finset.sum_le_sum hstep
    _ ≤ u 0 - Fstar := by linarith

/-! ### 1. Convergence-rate parameters `ω`, `ρ(α)`, and `η(α)` (Section 4.1) -/

section Parameters

/-- Strong-convexity ratio `ω = σg / (Lf + σg)`. -/
@[expose]
def gfwOmega (Lf σg : ℝ) : ℝ := σg / (Lf + σg)

/-- Definitional unfolding of `gfwOmega`. -/
theorem gfwOmega_def (Lf σg : ℝ) : gfwOmega Lf σg = σg / (Lf + σg) := rfl

/-- Evaluation formula for `gfwOmega`. -/
@[simp, grind =]
theorem gfwOmega_apply (Lf σg : ℝ) : gfwOmega Lf σg = σg / (Lf + σg) := rfl

/-- Positivity of `gfwOmega Lf σg` when `0 ≤ Lf` and `0 < σg`. -/
theorem gfwOmega_pos {Lf σg : ℝ} (hLf : 0 ≤ Lf) (hσ : 0 < σg) : 0 < gfwOmega Lf σg :=
  div_pos hσ (by linarith)

/-- Upper bound `gfwOmega Lf σg ≤ 1` when `0 ≤ Lf` and `0 < σg`. -/
theorem gfwOmega_le_one {Lf σg : ℝ} (hLf : 0 ≤ Lf) (hσ : 0 < σg) : gfwOmega Lf σg ≤ 1 := by
  rw [gfwOmega_apply, div_le_one (by linarith)]
  linarith

/-- Effective contraction rate `ρ(α) = α * min 1 (2 - α / ω)`. -/
@[expose]
def gfwRho (Lf σg α : ℝ) : ℝ := α * min 1 (2 - α / gfwOmega Lf σg)

/-- Definitional unfolding of `gfwRho`. -/
theorem gfwRho_def (Lf σg α : ℝ) :
    gfwRho Lf σg α = α * min 1 (2 - α / gfwOmega Lf σg) := rfl

/-- Evaluation formula for `gfwRho`. -/
@[simp, grind =]
theorem gfwRho_apply (Lf σg α : ℝ) :
    gfwRho Lf σg α = α * min 1 (2 - α / gfwOmega Lf σg) := rfl

/-- Rewrites `gfwRho Lf σg α` in terms of `(Lf + σg) / σg` when `0 ≤ Lf` and `0 < σg`. -/
theorem gfwRho_eq_mul_min_div {Lf σg α : ℝ} (hLf : 0 ≤ Lf) (hσ : 0 < σg) :
    gfwRho Lf σg α = α * min 1 (2 - ((Lf + σg) / σg) * α) := by
  rw [gfwRho_apply, gfwOmega_apply]
  have hsum : Lf + σg ≠ 0 := by linarith
  have hdiv : α / (σg / (Lf + σg)) = ((Lf + σg) / σg) * α := by
    field_simp [hσ.ne', hsum]
  rw [hdiv]

/-- Positivity of `gfwRho Lf σg α` when `0 ≤ Lf`, `0 < σg`, `0 < α`, and `α < 2 * gfwOmega Lf σg`.
-/
theorem gfwRho_pos_of_lt_two_mul {Lf σg α : ℝ} (hLf : 0 ≤ Lf) (hσ : 0 < σg)
    (hα_pos : 0 < α) (hα_lt : α < 2 * gfwOmega Lf σg) : 0 < gfwRho Lf σg α := by
  rw [gfwRho_apply]
  have hω := gfwOmega_pos hLf hσ
  have hdiv : α / gfwOmega Lf σg < 2 := (div_lt_iff₀ hω).2 hα_lt
  exact mul_pos hα_pos (lt_min zero_lt_one (by linarith))

/-- Nonnegativity of `gfwRho Lf σg α` when `0 ≤ Lf`, `0 < σg`, `0 ≤ α`, and
`α ≤ 2 * gfwOmega Lf σg`. -/
theorem gfwRho_nonneg_of_le_two_mul {Lf σg α : ℝ} (hLf : 0 ≤ Lf) (hσ : 0 < σg)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 2 * gfwOmega Lf σg) : 0 ≤ gfwRho Lf σg α := by
  rw [gfwRho_apply]
  have hω := gfwOmega_pos hLf hσ
  have hdiv : α / gfwOmega Lf σg ≤ 2 := (div_le_iff₀ hω).2 hα_le
  exact mul_nonneg hα_nn (le_min zero_le_one (by linarith))

/-- Residual coefficient `η(α) = (1 / 2) * ((Lf + σg) * α - σg)`. -/
@[expose]
def gfwEta (Lf σg α : ℝ) : ℝ := (1 / 2) * ((Lf + σg) * α - σg)

/-- Definitional unfolding of `gfwEta`. -/
theorem gfwEta_def (Lf σg α : ℝ) :
    gfwEta Lf σg α = (1 / 2) * ((Lf + σg) * α - σg) := rfl

/-- Evaluation formula for `gfwEta`. -/
@[simp, grind =]
theorem gfwEta_apply (Lf σg α : ℝ) :
    gfwEta Lf σg α = (1 / 2) * ((Lf + σg) * α - σg) := rfl

/-- Multiplicative relation `α * gfwEta Lf σg α = descentCoeff Lf σg α`. -/
theorem gfwEta_mul_eq_descentCoeff (Lf σg α : ℝ) :
    α * gfwEta Lf σg α = descentCoeff Lf σg α := by
  rw [gfwEta_apply, descentCoeff_apply]
  ring

end Parameters

/-! ### 2. Strongly convex `g` (`σg > 0`: Section 4.1 Row 2, Appendix B.2.2 & Table 5) -/

section StronglyConvexRegime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step decrease for strongly convex `g` (`0 < σg`) and constant stepsize `α ∈ [0, 1]`:
`ρ(α) * S_k ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge_const_strongConvex_lt {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℝ}
    (hα_mem : α ∈ Set.Icc (0 : ℝ) 1) (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    (k : ℕ) :
    gfwRho Lf σg α * condGradNorm gradf g (x k) (p k) ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have h := compositeObj_sub_smul_ge_combined hf hg hσ (htraj.mem_dom hg.convex_dom k)
    (htraj.sol k) hα_mem
  rw [gfwRho_eq_mul_min_div hf.nonneg hσ]
  have hstep := htraj.step_eq k
  rwa [← hstep] at h

/-- Minimum conditional gradient norm bound for strongly convex `g` (`σg > 0`) and constant
stepsize `0 < α ≤ 1` with `α < 2ω`: `min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (ρ(α) * (k + 1))`. -/
theorem min_condGradNorm_le_const_strongConvex_lt {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hα_lt : α < 2 * gfwOmega Lf σg)
    (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (gfwRho Lf σg α * ((k : ℝ) + 1)) := by
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hρ_pos : 0 < gfwRho Lf σg α := gfwRho_pos_of_lt_two_mul hf.nonneg hσ hα_pos hα_lt
  have hsum : ((k : ℝ) + 1) * (gfwRho Lf σg α * Smin) ≤ TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hstep := compositeObj_sub_succ_ge_const_strongConvex_lt hf hg hσ
      ⟨hα_pos.le, hα_le⟩ htraj i
    exact (mul_le_mul_of_nonneg_left hSi hρ_pos.le).trans hstep
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Asymptotic convergence `S(x k) → 0` for strongly convex `g` (`σg > 0`) and small constant
stepsize `0 < α ≤ 1` with `α < 2ω`. -/
theorem tendsto_condGradNorm_zero_of_const_strongConvex_lt {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hα_lt : α < 2 * gfwOmega Lf σg)
    (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_sub_succ_ge_mul
    (gfwRho_pos_of_lt_two_mul hf.nonneg hσ hα_pos hα_lt) hFstar
    (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0
    fun k _ ↦ compositeObj_sub_succ_ge_const_strongConvex_lt hf hg hσ ⟨hα_pos.le, hα_le⟩ htraj k

/-- One-step decrease for strongly convex `g` (`0 < σg`) and large constant stepsize `2ω ≤ α ≤ 1`:
`α * S_k - K(α) * Ω^2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge_const_strongConvex_ge {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℝ}
    (hα_ge : 2 * gfwOmega Lf σg ≤ α) (hα_le : α ≤ 1)
    (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α)) (k : ℕ) :
    α * condGradNorm gradf g (x k) (p k) -
        descentCoeff Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2 ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have hω : 0 < gfwOmega Lf σg := gfwOmega_pos hf.nonneg hσ
  have hα_pos : 0 < α := by linarith
  have hmul : 2 * σg ≤ (Lf + σg) * α := by
    have h1 := mul_le_mul_of_nonneg_left hα_ge (by linarith [hf.nonneg] : 0 ≤ Lf + σg)
    rw [gfwOmega_apply] at h1
    have hne : Lf + σg ≠ 0 := by linarith [hf.nonneg]
    have h2 : (Lf + σg) * (2 * (σg / (Lf + σg))) = 2 * σg := by field_simp [hne]
    linarith
  have hK : 0 ≤ descentCoeff Lf σg α := by
    rw [descentCoeff_apply]
    nlinarith [hα_pos, hσ]
  have h := compositeObj_sub_smul_ge_large_diam hf hg (htraj.mem_dom hg.convex_dom k)
    (htraj.sol k) ⟨hα_pos.le, hα_le⟩ hK
  have hstep := htraj.step_eq k
  rwa [← hstep] at h

/-- Minimum conditional gradient norm bound for strongly convex `g` (`σg > 0`) and large constant
stepsize `2ω ≤ α ≤ 1`: `min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (α * (k + 1)) + η(α) * Ω^2`. -/
theorem min_condGradNorm_le_const_strongConvex_ge {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℝ}
    (hα_ge : 2 * gfwOmega Lf σg ≤ α) (hα_le : α ≤ 1)
    (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (α * ((k : ℝ) + 1)) +
        gfwEta Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2 := by
  have hω : 0 < gfwOmega Lf σg := gfwOmega_pos hf.nonneg hσ
  have hα_pos : 0 < α := by linarith
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hsum : ((k : ℝ) + 1) * (α * Smin - descentCoeff Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2) ≤
      TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hstep := compositeObj_sub_succ_ge_const_strongConvex_ge hf hg hσ hα_ge hα_le htraj i
    have hmul := mul_le_mul_of_nonneg_left hSi hα_pos.le
    linarith
  have hdiv_pos : 0 < α * ((k : ℝ) + 1) := by positivity
  have hid : ((k : ℝ) + 1) * (descentCoeff Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2) =
      (gfwEta Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2) * (α * ((k : ℝ) + 1)) := by
    rw [← gfwEta_mul_eq_descentCoeff]
    ring
  have hgoal_mul : (α * ((k : ℝ) + 1)) * Smin ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) +
        (gfwEta Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2) * (α * ((k : ℝ) + 1)) := by
    nlinarith [hsum, hid, show (α * ((k : ℝ) + 1)) * Smin = ((k : ℝ) + 1) * (α * Smin) by ring]
  have hle_div := (le_div_iff₀' hdiv_pos).2 hgoal_mul
  calc Smin ≤ ((TauCeti.compositeObj f g (x 0) - Fstar) +
        (gfwEta Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2) * (α * ((k : ℝ) + 1))) /
          (α * ((k : ℝ) + 1)) := hle_div
    _ = (TauCeti.compositeObj f g (x 0) - Fstar) / (α * ((k : ℝ) + 1)) +
          gfwEta Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2 := by
        rw [add_div, mul_div_cancel_right₀ _ hdiv_pos.ne']

/-- One-step decrease for strongly convex `g` (`0 < σg`) and constant step length
`α_k = α / ‖p_k - x_k‖` (`0 < α`):
`α * √(2 * σg * S_k) - (1 / 2) * (Lf + σg) * α^2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge_constLen_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg)
    {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ} (hα_pos : 0 < α)
    (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖) (k : ℕ) :
    α * Real.sqrt (2 * σg * condGradNorm gradf g (x k) (p k)) - (1 / 2 : ℝ) * (Lf + σg) * α ^ 2 ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  by_cases hpk : p k = x k
  · have hS0 : condGradNorm gradf g (x k) (p k) = 0 := by simp [condGradNorm_apply, hpk]
    have hx_eq : x (k + 1) = x k := by rw [htraj.step_eq k, hpk, sub_self, smul_zero, add_zero]
    rw [hS0, mul_zero, Real.sqrt_zero, mul_zero, zero_sub, hx_eq, sub_self]
    have := hf.nonneg
    linarith [show 0 ≤ (1 / 2 : ℝ) * (Lf + σg) * α ^ 2 by positivity]
  · have hnorm_pos : 0 < ‖p k - x k‖ := norm_pos_iff.2 (sub_ne_zero.2 hpk)
    have hαk : αseq k = α / ‖p k - x k‖ := hlen k hpk
    have hstep := compositeObj_sub_succ_ge hf hg htraj k
    set S := condGradNorm gradf g (x k) (p k)
    set r := ‖p k - x k‖
    have hS0 : 0 ≤ S := condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
    have hid : αseq k * S - descentCoeff Lf σg (αseq k) * r ^ 2 =
        (α * S / r + σg * α * r / 2) - (1 / 2 : ℝ) * (Lf + σg) * α ^ 2 := by
      rw [hαk, descentCoeff_apply]
      field_simp [hnorm_pos.ne']
      ring
    have hamgm : α * Real.sqrt (2 * σg * S) ≤ α * S / r + σg * α * r / 2 := by
      have ha : 0 ≤ α * S / r := by positivity
      have hb : 0 ≤ σg * α * r / 2 := by positivity
      have hsq : 0 ≤ (Real.sqrt (α * S / r) - Real.sqrt (σg * α * r / 2)) ^ 2 := sq_nonneg _
      have hsub : (Real.sqrt (α * S / r) - Real.sqrt (σg * α * r / 2)) ^ 2 =
          α * S / r + σg * α * r / 2 -
            2 * Real.sqrt ((α * S / r) * (σg * α * r / 2)) := by
        rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]
        ring
      have hprod : (α * S / r) * (σg * α * r / 2) = (α / 2) ^ 2 * (2 * σg * S) := by
        field_simp [hnorm_pos.ne']
      have h2 : 2 * Real.sqrt ((α * S / r) * (σg * α * r / 2)) = α * Real.sqrt (2 * σg * S) := by
        rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        ring
      linarith
    linarith

/-- Minimum conditional gradient norm bound for strongly convex `g` (`σg > 0`) and constant step
length `α_k = α / ‖p_k - x_k‖` (`0 < α`):
`min_{0 ≤ i ≤ k} S_i ≤ (Δ₀ / (α * √(2 * σg) * (k + 1)) + (Lf + σg) * α / (2 * √(2 * σg)))^2`. -/
theorem min_condGradNorm_le_constLen_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg)
    {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ} (hα_pos : 0 < α)
    (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      ((TauCeti.compositeObj f g (x 0) - Fstar) / (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) +
        (Lf + σg) * α / (2 * Real.sqrt (2 * σg))) ^ 2 := by
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hSmin_nn : 0 ≤ Smin :=
    Finset.le_inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩ _ fun i _ ↦
      condGradNorm_nonneg (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
  have hsum :
      ((k : ℝ) + 1) * (α * Real.sqrt (2 * σg * Smin) - (1 / 2 : ℝ) * (Lf + σg) * α ^ 2) ≤
        TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hstep := compositeObj_sub_succ_ge_constLen_strongConvex hf hg hσ hα_pos htraj hlen i
    have hsqrt_le : Real.sqrt (2 * σg * Smin) ≤
        Real.sqrt (2 * σg * condGradNorm gradf g (x i) (p i)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSi (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hα_pos.le
    linarith
  have hsqrt_split : Real.sqrt (2 * σg * Smin) = Real.sqrt (2 * σg) * Real.sqrt Smin :=
    Real.sqrt_mul (by linarith) Smin
  have hden_pos : 0 < α * Real.sqrt (2 * σg) * ((k : ℝ) + 1) := by positivity
  have hsqrt_bd :
      Real.sqrt Smin ≤
        (TauCeti.compositeObj f g (x 0) - Fstar) / (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) +
          (Lf + σg) * α / (2 * Real.sqrt (2 * σg)) := by
    rw [hsqrt_split] at hsum
    have hmul_le : Real.sqrt Smin * (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) ≤
        (TauCeti.compositeObj f g (x 0) - Fstar) +
          ((k : ℝ) + 1) * ((1 / 2 : ℝ) * (Lf + σg) * α ^ 2) := by
      linarith [show Real.sqrt Smin * (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) =
        ((k : ℝ) + 1) * (α * (Real.sqrt (2 * σg) * Real.sqrt Smin)) by ring,
        show ((k : ℝ) + 1) * (α * (Real.sqrt (2 * σg) * Real.sqrt Smin) -
          (1 / 2 : ℝ) * (Lf + σg) * α ^ 2) =
          ((k : ℝ) + 1) * (α * (Real.sqrt (2 * σg) * Real.sqrt Smin)) -
            ((k : ℝ) + 1) * ((1 / 2 : ℝ) * (Lf + σg) * α ^ 2) by ring]
    have hdiv := (le_div_iff₀ hden_pos).2 hmul_le
    have hsplit : ((TauCeti.compositeObj f g (x 0) - Fstar) +
          ((k : ℝ) + 1) * ((1 / 2 : ℝ) * (Lf + σg) * α ^ 2)) /
          (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) =
        (TauCeti.compositeObj f g (x 0) - Fstar) / (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) +
          (Lf + σg) * α / (2 * Real.sqrt (2 * σg)) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hs2 : Real.sqrt (2 * σg) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      field_simp [hα_pos.ne', hs2, hk1]
    rwa [hsplit] at hdiv
  calc Smin = (Real.sqrt Smin) ^ 2 := (Real.sq_sqrt hSmin_nn).symm
    _ ≤ ((TauCeti.compositeObj f g (x 0) - Fstar) / (α * Real.sqrt (2 * σg) * ((k : ℝ) + 1)) +
          (Lf + σg) * α / (2 * Real.sqrt (2 * σg))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_bd 2

/-- Counterexample showing that the `2ω` tail cutoff fails to guarantee
`min_{0 ≤ i ≤ k} S(x i) ≤ Δ_{k(ω)} / ∑_{i=k(ω)}^k α_i` when `ω < α_{k(ω)} < 2ω`:
on `E = ℝ` with `f(x) = (1 / 2) * x^2` (`Lf = 1`), `g(x) = (1 / 2) * x^2 + δ_{[-1,1]}(x)`
(`σg = 1`, `ω = 1 / 2`), `x₀ = 1`, `p_k = -x_k`, `F^* = F(0) = 0`, `α₀ = 3 / 4`, and
`α_{k+1} = 1 / (k + 3)`, every trajectory and stepsize assumption holds with `α_i < 2ω = 1` for
all `i ≥ 0`, yet at `k = 0`:
`min_{0 ≤ i ≤ 0} S(x^{(i)}) = 2 > 4 / 3 = Δ₀ / ∑_{i=0}^0 α_i`. -/
theorem theorem1_k_omega_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let gradf : ℝ → ℝ := id
    let g : ℝ → EReal := fun x ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
      else ⊤
    let α : ℕ → ℝ := fun k ↦ Nat.casesOn k (3 / 4 : ℝ) (fun m ↦ (1 : ℝ) / ((m : ℝ) + 3))
    let x : ℕ → ℝ := Nat.rec 1 (fun k xk ↦ xk + α k • ((-xk) - xk))
    let p : ℕ → ℝ := fun k ↦ -x k
    IsGFWAssumptions (Set.univ : Set ℝ) 1 1 f gradf g ∧
      IsGFWTrajectory gradf g x p α ∧
      Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop ∧
      (∀ z, g z ≠ ⊤ → (0 : ℝ) ≤ TauCeti.compositeObj f g z) ∧
      (g 0 ≠ ⊤ ∧ TauCeti.compositeObj f g 0 = 0) ∧
      (∀ i, α i < 2 * gfwOmega 1 1) ∧
      (TauCeti.compositeObj f g (x 0) - 0) / (∑ i ∈ Finset.Icc 0 0, α i) <
        (Finset.range (0 + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos 0)⟩
          (fun i ↦ condGradNorm gradf g (x i) (p i)) := by
  intro f gradf g α x p
  have hf_assump : IsSemiConcaveAssumption (Set.univ : Set ℝ) 1 f gradf := by
    refine ⟨zero_le_one, isOpen_univ, convex_univ, fun z _ ↦ ?_, ?_⟩
    · have hd : HasDerivAt f z z := by
        have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x * x))
            ((1 / 2 : ℝ) * (1 * z + z * 1)) z :=
          ((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (1 / 2 : ℝ)
        have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * (x * x)) = f := by ext x; dsimp only [f]; ring
        rw [heq, show (1 / 2 : ℝ) * (1 * z + z * 1) = z by ring] at h
        exact h
      refine hd.hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v ↦ by simp [gradf, innerSL_apply_apply, mul_comm]
    · have hsub : (fun z : ℝ ↦ f z - (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext z
        simp [f, Real.norm_eq_abs, sq_abs]
      rw [hsub]
      exact concaveOn_const (0 : ℝ) convex_univ
  have hg_ne_top_iff : ∀ z : ℝ, g z ≠ ⊤ ↔ z ∈ Set.Icc (-1 : ℝ) 1 := fun z ↦ by
    dsimp only [g]
    split_ifs with hz
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
    · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hz h)⟩
  have hg_eval : ∀ z ∈ Set.Icc (-1 : ℝ) 1, (g z).toReal = (1 / 2 : ℝ) * z ^ 2 := fun z hz ↦ by
    dsimp only [g]
    split_ifs
    exact EReal.toReal_coe _
  have hg_dom_eq : {z : ℝ | g z ≠ ⊤} = Set.Icc (-1 : ℝ) 1 := by
    ext z
    exact hg_ne_top_iff z
  have hg_ne_bot : ∀ z : ℝ, g z ≠ ⊥ := fun z ↦ by
    dsimp only [g]
    split_ifs
    · exact EReal.coe_ne_bot _
    · simp
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have heq : g ⁻¹' Set.Iic ⊥ = ∅ := by
        ext z; simp [hg_ne_bot z]
      rw [heq]
      exact isClosed_empty
    | top =>
      have heq : g ⁻¹' Set.Iic ⊤ = Set.univ := by ext z; simp
      rw [heq]
      exact isClosed_univ
    | coe r =>
      have heq : g ⁻¹' Set.Iic (r : EReal) =
          Set.Icc (-1 : ℝ) 1 ∩ {z : ℝ | (1 / 2 : ℝ) * z ^ 2 ≤ r} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
        dsimp only [g]
        split_ifs with hz
        · simp only [hz, true_and, EReal.coe_le_coe_iff]
        · simp [hz]
      rw [heq]
      exact isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)
  have hg_strong : StrongConvexOn {z : ℝ | g z ≠ ⊤} 1 (fun z ↦ (g z).toReal) := by
    rw [hg_dom_eq]
    have hsc : StrongConvexOn (Set.univ : Set ℝ) 1 (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) := by
      have heq : (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) = fun z : ℝ ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 := by
        ext z; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact TauCeti.strongConvexOn_half_mul_norm_sq 1
    refine ⟨convex_Icc (-1 : ℝ) 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hu_g : (g u).toReal = (1 / 2 : ℝ) * u ^ 2 := hg_eval u hu
    have hv_g : (g v).toReal = (1 / 2 : ℝ) * v ^ 2 := hg_eval v hv
    have huv_mem : a • u + b • v ∈ Set.Icc (-1 : ℝ) 1 := convex_Icc (-1 : ℝ) 1 hu hv ha hb hab
    have huv_g : (g (a • u + b • v)).toReal = (1 / 2 : ℝ) * (a • u + b • v) ^ 2 :=
      hg_eval (a • u + b • v) huv_mem
    dsimp only
    rw [huv_g, hu_g, hv_g]
    exact hsc.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  have hg_assump : IsStrongConvexRegAssumption (Set.univ : Set ℝ) 1 g := by
    refine ⟨zero_le_one, ⟨0, (hg_ne_top_iff 0).2 (by norm_num)⟩, hg_ne_bot, hg_lsc, ?_, ?_,
      Set.subset_univ _⟩
    · exact (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hg_ne_bot).2 hg_strong
    · rw [hg_dom_eq]
      exact isCompact_Icc
  have hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    cases k with
    | zero => dsimp only [α]; constructor <;> norm_num
    | succ m =>
      dsimp only [α]
      have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      refine ⟨(div_nonneg zero_le_one hm.le), (div_le_one hm).2 (by linarith)⟩
  have hx_mem : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    induction k with
    | zero => change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
    | succ k ih =>
      have hxk : x (k + 1) = (1 - α k) * x k + α k * (-x k) := by
        change x k + α k • ((-x k) - x k) = _
        rw [smul_eq_mul]
        ring
      rw [hxk]
      have hneg : -x k ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ih.2], by linarith [ih.1]⟩
      have ha := hα_mem k
      exact convex_Icc (-1 : ℝ) 1 ih hneg (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 (α k))
  have htraj : IsGFWTrajectory gradf g x p α := by
    refine ⟨(hg_ne_top_iff (x 0)).2 (hx_mem 0), fun k ↦ ?_⟩
    have hp_mem : p k ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp only [p]
      exact ⟨by linarith [(hx_mem k).2], by linarith [(hx_mem k).1]⟩
    refine ⟨⟨(hg_ne_top_iff (p k)).2 hp_mem, fun q hq ↦ ?_⟩, hα_mem k, rfl⟩
    have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := (hg_ne_top_iff q).1 hq
    have hgp : (g (p k)).toReal = (1 / 2 : ℝ) * x k ^ 2 := by
      rw [hg_eval (p k) hp_mem]
      dsimp only [p]
      ring
    have hgq : (g q).toReal = (1 / 2 : ℝ) * q ^ 2 := hg_eval q hq_mem
    simp only [Real.inner_apply, id_eq, gradf, p, hgp, hgq]
    nlinarith [sq_nonneg (q + x k)]
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hshift : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 3)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hnat
    have hcomp : Tendsto (fun m : ℕ ↦ α (m + 1)) atTop (𝓝 0) := by simpa only [α] using hshift
    exact (tendsto_add_atTop_iff_nat 1).1 hcomp
  have hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop := by
    by_contra hnot
    have hmono : Monotone (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) :=
      monotone_nat_of_le_succ fun k ↦ by
        rw [Finset.sum_range_succ α (k + 1)]
        linarith [(hα_mem (k + 1)).1]
    have hbdd : ∃ C : ℝ, ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), α i ≤ C := by
      by_contra hnb
      push Not at hnb
      apply hnot
      rw [tendsto_atTop]
      intro M
      obtain ⟨N, hN⟩ := hnb M
      exact eventually_atTop.2 ⟨N, fun k hk ↦ hN.le.trans (hmono hk)⟩
    obtain ⟨C, hC⟩ := hbdd
    have hC_nn : 0 ≤ C := by
      have h0 := hC 0
      rw [Finset.sum_range_one] at h0
      linarith [(hα_mem 0).1]
    have hsum_α : Summable α :=
      summable_of_sum_range_le (c := C) (fun k ↦ (hα_mem k).1) fun k ↦ by
        cases k with
        | zero => simpa only [Finset.range_zero, Finset.sum_empty] using hC_nn
        | succ m => exact hC m
    have hsum_shift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 3)) := by
      simpa only [α] using (summable_nat_add_iff 1).2 hsum_α
    have hsum_harm_tail : Summable (fun m : ℕ ↦ (1 / 3 : ℝ) * (1 / ((m : ℝ) + 1))) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum_shift
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      calc (1 / 3 : ℝ) * (1 / ((m : ℝ) + 1))
          = 1 / (3 * (m : ℝ) + 3) := by field_simp
        _ ≤ 1 / ((m : ℝ) + 3) := div_le_div_of_nonneg_left zero_le_one hm3 (by linarith)
    have hsum_harm_shift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := by
      have h3 := hsum_harm_tail.mul_left 3
      simpa only [← mul_assoc, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, one_mul] using h3
    have hsum_harm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa only [Nat.cast_add, Nat.cast_one] using hsum_harm_shift
    exact Real.not_summable_one_div_natCast hsum_harm
  have hF_low : ∀ z : ℝ, g z ≠ ⊤ → (0 : ℝ) ≤ TauCeti.compositeObj f g z := fun z hz ↦ by
    have hz_mem : z ∈ Set.Icc (-1 : ℝ) 1 := (hg_ne_top_iff z).1 hz
    have hgz : (g z).toReal = (1 / 2 : ℝ) * z ^ 2 := hg_eval z hz_mem
    simp only [TauCeti.compositeObj_def, f, hgz]
    positivity
  have hF_zero : g 0 ≠ ⊤ ∧ TauCeti.compositeObj f g 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    refine ⟨(hg_ne_top_iff 0).2 h0, ?_⟩
    rw [TauCeti.compositeObj_def, hg_eval 0 h0]
    dsimp only [f]
    norm_num
  have hlt_2ω : ∀ i, α i < 2 * gfwOmega 1 1 := fun i ↦ by
    have hω : 2 * gfwOmega 1 1 = 1 := by rw [gfwOmega_apply]; norm_num
    rw [hω]
    cases i with
    | zero => dsimp only [α]; norm_num
    | succ m =>
      dsimp only [α]
      have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      rw [div_lt_one hm]
      linarith
  have hfail : (TauCeti.compositeObj f g (x 0) - 0) / (∑ i ∈ Finset.Icc 0 0, α i) <
      (Finset.range (0 + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos 0)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) := by
    have hx0 : x 0 = 1 := rfl
    have hp0 : p 0 = -1 := rfl
    have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hn1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hF0 : TauCeti.compositeObj f g (x 0) = 1 := by
      rw [hx0, TauCeti.compositeObj_def, hg_eval 1 h1]
      dsimp only [f]
      norm_num
    have hS0 : condGradNorm gradf g (x 0) (p 0) = 2 := by
      rw [condGradNorm_apply, hx0, hp0, hg_eval 1 h1, hg_eval (-1) hn1]
      dsimp only [gradf]
      simp only [id_eq, Real.inner_apply]
      norm_num
    have hsum0 : ∑ i ∈ Finset.Icc 0 0, α i = 3 / 4 := by simp [α]
    have hinf0 : (Finset.range (0 + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos 0)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) = condGradNorm gradf g (x 0) (p 0) := by
      simp [Finset.range_one]
    rw [hinf0, hS0, hF0, hsum0]
    norm_num
  exact ⟨⟨hf_assump, hg_assump⟩, htraj, hα_lim, hα_div, hF_low, hF_zero, hlt_2ω, hfail⟩

/-- Existence of a minimal tail index `k(ω)` such that `α_i ≤ ω` for all `i ≥ k(ω)`. -/
theorem exists_min_cutoff_le_omega {Lf σg : ℝ} (hLf : 0 ≤ Lf) (hσ : 0 < σg)
    {α : ℕ → ℝ} (hα_zero : Tendsto α atTop (𝓝 0)) :
    ∃ kω : ℕ, (∀ i ≥ kω, α i ≤ gfwOmega Lf σg) ∧
      ∀ k : ℕ, (∀ i ≥ k, α i ≤ gfwOmega Lf σg) → kω ≤ k := by
  classical
  have hω : 0 < gfwOmega Lf σg := gfwOmega_pos hLf hσ
  have hev : ∃ N : ℕ, ∀ i ≥ N, α i ≤ gfwOmega Lf σg := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hα_zero) (gfwOmega Lf σg) hω
    exact ⟨N, fun i hi ↦ by
      have hd := hN i hi
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans hd.le⟩
  exact ⟨Nat.find hev, Nat.find_spec hev, fun k hk ↦ Nat.find_min' hev hk⟩

/-- Tail-cutoff minimum conditional gradient norm bound for strongly convex `g` (`σg > 0`, without
requiring compactness of `dom g`): if `α_i ≤ ω = σg / (Lf + σg)` for all `i ≥ k(ω)`, then for
all `k ≥ k(ω)`, `min_{0 ≤ i ≤ k} S_i ≤ Δ_{k(ω)} / ∑_{i=k(ω)}^k α_i`. -/
theorem min_condGradNorm_le_nonsummable_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hbot : ∀ z, g z ≠ ⊥) (hg : VariationalAnalysis.IsStronglyConvexWith σg g)
    (hdom : {z | g z ≠ ⊤} ⊆ domf) (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) {kω k : ℕ} (hkω : kω ≤ k)
    (hle_ω : ∀ i ≥ kω, α i ≤ gfwOmega Lf σg) (hα_pos : 0 < ∑ i ∈ Finset.Icc kω k, α i)
    {Fstar : ℝ} (hFstar : Fstar ≤ TauCeti.compositeObj f g (x (k + 1))) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x kω) - Fstar) / ∑ i ∈ Finset.Icc kω k, α i := by
  have hsc := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot).1 hg
  have hdom_mem : ∀ i, x i ∈ {z | g z ≠ ⊤} := fun i ↦ htraj.mem_dom hsc.1 i
  set Smin_tail := (Finset.Icc kω k).inf' (Finset.nonempty_Icc.2 hkω)
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hinf_le : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
      (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤ Smin_tail := by
    refine Finset.le_inf' (Finset.nonempty_Icc.2 hkω) _ fun i hi ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hi).2))
  have htele := sum_Icc_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) hkω
  have hsum : Smin_tail * ∑ i ∈ Finset.Icc kω k, α i ≤ TauCeti.compositeObj f g (x kω) - Fstar := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc kω k, Smin_tail * α i
        ≤ ∑ i ∈ Finset.Icc kω k,
            (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_ge : kω ≤ i := (Finset.mem_Icc.1 hi).1
          have hSi : Smin_tail ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
          have hmul : Smin_tail * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
            rw [mul_comm Smin_tail]
            exact mul_le_mul_of_nonneg_left hSi (htraj.step_mem_Icc i).1
          have hfund := compositeObj_add_smul_sub_le_of_isStronglyConvexWith hf hbot hg hdom
            (hdom_mem i) (htraj.sol i) (htraj.step_mem_Icc i)
          rw [← htraj.step_eq i] at hfund
          have hK_le : descentCoeff Lf σg (α i) ≤ 0 := by
            refine descentCoeff_nonpos_of_mul_le (htraj.step_mem_Icc i).1 ?_
            have h1 := mul_le_mul_of_nonneg_left (hle_ω i hi_ge)
              (by linarith [hf.nonneg] : 0 ≤ Lf + σg)
            rw [gfwOmega_apply] at h1
            have hne : Lf + σg ≠ 0 := by linarith [hf.nonneg]
            rwa [mul_div_cancel₀ _ hne] at h1
          have hK_mul : descentCoeff Lf σg (α i) * ‖p i - x i‖ ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hK_le (sq_nonneg _)
          linarith
      _ ≤ TauCeti.compositeObj f g (x kω) - Fstar := by linarith [hFstar]
  exact hinf_le.trans ((le_div_iff₀ hα_pos).2 hsum)

/-- Minimum conditional gradient norm bound under the `2ω` tail cutoff `∀ i ≥ k(ω), α_i < 2ω`
with `∑ ρ(α_i)` in the denominator. -/
theorem min_condGradNorm_le_nonsummable_strongConvex_of_lt_two_omega {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) (hg : IsStrongConvexRegAssumption domf σg g)
    (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    {kω k : ℕ} (hkω : kω ≤ k) (hlt_2ω : ∀ i ≥ kω, α i < 2 * gfwOmega Lf σg)
    (hρ_pos : 0 < ∑ i ∈ Finset.Icc kω k, gfwRho Lf σg (α i))
    {Fstar : ℝ} (hFstar : Fstar ≤ TauCeti.compositeObj f g (x (k + 1))) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x kω) - Fstar) / ∑ i ∈ Finset.Icc kω k, gfwRho Lf σg (α i) := by
  set Smin_tail := (Finset.Icc kω k).inf' (Finset.nonempty_Icc.2 hkω)
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hinf_le : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
      (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤ Smin_tail :=
    Finset.le_inf' (Finset.nonempty_Icc.2 hkω) _ fun i hi ↦
      Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hi).2))
  have htele := sum_Icc_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) hkω
  have hsum : Smin_tail * ∑ i ∈ Finset.Icc kω k, gfwRho Lf σg (α i) ≤
      TauCeti.compositeObj f g (x kω) - Fstar := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc kω k, Smin_tail * gfwRho Lf σg (α i)
        ≤ ∑ i ∈ Finset.Icc kω k,
            (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hρ_nn := gfwRho_nonneg_of_le_two_mul hf.nonneg hσ (htraj.step_mem_Icc i).1
            (hlt_2ω i (Finset.mem_Icc.1 hi).1).le
          have hSi : Smin_tail ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
          have hmul : Smin_tail * gfwRho Lf σg (α i) ≤
              gfwRho Lf σg (α i) * condGradNorm gradf g (x i) (p i) := by
            rw [mul_comm Smin_tail]
            exact mul_le_mul_of_nonneg_left hSi hρ_nn
          have hcomb := compositeObj_sub_smul_ge_combined hf hg hσ
            (htraj.mem_dom hg.convex_dom i) (htraj.sol i) (htraj.step_mem_Icc i)
          rw [← htraj.step_eq i, ← gfwRho_eq_mul_min_div hf.nonneg hσ] at hcomb
          exact hmul.trans hcomb
      _ ≤ TauCeti.compositeObj f g (x kω) - Fstar := by linarith [hFstar]
  exact hinf_le.trans ((le_div_iff₀ hρ_pos).2 hsum)

/-- Asymptotic convergence `S(x k) → 0` for strongly convex `g` (`σg > 0`) under non-summable
diminishing stepsizes (`∑ α k = ∞`, `α k → 0`). -/
theorem tendsto_condGradNorm_zero_of_nonsummable_strongConvex {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) (hg : IsStrongConvexRegAssumption domf σg g)
    (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  obtain ⟨kω, hle_ω, _⟩ := exists_min_cutoff_le_omega hf.nonneg hσ hα_zero
  have hstep_tail : ∀ i ≥ kω,
      α i * condGradNorm gradf g (x i) (p i) ≤
        TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1)) := fun i hi ↦ by
    have hmul : (Lf + σg) * α i ≤ σg := by
      have h1 := mul_le_mul_of_nonneg_left (hle_ω i hi) (by linarith [hf.nonneg] : 0 ≤ Lf + σg)
      rw [gfwOmega_apply] at h1
      have hne : Lf + σg ≠ 0 := by linarith [hf.nonneg]
      rwa [mul_div_cancel₀ _ hne] at h1
    have hsub := compositeObj_sub_smul_ge_small hf hg (htraj.mem_dom hg.convex_dom i)
      (htraj.sol i) (htraj.step_mem_Icc i) hmul
    rwa [← htraj.step_eq i] at hsub
  have hanti_tail : Antitone (fun m ↦ TauCeti.compositeObj f g (x (kω + m))) :=
    antitone_nat_of_succ_le fun m ↦ by
      have h1 := hstep_tail (kω + m) (Nat.le_add_right kω m)
      have hS0 := condGradNorm_nonneg (htraj.mem_dom hg.convex_dom (kω + m))
        (htraj.sol (kω + m))
      have hαS : 0 ≤ α (kω + m) * condGradNorm gradf g (x (kω + m)) (p (kω + m)) :=
        mul_nonneg (htraj.step_mem_Icc (kω + m)).1 hS0
      rw [← Nat.add_assoc]
      linarith
  have hF_tail : ∃ Flim, Tendsto (fun m ↦ TauCeti.compositeObj f g (x (kω + m)))
      atTop (𝓝 Flim) := by
    rcases tendsto_atTop_of_antitone hanti_tail with hbot | ⟨L, hL⟩
    · exfalso
      obtain ⟨m, hm⟩ := (tendsto_atBot.1 hbot (Fstar - 1)).exists
      linarith [hFstar (kω + m)]
    · exact ⟨L, hL⟩
  obtain ⟨Flim, hFlim_tail⟩ := hF_tail
  have hF_lim : Tendsto (fun k ↦ TauCeti.compositeObj f g (x k)) atTop (𝓝 Flim) := by
    have hshift : Tendsto (fun m ↦ TauCeti.compositeObj f g (x (m + kω))) atTop (𝓝 Flim) := by
      simpa only [Nat.add_comm] using hFlim_tail
    exact (tendsto_add_atTop_iff_nat kω).1 hshift
  refine tendsto_condGradNorm_zero_of_convergent_obj hf hg htraj hF_lim ?_ ?_
  · intro ε hε
    refine ⟨kω, fun i hi hiS ↦ ?_⟩
    have hmul : (ε / 2) * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
      rw [mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (htraj.step_mem_Icc i).1
    exact hmul.trans (hstep_tail i hi)
  · intro ε hε N
    let N' := max N kω
    have hshift_div : Tendsto (fun m ↦ ∑ i ∈ Finset.Icc N' (N' + m), α i) atTop atTop := by
      have heq : ∀ m, ∑ i ∈ Finset.Icc N' (N' + m), α i =
          (∑ i ∈ Finset.range (N' + m + 1), α i) - ∑ i ∈ Finset.range N', α i := fun m ↦ by
        have hsub : Finset.Icc N' (N' + m) = Finset.Ico N' (N' + m + 1) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hsub, ← Finset.sum_range_add_sum_Ico α (by omega : N' ≤ N' + m + 1)]
        ring
      simp_rw [heq]
      have hcomp : Tendsto (fun m ↦ ∑ i ∈ Finset.range (N' + m + 1), α i) atTop atTop :=
        hα_div.comp ((tendsto_add_atTop_nat N').congr fun m ↦ Nat.add_comm m N')
      simpa only [sub_eq_add_neg] using hcomp.atTop_add tendsto_const_nhds
    have hev_pos : ∀ᶠ m in atTop, 0 < ∑ i ∈ Finset.Icc N' (N' + m), α i :=
      (tendsto_atTop.1 hshift_div 1).mono fun _ hm ↦ by linarith
    have hev_bd : ∀ᶠ m in atTop,
        (TauCeti.compositeObj f g (x N') - Fstar) / ∑ i ∈ Finset.Icc N' (N' + m), α i < ε := by
      have hlim0 : Tendsto (fun m ↦ (TauCeti.compositeObj f g (x N') - Fstar) /
          ∑ i ∈ Finset.Icc N' (N' + m), α i) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hshift_div
      refine (hlim0.eventually (Metric.ball_mem_nhds 0 hε)).mono fun m hm ↦ ?_
      rw [Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans_lt hm
    obtain ⟨m, hm_pos, hm_bd⟩ := (hev_pos.and hev_bd).exists
    set Smin_tail := (Finset.Icc N' (N' + m)).inf' (Finset.nonempty_Icc.2 (Nat.le_add_right N' m))
      (fun i ↦ condGradNorm gradf g (x i) (p i))
    have hsum_le : Smin_tail * ∑ i ∈ Finset.Icc N' (N' + m), α i ≤
        TauCeti.compositeObj f g (x N') - Fstar := by
      have htele := sum_Icc_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i))
        (Nat.le_add_right N' m)
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.Icc N' (N' + m), Smin_tail * α i
          ≤ ∑ i ∈ Finset.Icc N' (N' + m),
              (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_ge : kω ≤ i := (le_max_right N kω).trans (Finset.mem_Icc.1 hi).1
            have hSi : Smin_tail ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
            have hmul : Smin_tail * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
              rw [mul_comm Smin_tail]
              exact mul_le_mul_of_nonneg_left hSi (htraj.step_mem_Icc i).1
            exact hmul.trans (hstep_tail i hi_ge)
        _ ≤ TauCeti.compositeObj f g (x N') - Fstar := by linarith [hFstar (N' + m + 1)]
    have hinf_lt : Smin_tail < ε := ((le_div_iff₀ hm_pos).2 hsum_le).trans_lt hm_bd
    have hne : (Finset.Icc N' (N' + m)).Nonempty :=
      Finset.nonempty_Icc.2 (Nat.le_add_right N' m)
    obtain ⟨i, hi_mem, hi_lt⟩ := (Finset.inf'_lt_iff hne).1 hinf_lt
    exact ⟨i, (le_max_left N kω).trans (Finset.mem_Icc.1 hi_mem).1, hi_lt⟩

/-- One-step adaptive decrease for strongly convex `g` (`0 < σg`):
`ω * S(x) ≤ F(x) - F(x + adaptiveStepSize Lf σg gradf g x p • (p - x))`. -/
theorem compositeObj_sub_adaptive_ge_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : E}
    (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p) :
    gfwOmega Lf σg * condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize Lf σg gradf g x p • (p - x)) := by
  have hpos : 0 < Lf + σg := by linarith [hf.nonneg]
  have hS0 := condGradNorm_nonneg hx hp
  by_cases hr0 : ‖p - x‖ ^ 2 = 0
  · have hpx : p = x := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hr0))
    simp [condGradNorm_apply, hpx]
  · have hr_pos : 0 < ‖p - x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hr0)
    set r2 := ‖p - x‖ ^ 2
    have hr2_ne : r2 ≠ 0 := hr_pos.ne'
    by_cases hratio : adaptiveStepRatio Lf σg gradf g x p ≤ 1
    · have htoto := compositeObj_sub_adaptive_ge_toto hf hg hpos hx hp hratio
      have hsq : 4 * (condGradNorm gradf g x p / r2) * (σg / 2) ≤
          (condGradNorm gradf g x p / r2 + σg / 2) ^ 2 := by
        nlinarith [sq_nonneg (condGradNorm gradf g x p / r2 - σg / 2)]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ r2 / (2 * (Lf + σg)))
      have hid : r2 / (2 * (Lf + σg)) *
            (4 * (condGradNorm gradf g x p / r2) * (σg / 2)) =
          gfwOmega Lf σg * condGradNorm gradf g x p := by
        rw [gfwOmega_apply]
        field_simp [hpos.ne', hr2_ne]
        ring
      linarith
    · have htata := compositeObj_sub_adaptive_ge_tata hf hg hpos hx hp (lt_of_not_ge hratio)
      have hratio_gt : 1 < (1 / (Lf + σg)) * (condGradNorm gradf g x p / r2 + σg / 2) :=
        lt_of_not_ge hratio
      have hden_pos : 0 < σg / 2 + Lf := by linarith [hf.nonneg]
      have hSr : (σg / 2 + Lf) * r2 < condGradNorm gradf g x p := by
        have h1 : Lf + σg < condGradNorm gradf g x p / r2 + σg / 2 :=
          (one_lt_div hpos).1 (by simpa only [one_div_mul_eq_div] using hratio_gt)
        have h2 : Lf + σg / 2 < condGradNorm gradf g x p / r2 := by linarith
        have h3 := (lt_div_iff₀ hr_pos).1 h2
        linarith
      have hLf_half : (Lf / 2) * r2 ≤
          (Lf / 2) * (condGradNorm gradf g x p / (σg / 2 + Lf)) := by
        have hle := (le_div_iff₀' hden_pos).2 hSr.le
        exact mul_le_mul_of_nonneg_left hle (div_nonneg hf.nonneg zero_le_two)
      have hid1 : condGradNorm gradf g x p -
            (Lf / 2) * (condGradNorm gradf g x p / (σg / 2 + Lf)) =
          ((σg + Lf) / (σg + 2 * Lf)) * condGradNorm gradf g x p := by
        have hne1 : σg / 2 + Lf ≠ 0 := hden_pos.ne'
        have hne2 : σg + 2 * Lf ≠ 0 := by linarith [hf.nonneg]
        have hmul_eq : (σg / 2 + Lf) * ((Lf / 2) * (condGradNorm gradf g x p / (σg / 2 + Lf)) +
            ((σg + Lf) / (σg + 2 * Lf)) * condGradNorm gradf g x p) =
            (σg / 2 + Lf) * condGradNorm gradf g x p := by
          have ht1 : (σg / 2 + Lf) * ((Lf / 2) * (condGradNorm gradf g x p / (σg / 2 + Lf))) =
              (Lf / 2) * condGradNorm gradf g x p := by
            rw [mul_left_comm, mul_div_cancel₀ _ hne1]
          have ht2 : (σg / 2 + Lf) * (((σg + Lf) / (σg + 2 * Lf)) * condGradNorm gradf g x p) =
              ((σg + Lf) / 2) * condGradNorm gradf g x p := by
            have hs : σg / 2 + Lf = (1 / 2 : ℝ) * (σg + 2 * Lf) := by ring
            calc (σg / 2 + Lf) * (((σg + Lf) / (σg + 2 * Lf)) * condGradNorm gradf g x p)
                = (1 / 2 : ℝ) * (((σg + Lf) / (σg + 2 * Lf)) * (σg + 2 * Lf)) *
                    condGradNorm gradf g x p := by rw [hs]; ring
              _ = ((σg + Lf) / 2) * condGradNorm gradf g x p := by
                  rw [div_mul_cancel₀ _ hne2]; ring
          rw [mul_add, ht1, ht2]
          ring
        linarith [mul_left_cancel₀ hne1 hmul_eq]
      have hω_le : gfwOmega Lf σg ≤ (σg + Lf) / (σg + 2 * Lf) := by
        rw [gfwOmega_apply, div_le_div_iff₀ hpos (by linarith [hf.nonneg])]
        nlinarith [sq_nonneg Lf]
      have hmul_S := mul_le_mul_of_nonneg_right hω_le hS0
      linarith

/-- Minimum conditional gradient norm bound for strongly convex `g` (`σg > 0`) with the adaptive
stepsize: `min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (ω * (k + 1))`. -/
theorem min_condGradNorm_le_adaptive_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize Lf σg gradf g (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (gfwOmega Lf σg * ((k : ℝ) + 1)) := by
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hω := gfwOmega_pos hf.nonneg hσ
  have hsum : ((k : ℝ) + 1) * (gfwOmega Lf σg * Smin) ≤ TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hstep := compositeObj_sub_adaptive_ge_strongConvex hf hg hσ
      (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
    rw [← hadapt i, ← htraj.step_eq i] at hstep
    exact (mul_le_mul_of_nonneg_left hSi hω.le).trans hstep
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Minimum conditional gradient norm bound for strongly convex `g` (`σg > 0`) with exact line
search: `min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (ω * (k + 1))`. -/
theorem min_condGradNorm_le_lineSearch_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ}
    (hls : IsExactLineSearchGFW f gradf g x p α)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (gfwOmega Lf σg * ((k : ℝ) + 1)) := by
  have htraj := hls.to_trajectory
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hω := gfwOmega_pos hf.nonneg hσ
  have hsum : ((k : ℝ) + 1) * (gfwOmega Lf σg * Smin) ≤ TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hadapt := compositeObj_sub_adaptive_ge_strongConvex hf hg hσ
      (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
    have hdom := (hls.step i).compositeObj_sub_ge_adaptive (Lf := Lf) hσ.le
      (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
    rw [← htraj.step_eq i] at hdom
    exact (mul_le_mul_of_nonneg_left hSi hω.le).trans (hadapt.trans hdom)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Asymptotic convergence `S(x k) → 0` for the adaptive stepsize with strongly convex `g`
(`σg > 0`). -/
theorem tendsto_condGradNorm_zero_of_adaptive_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize Lf σg gradf g (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_sub_succ_ge_mul (gfwOmega_pos hf.nonneg hσ) hFstar
    (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦ by
      have h := compositeObj_sub_adaptive_ge_strongConvex hf hg hσ
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      rwa [← hadapt k, ← htraj.step_eq k] at h

/-- Asymptotic convergence `S(x k) → 0` for exact line search with strongly convex `g` (`σg > 0`).
-/
theorem tendsto_condGradNorm_zero_of_lineSearch_strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : ℕ → E} {α : ℕ → ℝ}
    (hls : IsExactLineSearchGFW f gradf g x p α)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) :=
  let htraj := hls.to_trajectory
  tendsto_zero_of_eventually_sub_succ_ge_mul (gfwOmega_pos hf.nonneg hσ) hFstar
    (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦ by
      have hadapt := compositeObj_sub_adaptive_ge_strongConvex hf hg hσ
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      have hdom := (hls.step k).compositeObj_sub_ge_adaptive (Lf := Lf) hσ.le
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      rw [← htraj.step_eq k] at hdom
      exact hadapt.trans hdom

end StronglyConvexRegime

/-! ### 3. Concave `f` (`Lf = 0`: Section 4.1 Row 3, Appendix B.2.3 & Table 5) -/

section ConcaveRegime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `Lf = 0` (concave `f`) and `0 ≤ σg`, `α * S(x) ≤ F(x) - F(x + α • (p - x))` for every
`α ∈ [0, 1]`. -/
theorem compositeObj_sub_smul_ge_concave {domf : Set E} {σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) := by
  have hfund := compositeObj_add_smul_sub_le hf hg hx hp hα
  have hK : descentCoeff 0 σg α ≤ 0 := by
    rw [descentCoeff_concave]
    have h1 : 0 ≤ (σg / 2) * α * (1 - α) :=
      mul_nonneg (mul_nonneg (div_nonneg hg.nonneg zero_le_two) hα.1) (sub_nonneg.2 hα.2)
    linarith
  have hK_mul : descentCoeff 0 σg α * ‖p - x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg _)
  linarith

/-- One-step decrease for concave `f` (`Lf = 0`) and constant stepsize `α ∈ [0, 1]`. -/
theorem compositeObj_sub_succ_ge_const_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℝ}
    (hα_mem : α ∈ Set.Icc (0 : ℝ) 1) (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    (k : ℕ) :
    α * condGradNorm gradf g (x k) (p k) ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have h := compositeObj_sub_smul_ge_concave hf hg (htraj.mem_dom hg.convex_dom k)
    (htraj.sol k) hα_mem
  have hstep := htraj.step_eq k
  rwa [← hstep] at h

/-- Minimum conditional gradient norm bound for concave `f` (`Lf = 0`) and constant stepsize
`0 < α ≤ 1`: `min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (α * (k + 1))`. -/
theorem min_condGradNorm_le_const_concave {domf : Set E} {σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / (α * ((k : ℝ) + 1)) := by
  have h := min_condGradNorm_le_const hf hg hα_pos hα_le htraj hFstar k
  simpa only [zero_mul, zero_div, add_zero] using h

/-- Asymptotic convergence `S(x k) → 0` for concave `f` (`Lf = 0`) and constant stepsize
`0 < α ≤ 1`. -/
theorem tendsto_condGradNorm_zero_of_const_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (htraj : IsGFWTrajectory gradf g x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_sub_succ_ge_mul hα_pos hFstar
    (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦
      compositeObj_sub_succ_ge_const_concave hf hg ⟨hα_pos.le, hα_le⟩ htraj k

/-- One-step decrease for concave `f` (`Lf = 0`) and constant step length `α_k = α / ‖p_k - x_k‖`.
-/
theorem compositeObj_sub_succ_ge_constLen_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖) (k : ℕ) :
    (α / Metric.diam {z | g z ≠ ⊤}) * condGradNorm gradf g (x k) (p k) ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have h := compositeObj_sub_succ_ge_constLen hf hg hα_pos htraj hlen k
  simpa only [zero_mul, zero_div, sub_zero] using h

/-- Minimum conditional gradient norm bound for concave `f` (`Lf = 0`) and constant step length:
`min_{0 ≤ i ≤ k} S_i ≤ (Δ₀ * Ω) / (α * (k + 1))`. -/
theorem min_condGradNorm_le_constLen_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      ((TauCeti.compositeObj f g (x 0) - Fstar) * Metric.diam {z | g z ≠ ⊤}) /
        (α * ((k : ℝ) + 1)) := by
  have h := min_condGradNorm_le_constLen hf hg hα_pos htraj hlen hFstar k
  simpa only [zero_mul, zero_div, add_zero] using h

/-- Asymptotic convergence `S(x k) → 0` for concave `f` (`Lf = 0`) and constant step length. -/
theorem tendsto_condGradNorm_zero_of_constLen_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {αseq : ℕ → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (htraj : IsGFWTrajectory gradf g x p αseq)
    (hlen : ∀ k, p k ≠ x k → αseq k = α / ‖p k - x k‖)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  by_cases hΩ0 : Metric.diam {z | g z ≠ ⊤} = 0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hpk : p k = x k := by
      have hd := norm_sub_le_diam_dom hg.isCompact_dom
        (htraj.mem_dom hg.convex_dom k) (htraj.sol_mem_dom k)
      rw [hΩ0] at hd
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hd (norm_nonneg _)))
    simp [condGradNorm_apply, hpk]
  · have hΩ_pos : 0 < Metric.diam {z | g z ≠ ⊤} :=
      lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hΩ0)
    exact tendsto_zero_of_eventually_sub_succ_ge_mul (div_pos hα_pos hΩ_pos) hFstar
      (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦
        compositeObj_sub_succ_ge_constLen_concave hf hg hα_pos htraj hlen k

/-- One-step decrease for concave `f` (`Lf = 0`) and general stepsizes `α k ∈ [0, 1]`. -/
theorem compositeObj_sub_succ_ge_nonsummable_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) :
    α k * condGradNorm gradf g (x k) (p k) ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have h := compositeObj_sub_succ_ge_nonsummable hf hg htraj k
  simpa only [zero_mul, zero_div, sub_zero] using h

/-- Minimum conditional gradient norm bound for concave `f` (`Lf = 0`) and general stepsizes:
`min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / ∑_{i=0}^k α_i`. -/
theorem min_condGradNorm_le_nonsummable_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ)
    (hα_pos : 0 < ∑ i ∈ Finset.range (k + 1), α i)
    {Fstar : ℝ} (hFstar : Fstar ≤ TauCeti.compositeObj f g (x (k + 1))) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / ∑ i ∈ Finset.range (k + 1), α i := by
  have h := min_condGradNorm_le_nonsummable hf hg htraj k hα_pos hFstar
  simpa only [zero_mul, zero_div, add_zero] using h

/-- Asymptotic convergence `S(x k) → 0` for concave `f` (`Lf = 0`) and non-summable stepsizes
(without assuming `α k → 0`). -/
theorem tendsto_condGradNorm_zero_of_nonsummable_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hα_div : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), α i) atTop atTop)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) := by
  have hanti : Antitone (fun k ↦ TauCeti.compositeObj f g (x k)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have h1 := compositeObj_sub_succ_ge_nonsummable_concave hf hg htraj k
      have hS0 := condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      have hαS := mul_nonneg (htraj.step_mem_Icc k).1 hS0
      linarith
  have hF_lim_ex : ∃ Flim, Tendsto (fun k ↦ TauCeti.compositeObj f g (x k)) atTop (𝓝 Flim) := by
    rcases tendsto_atTop_of_antitone hanti with hbot | ⟨L, hL⟩
    · exfalso
      obtain ⟨k, hk⟩ := (tendsto_atBot.1 hbot (Fstar - 1)).exists
      linarith [hFstar k]
    · exact ⟨L, hL⟩
  obtain ⟨Flim, hF_lim⟩ := hF_lim_ex
  refine tendsto_condGradNorm_zero_of_convergent_obj hf hg htraj hF_lim ?_ ?_
  · intro ε hε
    refine ⟨0, fun i _ hiS ↦ ?_⟩
    have hmul : (ε / 2) * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
      rw [mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (htraj.step_mem_Icc i).1
    exact hmul.trans (compositeObj_sub_succ_ge_nonsummable_concave hf hg htraj i)
  · intro ε hε N
    have hshift_div : Tendsto (fun m ↦ ∑ i ∈ Finset.Icc N (N + m), α i) atTop atTop := by
      have heq : ∀ m, ∑ i ∈ Finset.Icc N (N + m), α i =
          (∑ i ∈ Finset.range (N + m + 1), α i) - ∑ i ∈ Finset.range N, α i := fun m ↦ by
        have hsub : Finset.Icc N (N + m) = Finset.Ico N (N + m + 1) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hsub, ← Finset.sum_range_add_sum_Ico α (by omega : N ≤ N + m + 1)]
        ring
      simp_rw [heq]
      have hcomp : Tendsto (fun m ↦ ∑ i ∈ Finset.range (N + m + 1), α i) atTop atTop :=
        hα_div.comp ((tendsto_add_atTop_nat N).congr fun m ↦ Nat.add_comm m N)
      simpa only [sub_eq_add_neg] using hcomp.atTop_add tendsto_const_nhds
    have hev_pos : ∀ᶠ m in atTop, 0 < ∑ i ∈ Finset.Icc N (N + m), α i :=
      (tendsto_atTop.1 hshift_div 1).mono fun _ hm ↦ by linarith
    have hev_bd : ∀ᶠ m in atTop,
        (TauCeti.compositeObj f g (x N) - Fstar) / ∑ i ∈ Finset.Icc N (N + m), α i < ε := by
      have hlim0 : Tendsto (fun m ↦ (TauCeti.compositeObj f g (x N) - Fstar) /
          ∑ i ∈ Finset.Icc N (N + m), α i) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hshift_div
      refine (hlim0.eventually (Metric.ball_mem_nhds 0 hε)).mono fun m hm ↦ ?_
      rw [Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans_lt hm
    obtain ⟨m, hm_pos, hm_bd⟩ := (hev_pos.and hev_bd).exists
    set Smin_tail := (Finset.Icc N (N + m)).inf' (Finset.nonempty_Icc.2 (Nat.le_add_right N m))
      (fun i ↦ condGradNorm gradf g (x i) (p i))
    have hsum_le : Smin_tail * ∑ i ∈ Finset.Icc N (N + m), α i ≤
        TauCeti.compositeObj f g (x N) - Fstar := by
      have htele := sum_Icc_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) (Nat.le_add_right N m)
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.Icc N (N + m), Smin_tail * α i
          ≤ ∑ i ∈ Finset.Icc N (N + m),
              (TauCeti.compositeObj f g (x i) - TauCeti.compositeObj f g (x (i + 1))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hSi : Smin_tail ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
            have hmul : Smin_tail * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
              rw [mul_comm Smin_tail]
              exact mul_le_mul_of_nonneg_left hSi (htraj.step_mem_Icc i).1
            exact hmul.trans (compositeObj_sub_succ_ge_nonsummable_concave hf hg htraj i)
        _ ≤ TauCeti.compositeObj f g (x N) - Fstar := by linarith [hFstar (N + m + 1)]
    have hinf_lt : Smin_tail < ε := ((le_div_iff₀ hm_pos).2 hsum_le).trans_lt hm_bd
    have hne : (Finset.Icc N (N + m)).Nonempty :=
      Finset.nonempty_Icc.2 (Nat.le_add_right N m)
    obtain ⟨i, hi_mem, hi_lt⟩ := (Finset.inf'_lt_iff hne).1 hinf_lt
    exact ⟨i, (Finset.mem_Icc.1 hi_mem).1, hi_lt⟩

/-- For concave `f` (`Lf = 0`), whenever `σg = 0` or `p ≠ x`, the adaptive stepsize equals `1`. -/
theorem adaptiveStepSize_zero_eq_one {σg : ℝ} (hσ : 0 ≤ σg) {g : E → EReal}
    (hg : VariationalAnalysis.IsStronglyConvexWith σg g) (hbot : ∀ z, g z ≠ ⊥)
    {gradf : E → E} {x p : E} (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p)
    (hdiff : σg = 0 ∨ p ≠ x) :
    adaptiveStepSize 0 σg gradf g x p = 1 := by
  rcases hdiff with rfl | hne
  · simp [adaptiveStepSize_apply]
  · by_cases hσ0 : σg = 0
    · subst hσ0; simp [adaptiveStepSize_apply]
    · have hσ_pos : 0 < σg := lt_of_le_of_ne hσ (Ne.symm hσ0)
      have hr_pos : 0 < ‖p - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
      have hs := half_mul_norm_sub_sq_le_condGradNorm hg hbot hx hp
      rw [norm_sub_rev] at hs
      have hdiv : σg / 2 ≤ condGradNorm gradf g x p / ‖p - x‖ ^ 2 :=
        (le_div_iff₀ hr_pos).2 (by linarith)
      have hratio : 1 ≤ adaptiveStepRatio 0 σg gradf g x p := by
        rw [adaptiveStepRatio_apply, zero_add]
        have h1 : σg ≤ condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2 := by linarith
        calc (1 : ℝ) = (1 / σg) * σg := by field_simp [hσ_pos.ne']
          _ ≤ (1 / σg) * (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2) :=
              mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hσ_pos.le)
      rw [adaptiveStepSize_of_pos (by linarith), min_eq_left hratio]

/-- One-step adaptive decrease for concave `f` (`Lf = 0`):
`S(x) ≤ F(x) - F(x + adaptiveStepSize 0 σg gradf g x p • (p - x))`. -/
theorem compositeObj_sub_adaptive_ge_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) :
    condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize 0 σg gradf g x p • (p - x)) := by
  by_cases hpx : p = x
  · simp [condGradNorm_apply, hpx]
  · rw [adaptiveStepSize_zero_eq_one hg.nonneg hg.isStronglyConvexWith hg.ne_bot hx hp
      (Or.inr hpx)]
    simpa only [one_mul] using
      compositeObj_sub_smul_ge_concave hf hg hx hp (right_mem_Icc.2 zero_le_one)

/-- Minimum conditional gradient norm bound for concave `f` (`Lf = 0`) with the adaptive stepsize:
`min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (k + 1)`. -/
theorem min_condGradNorm_le_adaptive_concave {domf : Set E} {σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize 0 σg gradf g (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) := by
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hsum : ((k : ℝ) + 1) * Smin ≤ TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hstep := compositeObj_sub_adaptive_ge_concave hf hg
      (htraj.mem_dom hg.convex_dom i) (htraj.sol i)
    rw [← hadapt i, ← htraj.step_eq i] at hstep
    exact hSi.trans hstep
  exact (le_div_iff₀' (by positivity)).2 hsum

/-- Minimum conditional gradient norm bound for concave `f` (`Lf = 0`) with exact line search:
`min_{0 ≤ i ≤ k} S_i ≤ Δ₀ / (k + 1)`. -/
theorem min_condGradNorm_le_lineSearch_concave {domf : Set E} {σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (hls : IsExactLineSearchGFW f gradf g x p α)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      (TauCeti.compositeObj f g (x 0) - Fstar) / ((k : ℝ) + 1) := by
  have htraj := hls.to_trajectory
  set Smin := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hsum : ((k : ℝ) + 1) * Smin ≤ TauCeti.compositeObj f g (x 0) - Fstar := by
    refine telescope_const_le_sub_bound (fun i ↦ TauCeti.compositeObj f g (x i)) Fstar _ k
      (hFstar (k + 1)) fun i hi ↦ ?_
    have hSi : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hstep := compositeObj_sub_smul_ge_concave hf hg
      (htraj.mem_dom hg.convex_dom i) (htraj.sol i) (right_mem_Icc.2 zero_le_one)
    have hdom := (hls.step i).compositeObj_sub_ge_of_mem_Icc (right_mem_Icc.2 zero_le_one)
    rw [← htraj.step_eq i] at hdom
    rw [one_mul] at hstep
    exact hSi.trans (hstep.trans hdom)
  exact (le_div_iff₀' (by positivity)).2 hsum

/-- Asymptotic convergence `S(x k) → 0` for concave `f` (`Lf = 0`) with the adaptive stepsize. -/
theorem tendsto_condGradNorm_zero_of_adaptive_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize 0 σg gradf g (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_sub_succ_ge_mul zero_lt_one hFstar
    (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦ by
      have h := compositeObj_sub_adaptive_ge_concave hf hg
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k)
      rw [← hadapt k, ← htraj.step_eq k] at h
      simpa only [one_mul] using h

/-- Asymptotic convergence `S(x k) → 0` for concave `f` (`Lf = 0`) with exact line search. -/
theorem tendsto_condGradNorm_zero_of_lineSearch_concave {domf : Set E} {σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf 0 f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (hls : IsExactLineSearchGFW f gradf g x p α)
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj f g (x k)) :
    Tendsto (fun k ↦ condGradNorm gradf g (x k) (p k)) atTop (𝓝 0) :=
  let htraj := hls.to_trajectory
  tendsto_zero_of_eventually_sub_succ_ge_mul zero_lt_one hFstar
    (fun k ↦ condGradNorm_nonneg (htraj.mem_dom hg.convex_dom k) (htraj.sol k)) 0 fun k _ ↦ by
      have hstep := compositeObj_sub_smul_ge_concave hf hg
        (htraj.mem_dom hg.convex_dom k) (htraj.sol k) (right_mem_Icc.2 zero_le_one)
      have hdom := (hls.step k).compositeObj_sub_ge_of_mem_Icc (right_mem_Icc.2 zero_le_one)
      rw [← htraj.step_eq k] at hdom
      linarith [hstep.trans hdom]

end ConcaveRegime

end Papers.arxiv_2110_14759

end
