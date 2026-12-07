module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Ghilli, Dirk A. Lorenz,
   and Elena Resmerita, "Nonconvex flexible sparsity regularization: theory and
   monotone numerical schemes", arXiv:2111.06281 (2021-11-11),
   https://arxiv.org/abs/2111.06281. Original paper copyright (c) 2021 Daria Ghilli,
   Dirk A. Lorenz, and Elena Resmerita, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2111_06281.ConcaveDuality
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iteratively Reweighted Quadratic Regularization

Formalization of Section 4 of Daria Ghilli, Dirk A. Lorenz, and
Elena Resmerita, *Nonconvex flexible sparsity regularization: theory and monotone
numerical schemes* (`arXiv:2111.06281`, `Arxiv2.tex`, lines 621–692).

## Main declarations

- **Objective and quadratic majorization surrogate**:
  `Papers.arxiv_2111_06281.irls2Obj`,
  `Papers.arxiv_2111_06281.irls2Surrogate`,
  `Papers.arxiv_2111_06281.irls2Obj_le_irls2Surrogate`,
  `Papers.arxiv_2111_06281.irls2Obj_eq_irls2Surrogate_of_mem_superdiffReal`,
  `Papers.arxiv_2111_06281.irls2Obj_eq_iInf_irls2Surrogate`.
- **Iteratively reweighted quadratic scheme and well-posedness**:
  `Papers.arxiv_2111_06281.IsIRLS2Step`,
  `Papers.arxiv_2111_06281.IsIRLS2Traj`,
  `Papers.arxiv_2111_06281.irls2BilinForm`,
  `Papers.arxiv_2111_06281.isCoercive_irls2BilinForm`,
  `Papers.arxiv_2111_06281.existsUnique_irls2Next`,
  `Papers.arxiv_2111_06281.irls2Next`.
- **Descent and convergence lemmas (Lemma 4.1 `\label{lem:descent}` and Lemma 4.2)**:
  `Papers.arxiv_2111_06281.irls2_descent`,
  `Papers.arxiv_2111_06281.IsIRLS2Traj.descent`,
  `Papers.arxiv_2111_06281.irls2_partial_sum_bound`,
  `Papers.arxiv_2111_06281.irls2_tendsto_obj`,
  `Papers.arxiv_2111_06281.irls2_summable_norm_A_diff_sq`,
  `Papers.arxiv_2111_06281.irls2_summable_weighted_diff_sq`,
  `Papers.arxiv_2111_06281.irls2_tendsto_norm_A_diff`,
  `Papers.arxiv_2111_06281.irls2_tendsto_weighted_diff_sq`.
- **Infinite-dimensional non-degenerate witness**:
  `Papers.arxiv_2111_06281.irls2_hilbert_witness`.

## Source correspondence

Corresponds to Section 4 (`\label{it_T}`, lines 621–692) of
`Arxiv2.tex` (`arXiv:2111.06281v1`).

## Formalization Notes

1. **Majorization display (`\label{quadr}`, line 636)**: the source writes
   `min_{x ≥ 0} [‖Ax - y‖² + α ∑_{k=1}^∞ s_k |x_k|² - ψ_k^⊕(s_k)]` (missing `α` on
   `-ψ_k^⊕(s_k)` and restricting `x ≥ 0` instead of `x ∈ ℓ²`, `s ≥ 0`). The true
   quadratic surrogate `irls2Surrogate` multiplies `s_k |x_k|² - ψ_k^⊕(s_k)` by `α`
   for `x ∈ ℓ²` and `s_k ≥ 0`.
2. **Proof display of Lemma 4.1 (`\label{lem:descent}`, lines 658–667)**: in the
   intermediate display, `‖Ax^n - y‖² - ‖Ax^{n+1} - y‖²` omits the factor `2` on
   `⟪x^n - x^{n+1}, A*(Ax^{n+1} - y)⟫`, and the next line omits `2 α` on
   `s_k^n x_k^{n+1} (x_k^n - x_k^{n+1})`. Both Lemma 4.1 and Lemma 4.2 remain
   completely valid as stated once the exact Hilbert-space polarization identity
   `‖u‖² - ‖v‖² = ‖u - v‖² + 2 ⟪u - v, v⟫` is retained.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2111_06281

/-! ### Helper identities for `ℓ²` and quadratic differences -/

section Helpers

private lemma l2_summable_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k ↦ |x k| ^ 2 := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
    (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma l2_norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) : ‖x‖ ^ 2 = ∑' k, |x k| ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma hilbert_norm_sq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u‖ ^ 2 - ‖v‖ ^ 2 = ‖u - v‖ ^ 2 + 2 * ⟪u - v, v⟫_ℝ := by
  have hu : u = (u - v) + v := by abel
  nth_rw 1 [hu]
  rw [norm_add_sq_real]
  ring

private lemma real_sq_sub_sub_two_mul (a b : ℝ) :
    |a| ^ 2 - |b| ^ 2 - 2 * b * (a - b) = (a - b) ^ 2 := by
  rw [sq_abs, sq_abs]
  ring

private lemma summable_mul_sub_sq_of_summable {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    {a b : ℕ → ℝ} (ha : Summable fun k ↦ s k * |a k| ^ 2)
    (hb : Summable fun k ↦ s k * |b k| ^ 2) :
    Summable fun k ↦ s k * (a k - b k) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hs k) (sq_nonneg _)) (fun k ↦ ?_)
    ((ha.add hb).mul_left 2)
  have hsq : (a k - b k) ^ 2 ≤ 2 * |a k| ^ 2 + 2 * |b k| ^ 2 := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (a k + b k)]
  calc
    s k * (a k - b k) ^ 2 ≤ s k * (2 * |a k| ^ 2 + 2 * |b k| ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (hs k)
    _ = 2 * (s k * |a k| ^ 2 + s k * |b k| ^ 2) := by ring

private lemma summable_mul_abs_mul_of_summable {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    {a b : ℕ → ℝ} (ha : Summable fun k ↦ s k * |a k| ^ 2)
    (hb : Summable fun k ↦ s k * |b k| ^ 2) :
    Summable fun k ↦ s k * b k * (a k - b k) := by
  refine ((ha.add hb).mul_left 2).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hs k)]
  have h1 : |b k| * |a k - b k| ≤ (3 / 2 : ℝ) * |b k| ^ 2 + (1 / 2 : ℝ) * |a k| ^ 2 := by
    rw [sq_abs, sq_abs]
    rcases abs_cases (a k - b k) with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;>
      rcases abs_cases (b k) with ⟨hbpos, _⟩ | ⟨hbneg, _⟩ <;>
      nlinarith [sq_nonneg (a k - b k), sq_nonneg (b k), sq_nonneg (a k + b k)]
  calc
    s k * |b k| * |a k - b k| = s k * (|b k| * |a k - b k|) := by ring
    _ ≤ s k * ((3 / 2 : ℝ) * |b k| ^ 2 + (1 / 2 : ℝ) * |a k| ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (hs k)
    _ ≤ 2 * (s k * |a k| ^ 2 + s k * |b k| ^ 2) := by
      have ha0 : 0 ≤ s k * |a k| ^ 2 := mul_nonneg (hs k) (sq_nonneg _)
      have hb0 : 0 ≤ s k * |b k| ^ 2 := mul_nonneg (hs k) (sq_nonneg _)
      linarith

end Helpers

/-! ### Objective and quadratic majorization surrogate -/

section ObjectiveAndSurrogate

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The nonconvex regularized objective `F(x) = ‖A x - y‖² + α ∑' k, ψ k (|x k|²)`. -/
def irls2Obj (ψ : ℕ → ℝ → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ‖A x - y‖ ^ 2 + α * ∑' k, ψ k (|x k| ^ 2)

/-- Unfolding formula for `irls2Obj`. -/
theorem irls2Obj_def (ψ : ℕ → ℝ → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    irls2Obj ψ A y α x = ‖A x - y‖ ^ 2 + α * ∑' k, ψ k (|x k| ^ 2) := rfl

/-- Evaluation of `irls2Obj` at `0` when `ψ k 0 = 0` for all `k`. -/
@[simp]
theorem irls2Obj_zero {ψ : ℕ → ℝ → ℝ} (h0 : ∀ k, ψ k 0 = 0)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ) :
    irls2Obj ψ A y α 0 = ‖y‖ ^ 2 := by
  simp [irls2Obj_def, h0]

/-- Nonnegativity of `irls2Obj` when `0 ≤ α` and `ψ k t ≥ 0` for `t ≥ 0`. -/
theorem irls2Obj_nonneg {ψ : ℕ → ℝ → ℝ} (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 ≤ α)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ irls2Obj ψ A y α x := by
  rw [irls2Obj_def]
  have htsum : 0 ≤ ∑' k, ψ k (|x k| ^ 2) :=
    tsum_nonneg fun k ↦ hψ_nonneg k (|x k| ^ 2) (sq_nonneg _)
  positivity

/-- Nonnegativity of `irls2Obj` deduced from `MonotoneOn (ψ k) (Ici 0)` and `ψ k 0 = 0`. -/
theorem irls2Obj_nonneg_of_zero {ψ : ℕ → ℝ → ℝ}
    (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0)) (h0 : ∀ k, ψ k 0 = 0)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 ≤ α)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ irls2Obj ψ A y α x :=
  irls2Obj_nonneg (fun k _ ht ↦ (h0 k) ▸ hmono k le_rfl ht ht) A y hα x

/-- The quadratic majorization surrogate functional in `EReal` corresponding to `\label{quadr}`:
`‖A x - y‖² + α * (⨆ F : Finset ℕ, ∑ k ∈ F, ((s k * |x k|² : EReal) - (ψ_k)^⊕(s k)))`,
using the canonical extended-real supremum of finite partial sums so the series is unconditionally
defined in `[0, ∞]` for all nonnegative surrogate terms without real-topology convergence issues. -/
def irls2Surrogate (ψ : ℕ → ℝ → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (s : ℕ → ℝ) : EReal :=
  ((‖A x - y‖ ^ 2 : ℝ) : EReal) +
    (α : EReal) * ⨆ F : Finset ℕ, ∑ k ∈ F,
      (((s k * |x k| ^ 2 : ℝ) : EReal) - concaveConj (fun r ↦ (ψ k r : EReal)) (s k))

/-- Unfolding formula for `irls2Surrogate`. -/
theorem irls2Surrogate_def (ψ : ℕ → ℝ → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (s : ℕ → ℝ) :
    irls2Surrogate ψ A y α x s = ((‖A x - y‖ ^ 2 : ℝ) : EReal) +
      (α : EReal) * ⨆ F : Finset ℕ, ∑ k ∈ F,
        (((s k * |x k| ^ 2 : ℝ) : EReal) - concaveConj (fun r ↦ (ψ k r : EReal)) (s k)) := rfl

/-- Majorization inequality at coordinate `k`:
`ψ k (|x k|²) ≤ s k * |x k|² - (ψ k)^⊕(s k)`. -/
theorem irls2_term_le_surrogate (ψ : ℕ → ℝ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (s : ℕ → ℝ) (k : ℕ) :
    (ψ k (|x k| ^ 2) : EReal) ≤
      ((s k * |x k| ^ 2 : ℝ) : EReal) - concaveConj (fun r ↦ (ψ k r : EReal)) (s k) := by
  simpa [mul_comm] using le_sub_concaveConj_coe (ψ k) (sq_nonneg (x k)) (s k)

/-- Equality at coordinate `k` when `s k ∈ superdiffReal (ψ k) (|x k|²)`. -/
theorem irls2_term_eq_surrogate_of_mem_superdiffReal {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    {x : lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℝ}
    (hs : ∀ k, s k ∈ superdiffReal (ψ k) (|x k| ^ 2)) (k : ℕ) :
    (ψ k (|x k| ^ 2) : EReal) =
      ((s k * |x k| ^ 2 : ℝ) : EReal) - concaveConj (fun r ↦ (ψ k r : EReal)) (s k) := by
  rw [concaveConj_coe_eq_of_mem_superdiffReal (hconc k) (hmono k) (sq_nonneg _) (hs k),
    ← EReal.coe_sub]
  congr 1
  ring

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ k ∈ s, f k : ℝ) : EReal) = ∑ k ∈ s, (f k : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coe_tsum_le_iSup_finset {f : ℕ → ℝ} {g : ℕ → EReal}
    (hf_sum : Summable f) (hfg : ∀ k, (f k : EReal) ≤ g k) :
    ((∑' k, f k : ℝ) : EReal) ≤ ⨆ F : Finset ℕ, ∑ k ∈ F, g k := by
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  by_contra! hlt
  have hr_lt : r < ∑' k, f k := EReal.coe_lt_coe_iff.1 hlt
  obtain ⟨F, hF⟩ := (hf_sum.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds hr_lt)).exists
  have hsum_le : ((∑ k ∈ Finset.range F, f k : ℝ) : EReal) ≤ ⨆ G : Finset ℕ, ∑ k ∈ G, g k := by
    calc
      ((∑ k ∈ Finset.range F, f k : ℝ) : EReal) = ∑ k ∈ Finset.range F, (f k : EReal) :=
        coe_finset_sum_ereal (Finset.range F) f
      _ ≤ ∑ k ∈ Finset.range F, g k := Finset.sum_le_sum fun k _ ↦ hfg k
      _ ≤ ⨆ G : Finset ℕ, ∑ k ∈ G, g k := le_iSup (fun G : Finset ℕ ↦ ∑ k ∈ G, g k) _
  exact not_lt_of_ge (hr.le.trans' hsum_le) (EReal.coe_lt_coe_iff.2 hF)

private lemma coe_tsum_eq_iSup_finset {f : ℕ → ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_sum : Summable f) :
    ((∑' k, f k : ℝ) : EReal) = ⨆ F : Finset ℕ, ∑ k ∈ F, (f k : EReal) := by
  refine le_antisymm (coe_tsum_le_iSup_finset hf_sum fun _ ↦ le_rfl) ?_
  refine iSup_le fun F ↦ ?_
  calc
    ∑ k ∈ F, (f k : EReal) = ((∑ k ∈ F, f k : ℝ) : EReal) := (coe_finset_sum_ereal F f).symm
    _ ≤ ((∑' k, f k : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (hf_sum.sum_le_tsum F fun k _ ↦ hf_nonneg k)

private lemma ereal_mul_le_mul_of_nonneg_left {a b c : EReal} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [EReal.top_mul_of_neg hb]; exact bot_le
    · simp only [mul_zero]
      rcases lt_trichotomy c 0 with hc | rfl | hc
      · exact absurd (hbc.trans_lt hc) (lt_irrefl 0)
      · simp
      · rw [EReal.top_mul_of_pos hc]; exact le_top
    · rw [EReal.top_mul_of_pos hb, EReal.top_mul_of_pos (hb.trans_le hbc)]
  lift a to ℝ using ⟨ha_top, ne_bot_of_gt ha_pos⟩
  have ha' : 0 < a := EReal.coe_pos.1 ha_pos
  induction b <;> induction c
  · simp [EReal.coe_mul_bot_of_pos ha']
  · simp [EReal.coe_mul_bot_of_pos ha']
  · simp [EReal.coe_mul_bot_of_pos ha']
  · simp at hbc
  · norm_cast at hbc ⊢; exact mul_le_mul_of_nonneg_left hbc ha'.le
  · simp [EReal.coe_mul_top_of_pos ha']
  · simp at hbc
  · simp at hbc
  · simp [EReal.coe_mul_top_of_pos ha']

/-- Global majorization inequality: `F(x) ≤ irls2Surrogate ψ A y α x s` whenever `α ≥ 0` and
`ψ k (|x k|²)` is summable. -/
theorem irls2Obj_le_irls2Surrogate {ψ : ℕ → ℝ → ℝ}
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 ≤ α)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : Summable fun k ↦ ψ k (|x k| ^ 2)) (s : ℕ → ℝ) :
    (irls2Obj ψ A y α x : EReal) ≤ irls2Surrogate ψ A y α x s := by
  rw [irls2Obj_def, irls2Surrogate_def, EReal.coe_add, EReal.coe_mul]
  refine add_le_add le_rfl (ereal_mul_le_mul_of_nonneg_left (EReal.coe_nonneg.2 hα) ?_)
  exact coe_tsum_le_iSup_finset hx (irls2_term_le_surrogate ψ x s)

/-- Exact attainment in `irls2Surrogate` when `s k ∈ ∂̂ ψ_k(|x k|²)` for all `k` and
`ψ k (|x k|²) ≥ 0`. -/
theorem irls2Obj_eq_irls2Surrogate_of_mem_superdiffReal {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : Summable fun k ↦ ψ k (|x k| ^ 2))
    {s : ℕ → ℝ} (hs : ∀ k, s k ∈ superdiffReal (ψ k) (|x k| ^ 2)) :
    (irls2Obj ψ A y α x : EReal) = irls2Surrogate ψ A y α x s := by
  rw [irls2Obj_def, irls2Surrogate_def, EReal.coe_add, EReal.coe_mul,
    coe_tsum_eq_iSup_finset (fun k ↦ hψ_nonneg k _ (sq_nonneg _)) hx]
  congr 2
  refine iSup_congr fun F ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact irls2_term_eq_surrogate_of_mem_superdiffReal hconc hmono hs k

/-- Surrogate infimum identity corresponding to `\label{quadr}`: when `s` ranges over
nonnegative weight sequences and every `ψ_k` has a supergradient at `|x_k|²`,
`F(x) = ⨅ s, irls2Surrogate ψ A y α x s` (over `s ≥ 0`). -/
theorem irls2Obj_eq_iInf_irls2Surrogate {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 ≤ α)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : Summable fun k ↦ ψ k (|x k| ^ 2))
    (hs_ex : ∀ k, ∃ sStar, sStar ∈ superdiffReal (ψ k) (|x k| ^ 2)) :
    (irls2Obj ψ A y α x : EReal) =
      ⨅ s : {s : ℕ → ℝ // ∀ k, 0 ≤ s k}, irls2Surrogate ψ A y α x s.1 := by
  choose s₀ hs₀ using hs_ex
  refine le_antisymm ?_ ?_
  · exact le_iInf fun s ↦ irls2Obj_le_irls2Surrogate A y hα hx s.1
  · refine iInf_le_of_le ⟨s₀, fun k ↦ (hs₀ k).1⟩ ?_
    exact (irls2Obj_eq_irls2Surrogate_of_mem_superdiffReal hconc hmono hψ_nonneg A y α hx hs₀).ge

end ObjectiveAndSurrogate

/-! ### Diagonal weights, Lax–Milgram well-posedness, and IRLS trajectory -/

section WellPosedness

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Continuous bilinear form `B(u, v) = ⟪A u, A v⟫ + α ⟪diag(s) u, v⟫` associated with
the quadratic subproblem `A*(A u - y) + α diag(s) u = 0`. -/
def irls2BilinForm (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (α : ℝ)
    (s : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Y)).bilinearComp A A +
    (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)).bilinearComp
      (α • lp.diagonalCLM (p := 2) s) (ContinuousLinearMap.id ℝ _)

/-- Evaluation of `irls2BilinForm`. -/
@[simp]
theorem irls2BilinForm_apply (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (α : ℝ)
    (s : lp (fun _ : ℕ ↦ ℝ) ∞) (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    irls2BilinForm A α s u v = ⟪A u, A v⟫_ℝ + α * ⟪lp.diagonalCLM (p := 2) s u, v⟫_ℝ := by
  simp [irls2BilinForm]

/-- Coercivity of `irls2BilinForm` when `α > 0` and `s` is uniformly bounded below by `c > 0`. -/
theorem isCoercive_irls2BilinForm (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    (s : lp (fun _ : ℕ ↦ ℝ) ∞) {c : ℝ} (hc : 0 < c) (hs : ∀ k, c ≤ s k) :
    IsCoercive (irls2BilinForm A α s) := by
  refine ⟨α * c, mul_pos hα hc, fun u ↦ ?_⟩
  rw [irls2BilinForm_apply]
  have hA : 0 ≤ ⟪A u, A u⟫_ℝ := real_inner_self_nonneg
  have hdiag : c * ‖u‖ ^ 2 ≤ ⟪lp.diagonalCLM (p := 2) s u, u⟫_ℝ := by
    rw [lp.inner_eq_tsum, l2_norm_sq_eq_tsum u, ← tsum_mul_left]
    have hsumm : Summable fun k ↦ ⟪(lp.diagonalCLM (p := 2) s u) k, u k⟫_ℝ :=
      lp.summable_inner (lp.diagonalCLM (p := 2) s u) u
    refine ((l2_summable_sq u).mul_left c).tsum_le_tsum (fun k ↦ ?_) hsumm
    simp only [lp.diagonalCLM_apply, RCLike.inner_apply, conj_trivial, sq_abs]
    nlinarith [hs k, sq_nonneg (u k)]
  nlinarith [show (α * c) * ‖u‖ * ‖u‖ = α * (c * ‖u‖ ^ 2) by ring]

variable [CompleteSpace Y]

/-- Well-posedness of the quadratic subproblem `A*(A x' - y) + α diag(s) x' = 0` via
Lax–Milgram when `α > 0` and `0 < c ≤ s k` for all `k`. -/
theorem existsUnique_irls2Next (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (s : lp (fun _ : ℕ ↦ ℝ) ∞) {c : ℝ} (hc : 0 < c) (hs : ∀ k, c ≤ s k) :
    ∃! u : lp (fun _ : ℕ ↦ ℝ) 2,
      A.adjoint (A u - y) + α • lp.diagonalCLM (p := 2) s u = 0 := by
  have hcoerc := isCoercive_irls2BilinForm A hα s hc hs
  let Φ := hcoerc.continuousLinearEquivOfBilin
  refine ⟨Φ.symm (A.adjoint y), ?_, fun u hu ↦ ?_⟩
  · refine ext_inner_right ℝ fun v ↦ ?_
    have h1 := hcoerc.continuousLinearEquivOfBilin_apply (Φ.symm (A.adjoint y)) v
    have h2 : Φ (Φ.symm (A.adjoint y)) = A.adjoint y := Φ.apply_symm_apply _
    rw [show hcoerc.continuousLinearEquivOfBilin (Φ.symm (A.adjoint y)) = A.adjoint y from h2,
      irls2BilinForm_apply, ContinuousLinearMap.adjoint_inner_left] at h1
    rw [inner_zero_left, inner_add_left, map_sub, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_left, starRingEnd_apply, star_trivial]
    linarith
  · rw [ContinuousLinearEquiv.eq_symm_apply]
    refine (hcoerc.unique_continuousLinearEquivOfBilin fun v ↦ ?_).symm
    rw [irls2BilinForm_apply]
    have hv := congrArg (fun z ↦ ⟪z, v⟫_ℝ) hu
    rw [inner_zero_left, inner_add_left, map_sub, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_left, starRingEnd_apply, star_trivial] at hv
    rw [ContinuousLinearMap.adjoint_inner_left]
    linarith

/-- The unique solution `x^{n+1} ∈ ℓ²` to `A*(A u - y) + α diag(s) u = 0` when `α > 0` and
`0 < c ≤ s k` for all `k`. -/
def irls2Next (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (s : lp (fun _ : ℕ ↦ ℝ) ∞) {c : ℝ} (hc : 0 < c)
    (hs : ∀ k, c ≤ s k) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (isCoercive_irls2BilinForm A hα s hc hs).continuousLinearEquivOfBilin.symm (A.adjoint y)

/-- Defining equation for `irls2Next`. -/
theorem irls2Next_spec (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (s : lp (fun _ : ℕ ↦ ℝ) ∞) {c : ℝ} (hc : 0 < c)
    (hs : ∀ k, c ≤ s k) :
    A.adjoint (A (irls2Next A y hα s hc hs) - y) +
      α • lp.diagonalCLM (p := 2) s (irls2Next A y hα s hc hs) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hcoerc := isCoercive_irls2BilinForm A hα s hc hs
  have h1 := hcoerc.continuousLinearEquivOfBilin_apply (irls2Next A y hα s hc hs) v
  have h2 : hcoerc.continuousLinearEquivOfBilin (irls2Next A y hα s hc hs) = A.adjoint y := by
    simp [irls2Next]
  rw [h2, irls2BilinForm_apply, ContinuousLinearMap.adjoint_inner_left] at h1
  rw [inner_zero_left, inner_add_left, map_sub, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_left, starRingEnd_apply, star_trivial]
  linarith

/-- Uniqueness characterization for `irls2Next`. -/
theorem irls2Next_eq (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (s : lp (fun _ : ℕ ↦ ℝ) ∞) {c : ℝ} (hc : 0 < c)
    (hs : ∀ k, c ≤ s k) {u : lp (fun _ : ℕ ↦ ℝ) 2}
    (hu : A.adjoint (A u - y) + α • lp.diagonalCLM (p := 2) s u = 0) :
    u = irls2Next A y hα s hc hs := by
  have hcoerc := isCoercive_irls2BilinForm A hα s hc hs
  rw [irls2Next, ContinuousLinearEquiv.eq_symm_apply]
  refine (hcoerc.unique_continuousLinearEquivOfBilin fun v ↦ ?_).symm
  rw [irls2BilinForm_apply, ContinuousLinearMap.adjoint_inner_left]
  have hv := congrArg (fun z ↦ ⟪z, v⟫_ℝ) hu
  rw [inner_zero_left, inner_add_left, map_sub, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_left, starRingEnd_apply, star_trivial] at hv
  linarith

end WellPosedness

/-! ### Iteration specification and descent inequality -/

section DescentLemma

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- One step of the iteratively reweighted quadratic algorithm relating `(x, s)` to `(x', s')`
via (1) `⟪A(x') - y, A v⟫ + α ∑' k, s k * x' k * v k = 0` for all `v ∈ ℓ²` (which reduces to
`A*(Ax' - y) + α diag(s) x' = 0` when `s ∈ ℓ^∞`), (2) `s k ∈ ∂̂ ψ_k(|x k|²)`, and
(3) `s' k ∈ ∂̂ ψ_k(|x' k|²)`, along with summability of the series occurring in the descent
proof. -/
structure IsIRLS2Step (ψ : ℕ → ℝ → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    (α : ℝ) (x x' : lp (fun _ : ℕ ↦ ℝ) 2) (s s' : ℕ → ℝ) : Prop where
  /-- Supergradient condition for `s` at `|x|²`. -/
  supergrad : ∀ k, s k ∈ superdiffReal (ψ k) (|x k| ^ 2)
  /-- Supergradient update for `s'` at `|x'|²`. -/
  supergrad_next : ∀ k, s' k ∈ superdiffReal (ψ k) (|x' k| ^ 2)
  /-- Weak optimality equation `⟪A x' - y, A v⟫ + α ∑' k, s k * x' k * v k = 0` for `v ∈ ℓ²`. -/
  opt : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2,
    (Summable fun k ↦ s k * x' k * v k) ∧
      ⟪A x' - y, A v⟫_ℝ + α * ∑' k, s k * x' k * v k = 0
  /-- Summability of `k ↦ ψ_k(|x k|²)`. -/
  summable_obj : Summable fun k ↦ ψ k (|x k| ^ 2)
  /-- Summability of `k ↦ ψ_k(|x' k|²)`. -/
  summable_obj_next : Summable fun k ↦ ψ k (|x' k| ^ 2)
  /-- Summability of `k ↦ s_k |x_k|²`. -/
  summable_weight : Summable fun k ↦ s k * |x k| ^ 2
  /-- Summability of `k ↦ s_k |x'_k|²`. -/
  summable_weight_next : Summable fun k ↦ s k * |x' k| ^ 2

/-- Weak optimality equation deduced from the bounded-operator equation
`A*(Ax' - y) + α diag(s) x' = 0` when `s ∈ ℓ^∞`. -/
theorem isIRLS2Step_opt_of_diagonalCLM [CompleteSpace Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ)
    {s : lp (fun _ : ℕ ↦ ℝ) ∞} {x' : lp (fun _ : ℕ ↦ ℝ) 2}
    (heq : A.adjoint (A x' - y) + α • lp.diagonalCLM (p := 2) s x' = 0)
    (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    (Summable fun k ↦ s k * x' k * v k) ∧
      ⟪A x' - y, A v⟫_ℝ + α * ∑' k, s k * x' k * v k = 0 := by
  have hsumm : Summable fun k ↦ s k * x' k * v k := by
    refine (lp.summable_inner (lp.diagonalCLM (p := 2) s x') v).congr fun k ↦ ?_
    simp [RCLike.inner_apply, mul_comm, mul_assoc]
  refine ⟨hsumm, ?_⟩
  have hv := congrArg (fun z ↦ ⟪z, v⟫_ℝ) heq
  rw [inner_zero_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_left, starRingEnd_apply, star_trivial] at hv
  have htsum : ⟪lp.diagonalCLM (p := 2) s x', v⟫_ℝ = ∑' k, s k * x' k * v k := by
    rw [lp.inner_eq_tsum]
    exact tsum_congr fun k ↦ by simp [RCLike.inner_apply, mul_comm, mul_assoc]
  rw [htsum] at hv
  exact hv

/-- Summability of `k ↦ s_k |x_k|²` when `s ∈ ℓ^∞` and `x ∈ ℓ²`. -/
theorem summable_linf_mul_sq (s : lp (fun _ : ℕ ↦ ℝ) ∞) (hs : ∀ k, 0 ≤ s k)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun k ↦ s k * |x k| ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hs k) (sq_nonneg _)) (fun k ↦ ?_)
    ((l2_summable_sq x).mul_left ‖s‖)
  have hle : s k ≤ ‖s‖ := by
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero s k
    rwa [Real.norm_eq_abs, abs_of_nonneg (hs k)] at this
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- **One-step descent inequality**: if `(x, s)` and `x'` satisfy
the quadratic optimality equation and `s_k ∈ ∂̂ψ_k(|x_k|²)`, then `s_k (x_k - x'_k)²` is
summable and `F(x') ≤ F(x) - ‖A(x' - x)‖² - α ∑' k, s_k (x_k - x'_k)²`. -/
theorem irls2_descent {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 ≤ α)
    {x x' : lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℝ}
    (hs_mem : ∀ k, s k ∈ superdiffReal (ψ k) (|x k| ^ 2))
    (hopt : ⟪A x' - y, A (x - x')⟫_ℝ + α * ∑' k, s k * x' k * (x k - x' k) = 0)
    (hsum_x : Summable fun k ↦ ψ k (|x k| ^ 2))
    (hsum_x' : Summable fun k ↦ ψ k (|x' k| ^ 2))
    (hsx : Summable fun k ↦ s k * |x k| ^ 2)
    (hsx' : Summable fun k ↦ s k * |x' k| ^ 2) :
    Summable (fun k ↦ s k * (x k - x' k) ^ 2) ∧
      irls2Obj ψ A y α x' ≤ irls2Obj ψ A y α x - ‖A (x' - x)‖ ^ 2 -
        α * ∑' k, s k * (x k - x' k) ^ 2 := by
  have hs_nonneg : ∀ k, 0 ≤ s k := fun k ↦ (hs_mem k).1
  have hsum_sq : Summable fun k ↦ s k * (x k - x' k) ^ 2 :=
    summable_mul_sub_sq_of_summable hs_nonneg hsx hsx'
  have hsum_cross : Summable fun k ↦ s k * x' k * (x k - x' k) :=
    summable_mul_abs_mul_of_summable hs_nonneg hsx hsx'
  refine ⟨hsum_sq, ?_⟩
  -- Polarization identity: `‖Ax - y‖² - ‖Ax' - y‖² = ‖Ax' - Ax‖² + 2 ⟪Ax' - y, A(x - x')⟫`
  have hdata : ‖A x - y‖ ^ 2 - ‖A x' - y‖ ^ 2 =
      ‖A (x' - x)‖ ^ 2 + 2 * ⟪A x' - y, A (x - x')⟫_ℝ := by
    have hnorm : ‖A (x - x')‖ ^ 2 = ‖A (x' - x)‖ ^ 2 := by
      rw [map_sub, map_sub, norm_sub_rev]
    have hpol := hilbert_norm_sq_sub (A x - y) (A x' - y)
    have hsub : (A x - y) - (A x' - y) = A (x - x') := by
      rw [map_sub]
      abel
    rw [hsub, real_inner_comm, hnorm] at hpol
    exact hpol
  have hinner : 2 * ⟪A x' - y, A (x - x')⟫_ℝ =
      -(2 * α) * ∑' k, s k * x' k * (x k - x' k) := by linarith
  -- Pointwise superdifferential bound for `ψ_k(|x_k|²) - ψ_k(|x'_k|²)` via `concaveConj`
  have hpsi_bound : ∀ k,
      s k * |x k| ^ 2 - s k * |x' k| ^ 2 ≤ ψ k (|x k| ^ 2) - ψ k (|x' k| ^ 2) := by
    intro k
    have hle_e := irls2_term_le_surrogate ψ x' s k
    have heq_e := concaveConj_coe_eq_of_mem_superdiffReal (hconc k) (hmono k)
      (sq_nonneg |x k|) (hs_mem k)
    rw [heq_e, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_e
    linarith
  have htsum_term : ∀ k,
      s k * (x k - x' k) ^ 2 ≤
        (ψ k (|x k| ^ 2) - ψ k (|x' k| ^ 2)) - 2 * (s k * x' k * (x k - x' k)) := by
    intro k
    have h1 := hpsi_bound k
    have h2 : s k * (x k - x' k) ^ 2 =
        (s k * |x k| ^ 2 - s k * |x' k| ^ 2) - 2 * (s k * x' k * (x k - x' k)) := by
      have hsq := congrArg (s k * ·) (real_sq_sub_sub_two_mul (x k) (x' k))
      linarith
    linarith
  have hsum_rhs : Summable fun k ↦
      (ψ k (|x k| ^ 2) - ψ k (|x' k| ^ 2)) - 2 * (s k * x' k * (x k - x' k)) :=
    (hsum_x.sub hsum_x').sub (hsum_cross.mul_left 2)
  have htsum_le := hsum_sq.tsum_le_tsum htsum_term hsum_rhs
  rw [(hsum_x.sub hsum_x').tsum_sub (hsum_cross.mul_left 2), hsum_x.tsum_sub hsum_x',
    tsum_mul_left] at htsum_le
  have hmul := mul_le_mul_of_nonneg_left htsum_le hα
  rw [irls2Obj_def, irls2Obj_def]
  nlinarith

/-- Full-trajectory bundle for the iteratively reweighted quadratic iteration. -/
structure IsIRLS2Traj (ψ : ℕ → ℝ → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    (α : ℝ) (x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (s : ℕ → ℕ → ℝ) : Prop where
  /-- Every transition `(x n, s n) ↦ (x (n + 1), s (n + 1))` is a valid IRLS step. -/
  step : ∀ n, IsIRLS2Step ψ A y α (x n) (x (n + 1)) (s n) (s (n + 1))

/-- One-step descent inequality specialized to an `IsIRLS2Traj` trajectory. -/
theorem IsIRLS2Traj.descent {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) (n : ℕ) :
    Summable (fun k ↦ s n k * (x n k - x (n + 1) k) ^ 2) ∧
      irls2Obj ψ A y α (x (n + 1)) ≤ irls2Obj ψ A y α (x n) - ‖A (x (n + 1) - x n)‖ ^ 2 -
        α * ∑' k, s n k * (x n k - x (n + 1) k) ^ 2 := by
  have hn := htraj.step n
  have hopt := (hn.opt (x n - x (n + 1))).2
  have hopt' : ⟪A (x (n + 1)) - y, A (x n - x (n + 1))⟫_ℝ +
      α * ∑' k, s n k * x (n + 1) k * (x n k - x (n + 1) k) = 0 := by
    simpa [lp.coeFn_sub, Pi.sub_apply] using hopt
  exact irls2_descent hconc hmono A y hα hn.supergrad hopt' hn.summable_obj
    hn.summable_obj_next hn.summable_weight hn.summable_weight_next

/-- Antitonicity of `n ↦ F(x^n)` along an IRLS trajectory. -/
theorem IsIRLS2Traj.antitone_obj {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) :
    Antitone fun n ↦ irls2Obj ψ A y α (x n) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdesc := (htraj.descent hconc hmono hα n).2
  have h1 : 0 ≤ ‖A (x (n + 1) - x n)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ α * ∑' k, s n k * (x n k - x (n + 1) k) ^ 2 :=
    mul_nonneg hα (tsum_nonneg fun k ↦
      mul_nonneg ((htraj.step n).supergrad k).1 (sq_nonneg _))
  linarith

end DescentLemma

/-! ### Convergence of objective values and summability of increments -/

section ConvergenceLemma

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Partial-sum telescoping descent inequality along an `IsIRLS2Traj` trajectory:
`F(x^{m}) ≤ F(x^0) - ∑ n < m, ‖A(x^{n+1} - x^n)‖² - α ∑ n < m, ∑' k, s_k^n (x_k^n - x_k^{n+1})²`. -/
theorem irls2_partial_sum_bound {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) (m : ℕ) :
    irls2Obj ψ A y α (x m) ≤ irls2Obj ψ A y α (x 0) -
      ∑ n ∈ Finset.range m, ‖A (x (n + 1) - x n)‖ ^ 2 -
      α * ∑ n ∈ Finset.range m, ∑' k, s n k * (x n k - x (n + 1) k) ^ 2 := by
  have hstep : ∀ n,
      ‖A (x (n + 1) - x n)‖ ^ 2 + α * ∑' k, s n k * (x n k - x (n + 1) k) ^ 2 ≤
        irls2Obj ψ A y α (x n) - irls2Obj ψ A y α (x (n + 1)) := by
    intro n
    linarith [(htraj.descent hconc hmono hα n).2]
  have hsum := Finset.sum_le_sum (s := Finset.range m) fun n _ ↦ hstep n
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun n ↦ irls2Obj ψ A y α (x n)) m] at hsum
  linarith

/-- Convergence of `(F(x^n))` to a finite limit `L ≥ 0`. -/
theorem irls2_tendsto_obj {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n ↦ irls2Obj ψ A y α (x n)) atTop (𝓝 L) := by
  have hanti := htraj.antitone_obj hconc hmono hα
  have hbdd : BddBelow (range fun n ↦ irls2Obj ψ A y α (x n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact irls2Obj_nonneg hψ_nonneg A y hα (x n)⟩
  refine ⟨⨅ n, irls2Obj ψ A y α (x n), le_ciInf fun n ↦
    irls2Obj_nonneg hψ_nonneg A y hα (x n), tendsto_atTop_ciInf hanti hbdd⟩

/-- Summability of `n ↦ ‖A(x^{n+1} - x^n)‖²` with total sum bounded by `F(x^0)`. -/
theorem irls2_summable_norm_A_diff_sq {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) :
    Summable (fun n ↦ ‖A (x (n + 1) - x n)‖ ^ 2) ∧
      ∑' n, ‖A (x (n + 1) - x n)‖ ^ 2 ≤ irls2Obj ψ A y α (x 0) := by
  have hpart : ∀ m, ∑ n ∈ Finset.range m, ‖A (x (n + 1) - x n)‖ ^ 2 ≤ irls2Obj ψ A y α (x 0) := by
    intro m
    have hpb := irls2_partial_sum_bound hconc hmono hα htraj m
    have hF : 0 ≤ irls2Obj ψ A y α (x m) := irls2Obj_nonneg hψ_nonneg A y hα (x m)
    have hW : 0 ≤ α * ∑ n ∈ Finset.range m, ∑' k, s n k * (x n k - x (n + 1) k) ^ 2 :=
      mul_nonneg hα (Finset.sum_nonneg fun n _ ↦ tsum_nonneg fun k ↦
        mul_nonneg ((htraj.step n).supergrad k).1 (sq_nonneg _))
    linarith
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart⟩

/-- Summability of `n ↦ ∑' k, s_k^n (x_k^{n+1} - x_k^n)²` with total sum bounded by
`F(x^0) / α` for `α > 0`. -/
theorem irls2_summable_weighted_diff_sq {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 < α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) :
    Summable (fun n ↦ ∑' k, s n k * (x (n + 1) k - x n k) ^ 2) ∧
      ∑' n, ∑' k, s n k * (x (n + 1) k - x n k) ^ 2 ≤ irls2Obj ψ A y α (x 0) / α := by
  have hnonneg : ∀ n, 0 ≤ ∑' k, s n k * (x (n + 1) k - x n k) ^ 2 := fun n ↦
    tsum_nonneg fun k ↦ mul_nonneg ((htraj.step n).supergrad k).1 (sq_nonneg _)
  have hpart : ∀ m,
      ∑ n ∈ Finset.range m, ∑' k, s n k * (x (n + 1) k - x n k) ^ 2 ≤
        irls2Obj ψ A y α (x 0) / α := by
    intro m
    have hpb := irls2_partial_sum_bound hconc hmono hα.le htraj m
    have hF : 0 ≤ irls2Obj ψ A y α (x m) := irls2Obj_nonneg hψ_nonneg A y hα.le (x m)
    have hA : 0 ≤ ∑ n ∈ Finset.range m, ‖A (x (n + 1) - x n)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrev : (∑ n ∈ Finset.range m, ∑' k, s n k * (x (n + 1) k - x n k) ^ 2) =
        ∑ n ∈ Finset.range m, ∑' k, s n k * (x n k - x (n + 1) k) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ tsum_congr fun k ↦ ?_
      rw [sub_sq_comm]
    rw [hrev]
    exact (le_div_iff₀' hα).2 (by linarith)
  exact ⟨summable_of_sum_range_le hnonneg hpart, Real.tsum_le_of_sum_range_le hnonneg hpart⟩

/-- Vanishing of data-space increments: `‖A (x^{n+1} - x^n)‖ → 0` as `n → ∞`. -/
theorem irls2_tendsto_norm_A_diff {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) :
    Tendsto (fun n ↦ ‖A (x (n + 1) - x n)‖) atTop (𝓝 0) := by
  have hsq := (irls2_summable_norm_A_diff_sq hconc hmono hψ_nonneg hα htraj).1.tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Vanishing of weighted quadratic increments: `∑' k, s_k^n (x_k^{n+1} - x_k^n)² → 0` as
`n → ∞`. -/
theorem irls2_tendsto_weighted_diff_sq {ψ : ℕ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) (hmono : ∀ k, MonotoneOn (ψ k) (Ici 0))
    (hψ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ ψ k t)
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 < α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {s : ℕ → ℕ → ℝ}
    (htraj : IsIRLS2Traj ψ A y α x s) :
    Tendsto (fun n ↦ ∑' k, s n k * (x (n + 1) k - x n k) ^ 2) atTop (𝓝 0) :=
  (irls2_summable_weighted_diff_sq hconc hmono hψ_nonneg hα htraj).1.tendsto_atTop_zero

end ConvergenceLemma

/-! ### Non-degenerate infinite-dimensional witness -/

section Witness

private def witnessPsi (_k : ℕ) (t : ℝ) : ℝ := Real.sqrt (t + 1) - 1

private lemma witnessPsi_zero (k : ℕ) : witnessPsi k 0 = 0 := by
  simp [witnessPsi]

private lemma witnessPsi_concaveOn (k : ℕ) : ConcaveOn ℝ (Ici 0) (witnessPsi k) := by
  have hsqrt : ConcaveOn ℝ (Ici (-1 : ℝ)) (fun t : ℝ ↦ Real.sqrt (t + 1)) := by
    refine ⟨convex_Ici (-1), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmem_x : x + 1 ∈ Ici (0 : ℝ) := by
      have : -1 ≤ x := mem_Ici.1 hx
      exact mem_Ici.2 (by linarith)
    have hmem_y : y + 1 ∈ Ici (0 : ℝ) := by
      have : -1 ≤ y := mem_Ici.1 hy
      exact mem_Ici.2 (by linarith)
    have hconc := Real.strictConcaveOn_sqrt.concaveOn.2 hmem_x hmem_y ha hb hab
    have heq : (a * x + b * y) + 1 = a * (x + 1) + b * (y + 1) := by
      calc (a * x + b * y) + 1 = (a * x + b * y) + (a + b) := by rw [hab]
        _ = a * (x + 1) + b * (y + 1) := by ring
    simpa [smul_eq_mul, heq] using hconc
  have hsub : ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ Real.sqrt (t + 1)) :=
    hsqrt.subset (Ici_subset_Ici.2 (by norm_num : (-1 : ℝ) ≤ 0)) (convex_Ici 0)
  exact hsub.add (concaveOn_const (-1 : ℝ) (convex_Ici 0))

private lemma witnessPsi_monotoneOn (k : ℕ) : MonotoneOn (witnessPsi k) (Ici 0) := by
  intro a _ b _ hab
  exact sub_le_sub_right (Real.sqrt_le_sqrt (by linarith)) 1

private lemma witnessPsi_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ witnessPsi k t :=
  witnessPsi_zero k ▸ witnessPsi_monotoneOn k le_rfl ht ht

private lemma witnessPsi_deriv_mem_superdiffReal (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 / (2 * Real.sqrt (t + 1))) ∈ superdiffReal (witnessPsi k) t := by
  have hpos : 0 < t + 1 := by linarith
  have hd : HasDerivAt (witnessPsi k) (1 / (2 * Real.sqrt (t + 1))) t := by
    have hadd : HasDerivAt (fun r : ℝ ↦ r + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hsqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r + 1))
        (1 / (2 * Real.sqrt (t + 1))) t := by
      simpa using hadd.sqrt hpos.ne'
    exact hsqrt.sub_const 1
  exact mem_superdiffReal_of_hasDerivAt (witnessPsi_concaveOn k) (witnessPsi_monotoneOn k) ht hd

private lemma witnessPsi_sq_le_half_sq (k : ℕ) (r : ℝ) :
    witnessPsi k (|r| ^ 2) ≤ (1 / 2) * |r| ^ 2 := by
  have hm := (witnessPsi_deriv_mem_superdiffReal k le_rfl).2 (|r| ^ 2) (sq_nonneg _)
  simpa [witnessPsi_zero] using hm

private noncomputable def witnessWeightLinf (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun k ↦ 1 / (2 * Real.sqrt (|x k| ^ 2 + 1)), memℓp_infty ⟨1 / 2, by
    rintro _ ⟨k, rfl⟩
    have hge1 : 1 ≤ Real.sqrt (|x k| ^ 2 + 1) := by
      have h1 : (1 : ℝ) ≤ |x k| ^ 2 + 1 := by linarith [sq_nonneg |x k|]
      simpa using Real.sqrt_le_sqrt h1
    have hpos : 0 < 1 / (2 * Real.sqrt (|x k| ^ 2 + 1)) := by positivity
    change ‖1 / (2 * Real.sqrt (|x k| ^ 2 + 1))‖ ≤ 1 / 2
    rw [Real.norm_eq_abs, abs_of_pos hpos, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith⟩⟩

private lemma witnessWeightLinf_bounds (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    1 / (2 * Real.sqrt (‖x‖ ^ 2 + 1)) ≤ witnessWeightLinf x k ∧
      witnessWeightLinf x k ≤ 1 / 2 := by
  have hxk : |x k| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x k
  have hsq : |x k| ^ 2 + 1 ≤ ‖x‖ ^ 2 + 1 := by
    nlinarith [abs_nonneg (x k), norm_nonneg x]
  have hsqrt_le : Real.sqrt (|x k| ^ 2 + 1) ≤ Real.sqrt (‖x‖ ^ 2 + 1) :=
    Real.sqrt_le_sqrt hsq
  have hge1 : 1 ≤ Real.sqrt (|x k| ^ 2 + 1) := by
    have h1 : (1 : ℝ) ≤ |x k| ^ 2 + 1 := by linarith [sq_nonneg |x k|]
    simpa using Real.sqrt_le_sqrt h1
  refine ⟨?_, ?_⟩
  · change 1 / (2 * Real.sqrt (‖x‖ ^ 2 + 1)) ≤ 1 / (2 * Real.sqrt (|x k| ^ 2 + 1))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · change 1 / (2 * Real.sqrt (|x k| ^ 2 + 1)) ≤ 1 / 2
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Constructive non-degenerate infinite-dimensional witness for Section 4:
`Y = ℓ²(ℕ, ℝ)`, `A = diag(1 / (k + 1)) : ℓ² →L[ℝ] ℓ²`, `y k = 1 / (k + 1)`, `α = 1`, and
`ψ_k(t) = √(t + 1) - 1` (concave, nondecreasing on `[0, ∞)` with `ψ_k(0) = 0`), generating an
explicit Lax–Milgram trajectory `(x^n, s^n)` via `irls2Next` satisfying `IsIRLS2Traj` and all
conclusions of Lemma 4.1 (`irls2_descent`) and Lemma 4.2 `(i)`–`(v)`. -/
theorem irls2_hilbert_witness :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (y : lp (fun _ : ℕ ↦ ℝ) 2) (ψ : ℕ → ℝ → ℝ) (α : ℝ)
      (x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (s : ℕ → ℕ → ℝ),
      A ≠ 0 ∧ y ≠ 0 ∧ 0 < α ∧
      (∀ k, ConcaveOn ℝ (Ici 0) (ψ k)) ∧ (∀ k, MonotoneOn (ψ k) (Ici 0)) ∧
      (∀ k, ψ k 0 = 0) ∧
      IsIRLS2Traj ψ A y α x s ∧
      (∀ n, irls2Obj ψ A y α (x (n + 1)) ≤ irls2Obj ψ A y α (x n) -
        ‖A (x (n + 1) - x n)‖ ^ 2 - α * ∑' k, s n k * (x n k - x (n + 1) k) ^ 2) ∧
      (∃ L, 0 ≤ L ∧ Tendsto (fun n ↦ irls2Obj ψ A y α (x n)) atTop (𝓝 L)) ∧
      Summable (fun n ↦ ‖A (x (n + 1) - x n)‖ ^ 2) ∧
      ∑' n, ‖A (x (n + 1) - x n)‖ ^ 2 ≤ irls2Obj ψ A y α (x 0) ∧
      Summable (fun n ↦ ∑' k, s n k * (x (n + 1) k - x n k) ^ 2) ∧
      ∑' n, ∑' k, s n k * (x (n + 1) k - x n k) ^ 2 ≤ irls2Obj ψ A y α (x 0) / α ∧
      Tendsto (fun n ↦ ‖A (x (n + 1) - x n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑' k, s n k * (x (n + 1) k - x n k) ^ 2) atTop (𝓝 0) := by
  let d : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun k ↦ 1 / ((k : ℝ) + 1), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    change ‖1 / ((k : ℝ) + 1)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact div_le_one_of_le₀ hk (by positivity)⟩⟩
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) d
  have hy_mem : Memℓp (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
      have h2 := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
      simpa using (summable_nat_add_iff 1).2 h2
    refine hsum.congr fun k ↦ ?_
    simp [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ 1 / ((k : ℝ) + 1), hy_mem⟩
  have hA_ne : A ≠ 0 := by
    intro h0
    have heval := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0)
      (DFunLike.congr_fun h0 (lp.single 2 0 (1 : ℝ)))
    simp [A, d, lp.single_apply] at heval
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) hy0
    simp [y] at h0
  let stepFn : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦
    irls2Next A y zero_lt_one (witnessWeightLinf u)
      (by positivity : 0 < 1 / (2 * Real.sqrt (‖u‖ ^ 2 + 1)))
      fun k ↦ (witnessWeightLinf_bounds u k).1
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := Nat.rec y fun _ prev ↦ stepFn prev
  let s : ℕ → ℕ → ℝ := fun n k ↦ witnessWeightLinf (x n) k
  have hx_next : ∀ n, x (n + 1) = stepFn (x n) := fun _ ↦ rfl
  have htraj : IsIRLS2Traj witnessPsi A y 1 x s := by
    refine ⟨fun n ↦ ?_⟩
    have hspec := irls2Next_spec A y zero_lt_one (witnessWeightLinf (x n))
      (by positivity : 0 < 1 / (2 * Real.sqrt (‖x n‖ ^ 2 + 1)))
      fun k ↦ (witnessWeightLinf_bounds (x n) k).1
    have hsum_obj (u : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k ↦ witnessPsi k (|u k| ^ 2) :=
      Summable.of_nonneg_of_le (fun k ↦ witnessPsi_nonneg k (sq_nonneg _))
        (fun k ↦ witnessPsi_sq_le_half_sq k (u k)) ((l2_summable_sq u).mul_left (1 / 2))
    refine ⟨fun k ↦ witnessPsi_deriv_mem_superdiffReal k (sq_nonneg _),
      fun k ↦ witnessPsi_deriv_mem_superdiffReal k (sq_nonneg _),
      fun v ↦ isIRLS2Step_opt_of_diagonalCLM A y 1 (hx_next n ▸ hspec) v,
      hsum_obj (x n), hsum_obj (x (n + 1)),
      summable_linf_mul_sq (witnessWeightLinf (x n))
        (fun k ↦ (witnessPsi_deriv_mem_superdiffReal k (sq_nonneg _)).1) (x n),
      summable_linf_mul_sq (witnessWeightLinf (x n))
        (fun k ↦ (witnessPsi_deriv_mem_superdiffReal k (sq_nonneg _)).1) (x (n + 1))⟩
  have hnonneg : ∀ k t, 0 ≤ t → 0 ≤ witnessPsi k t := fun k _ ht ↦ witnessPsi_nonneg k ht
  obtain ⟨hsum_A, htsum_A⟩ :=
    irls2_summable_norm_A_diff_sq witnessPsi_concaveOn witnessPsi_monotoneOn hnonneg
      zero_le_one htraj
  obtain ⟨hsum_w, htsum_w⟩ :=
    irls2_summable_weighted_diff_sq witnessPsi_concaveOn witnessPsi_monotoneOn hnonneg
      zero_lt_one htraj
  exact ⟨A, y, witnessPsi, 1, x, s, hA_ne, hy_ne, zero_lt_one, witnessPsi_concaveOn,
    witnessPsi_monotoneOn, witnessPsi_zero, htraj,
    fun n ↦ (htraj.descent witnessPsi_concaveOn witnessPsi_monotoneOn zero_le_one n).2,
    irls2_tendsto_obj witnessPsi_concaveOn witnessPsi_monotoneOn hnonneg zero_le_one htraj,
    hsum_A, htsum_A, hsum_w, htsum_w,
    irls2_tendsto_norm_A_diff witnessPsi_concaveOn witnessPsi_monotoneOn hnonneg zero_le_one htraj,
    irls2_tendsto_weighted_diff_sq witnessPsi_concaveOn witnessPsi_monotoneOn hnonneg
      zero_lt_one htraj⟩

end Witness

end Papers.arxiv_2111_06281
