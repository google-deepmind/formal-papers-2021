module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2107_06040.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Condition (D3) and Correlation Matrix Models

Formalization of Condition (D3) (`ArkivCCT.tex:195–197`) and its verification for AR(1) and
polynomial-decay correlation models (`ArkivCCT.tex:255–260`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.06040».lagSupCorr`,
  `Papers.«arxiv-2107.06040».SatisfiesCondD3`,
  `Papers.«arxiv-2107.06040».satisfiesCondD3_ar1CorrelationMatrix`,
  `Papers.«arxiv-2107.06040».satisfiesCondD3_polyDecayCorrelationMatrix`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`):
  - Section 2.3, Condition (D3) (`ArkivCCT.tex:195–197`): `lagSupCorr`, `SatisfiesCondD3`.
  - Section 3.2, Models 1 & 2 (`ArkivCCT.tex:255–260`): `satisfiesCondD3_ar1CorrelationMatrix`,
    `satisfiesCondD3_polyDecayCorrelationMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter Real Set Asymptotics
open scoped Topology Matrix


/-! ### 1. Condition (D3) (`ArkivCCT.tex:195–197`) and Correlation Models -/

/-- Supremum of `|R i j|` over index pairs `(i, j)` in `Fin m` with lag `|i - j| ≥ k`. -/
def lagSupCorr {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|}

/-- Definitional unfolding of `lagSupCorr`. -/
theorem lagSupCorr_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    lagSupCorr R k =
      sSup {x : ℝ | ∃ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|} := by
  rw [lagSupCorr]

/-- Pointwise evaluation of `lagSupCorr`. -/
@[simp, grind =]
theorem lagSupCorr_apply {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    lagSupCorr R k =
      sSup {x : ℝ | ∃ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|} := by
  rw [lagSupCorr]

private lemma bddAbove_lagSupCorr_set {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    BddAbove {x : ℝ | ∃ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|} := by
  refine ((Set.finite_range fun p : Fin m × Fin m ↦ |R p.1 p.2|).subset ?_).bddAbove
  rintro x ⟨i, j, _, rfl⟩
  exact ⟨(i, j), rfl⟩

/-- `lagSupCorr R k` is always nonnegative. -/
theorem lagSupCorr_nonneg {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    0 ≤ lagSupCorr R k := by
  rw [lagSupCorr_def]
  set S := {x : ℝ | ∃ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|}
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · simp [hS]
  · obtain ⟨i, j, _, rfl⟩ := hx₀
    exact (abs_nonneg _).trans (le_csSup (bddAbove_lagSupCorr_set R k) ⟨i, j, ‹_›, rfl⟩)

/-- Every entry `|R i j|` at lag `|i - j| ≥ k` is bounded by `lagSupCorr R k`. -/
theorem abs_entry_le_lagSupCorr {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) {k : ℕ}
    {i j : Fin m} (hk : k ≤ ((i : ℤ) - (j : ℤ)).natAbs) :
    |R i j| ≤ lagSupCorr R k := by
  rw [lagSupCorr_def]
  exact le_csSup (bddAbove_lagSupCorr_set R k) ⟨i, j, hk, rfl⟩

/-- Upper bound on `lagSupCorr R k` from a uniform nonnegative bound on lag-`≥ k` entries. -/
theorem lagSupCorr_le {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs → |R i j| ≤ M) :
    lagSupCorr R k ≤ M := by
  rw [lagSupCorr_def]
  set S := {x : ℝ | ∃ i j : Fin m, k ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|}
  rcases S.eq_empty_or_nonempty with hS | hne
  · simp [hS, hM]
  · refine csSup_le hne ?_
    rintro x ⟨i, j, hk, rfl⟩
    exact h i j hk

/-- Condition (D3) (`ArkivCCT.tex:196`) for a sequence of correlation matrices `R n`:
uniform off-diagonal correlation bound `ϱ₁ < 1` together with logarithmic decay
`ϱ_k (log k)^{2 + s} → 0` for some `s > 0` as `k → ∞`. -/
def SatisfiesCondD3 (m : ℕ → ℕ) (R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop :=
  (∃ ρ₁ < 1, ∀ n, ∀ i j : Fin (m n), i ≠ j → |R n i j| ≤ ρ₁) ∧
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun k : ℕ ↦
      (sSup (Set.range fun n ↦ lagSupCorr (R n) k)) * (Real.log k) ^ (2 + s)) atTop (𝓝 0)

/-- Definitional unfolding of `SatisfiesCondD3`. -/
theorem satisfiesCondD3_def (m : ℕ → ℕ) (R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    SatisfiesCondD3 m R ↔
      (∃ ρ₁ < 1, ∀ n, ∀ i j : Fin (m n), i ≠ j → |R n i j| ≤ ρ₁) ∧
        ∃ s : ℝ, 0 < s ∧ Tendsto (fun k : ℕ ↦
          (sSup (Set.range fun n ↦ lagSupCorr (R n) k)) * (Real.log k) ^ (2 + s))
          atTop (𝓝 0) := by
  rw [SatisfiesCondD3]

/-- `simp`-normal equivalence characterization of `SatisfiesCondD3`. -/
@[simp, grind =]
theorem satisfiesCondD3_iff (m : ℕ → ℕ) (R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    SatisfiesCondD3 m R ↔
      (∃ ρ₁ < 1, ∀ n, ∀ i j : Fin (m n), i ≠ j → |R n i j| ≤ ρ₁) ∧
        ∃ s : ℝ, 0 < s ∧ Tendsto (fun k : ℕ ↦
          (sSup (Set.range fun n ↦ lagSupCorr (R n) k)) * (Real.log k) ^ (2 + s))
          atTop (𝓝 0) := by
  rw [SatisfiesCondD3]

private lemma natAbs_sub_pos_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    1 ≤ ((i : ℤ) - (j : ℤ)).natAbs := by
  have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by
    intro h0
    apply hij
    ext
    omega
  exact Int.natAbs_pos.mpr hne

private lemma tendsto_rpow_neg_mul_log_cube {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-a) * (Real.log k) ^ 3) atTop (𝓝 0) := by
  have hev : ∀ᶠ k : ℕ in atTop,
      0 ≤ (k : ℝ) ^ (-a) * (Real.log k) ^ 3 ∧
        (k : ℝ) ^ (-a) * (Real.log k) ^ 3 ≤ (6 / a) ^ 3 * (k : ℝ) ^ (-a / 2) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hrpow_nn : 0 ≤ (k : ℝ) ^ (-a) := Real.rpow_nonneg hk_pos.le _
    refine ⟨mul_nonneg hrpow_nn (pow_nonneg hlog_nn 3), ?_⟩
    have hlog_le : Real.log k ≤ (6 / a) * (k : ℝ) ^ (a / 6) := by
      have ha6 : 0 < a / 6 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (a / 6))
      rw [Real.log_rpow hk_pos] at h1
      calc Real.log k ≤ (k : ℝ) ^ (a / 6) / (a / 6) := (le_div_iff₀' ha6).mpr (by linarith)
        _ = (6 / a) * (k : ℝ) ^ (a / 6) := by field_simp [ha.ne']
    have hcube : (Real.log k) ^ 3 ≤ ((6 / a) * (k : ℝ) ^ (a / 6)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have hrpow_cube : ((k : ℝ) ^ (a / 6)) ^ 3 = (k : ℝ) ^ (a / 2) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (a / 6)) 3, ← Real.rpow_mul hk_pos.le]; congr 1; ring
    calc (k : ℝ) ^ (-a) * (Real.log k) ^ 3
        ≤ (k : ℝ) ^ (-a) * ((6 / a) * (k : ℝ) ^ (a / 6)) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube hrpow_nn
      _ = (6 / a) ^ 3 * ((k : ℝ) ^ (-a) * (k : ℝ) ^ (a / 2)) := by rw [← hrpow_cube]; ring
      _ = (6 / a) ^ 3 * (k : ℝ) ^ (-a / 2) := by
          rw [← Real.rpow_add hk_pos]; congr 2; ring
  have hlim : Tendsto (fun k : ℕ ↦ (6 / a) ^ 3 * (k : ℝ) ^ (-a / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (6 / a) ^ 3 * x ^ (-a / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using
        (tendsto_rpow_neg_atTop (by positivity : 0 < a / 2)).const_mul ((6 / a) ^ 3)
    exact h1.comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma tendsto_condD3_of_lag_bound {m : ℕ → ℕ}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {b : ℕ → ℝ}
    (hlag : ∀ n k, 1 ≤ k → lagSupCorr (R n) k ≤ b k)
    (hlim : Tendsto (fun k : ℕ ↦ b k * (Real.log k) ^ 3) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦
      (sSup (Set.range fun n ↦ lagSupCorr (R n) k)) * (Real.log k) ^ ((2 : ℝ) + 1))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  · have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hsup_nn : 0 ≤ sSup (Set.range fun n ↦ lagSupCorr (R n) k) :=
      Real.sSup_nonneg (by rintro _ ⟨n, rfl⟩; exact lagSupCorr_nonneg _ _)
    exact mul_nonneg hsup_nn (Real.rpow_nonneg hlog_nn _)
  · have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hsup_le : sSup (Set.range fun n ↦ lagSupCorr (R n) k) ≤ b k :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hlag n k hk)
    have hrpow_eq : (Real.log k) ^ ((2 : ℝ) + 1) = (Real.log k) ^ 3 := by
      rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow_eq]
    exact mul_le_mul_of_nonneg_right hsup_le (pow_nonneg hlog_nn 3)

private lemma ar1CorrelationMatrix_apply (m : ℕ) (ρ : ℝ) (i j : Fin m) :
    ar1CorrelationMatrix m ρ i j = ρ ^ ((i : ℤ) - (j : ℤ)).natAbs := rfl

private lemma polyDecayCorrelationMatrix_apply (m : ℕ) (a : ℝ) (i j : Fin m) :
    polyDecayCorrelationMatrix m a i j =
      if i = j then 1 else 1 / (1 + (((i : ℤ) - (j : ℤ)).natAbs : ℝ) ^ a) := rfl

/-- Section 3.2, Model 1 (`ArkivCCT.tex:255`): the AR(1) correlation matrix `R_{ij} = ρ^{|i - j|}`
with `|ρ| < 1` satisfies Condition (D3). -/
theorem satisfiesCondD3_ar1CorrelationMatrix {ρ : ℝ} (hρ : |ρ| < 1) (m : ℕ → ℕ) :
    SatisfiesCondD3 m (fun n ↦ ar1CorrelationMatrix (m n) ρ) := by
  refine ⟨⟨|ρ|, hρ, fun n i j hij ↦ ?_⟩, (1 : ℝ), by norm_num, ?_⟩
  · dsimp only
    rw [ar1CorrelationMatrix_apply, abs_pow]
    calc |ρ| ^ ((i : ℤ) - (j : ℤ)).natAbs ≤ |ρ| ^ 1 :=
          pow_le_pow_of_le_one (abs_nonneg ρ) hρ.le (natAbs_sub_pos_of_ne hij)
      _ = |ρ| := pow_one _
  · refine tendsto_condD3_of_lag_bound
      (fun n k _ ↦ lagSupCorr_le _ (pow_nonneg (abs_nonneg ρ) k) fun i j hkd ↦ ?_) ?_
    · rw [ar1CorrelationMatrix_apply, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg ρ) hρ.le hkd
    · have hlim3 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * |ρ| ^ k) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (by simpa using hρ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim3
        ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      · have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
        exact mul_nonneg (pow_nonneg (abs_nonneg ρ) k) (pow_nonneg hlog_nn 3)
      · have hk_pos : (0 : ℝ) < k := by positivity
        have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
        have hlog_le : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
        calc |ρ| ^ k * (Real.log k) ^ 3 ≤ |ρ| ^ k * (k : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 3)
                (pow_nonneg (abs_nonneg ρ) k)
          _ = (k : ℝ) ^ 3 * |ρ| ^ k := mul_comm _ _

/-- Section 3.2, Model 2 (`ArkivCCT.tex:257`): the polynomial-decay correlation matrix
`R_{ii} = 1`, `R_{ij} = 1 / (1 + |i - j|^a)` (`i ≠ j`) with `a > 0` satisfies Condition (D3). -/
theorem satisfiesCondD3_polyDecayCorrelationMatrix {a : ℝ} (ha : 0 < a) (m : ℕ → ℕ) :
    SatisfiesCondD3 m (fun n ↦ polyDecayCorrelationMatrix (m n) a) := by
  refine ⟨⟨1 / 2, by norm_num, fun n i j hij ↦ ?_⟩, (1 : ℝ), by norm_num, ?_⟩
  · dsimp only
    rw [polyDecayCorrelationMatrix_apply, ite_eq_right hij]
    have hd1 : (1 : ℝ) ≤ (((i : ℤ) - (j : ℤ)).natAbs : ℝ) := by
      exact_mod_cast natAbs_sub_pos_of_ne hij
    have hpow : (1 : ℝ) ≤ (((i : ℤ) - (j : ℤ)).natAbs : ℝ) ^ a := Real.one_le_rpow hd1 ha.le
    rw [abs_of_pos (by positivity), one_div]
    calc (1 + (((i : ℤ) - (j : ℤ)).natAbs : ℝ) ^ a)⁻¹ ≤ (1 + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  · refine tendsto_condD3_of_lag_bound
      (fun n k hk ↦ lagSupCorr_le _ (Real.rpow_nonneg (by positivity) _) fun i j hkd ↦ ?_)
      (tendsto_rpow_neg_mul_log_cube ha)
    have hij : i ≠ j := by intro h0; subst h0; simp at hkd; omega
    rw [polyDecayCorrelationMatrix_apply, ite_eq_right hij]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hpow_le : (k : ℝ) ^ a ≤ (((i : ℤ) - (j : ℤ)).natAbs : ℝ) ^ a :=
      Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkd) ha.le
    rw [abs_of_pos (by positivity), Real.rpow_neg hk_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos a) (by linarith)

end Papers.arxiv_2107_06040
