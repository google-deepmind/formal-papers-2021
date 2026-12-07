module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.LogMajorization
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.TProduct
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow

/-!
# Majorization with Integral Averages and Multivariate T-Product Tensor Norm Inequalities

This module formalizes Sections 3.1–3.2 of *T-product Tensor Expander Chernoff Bound*
(`arXiv:2109.13831v1`):

1. **Majorization basis (Lemmas 4–5)**: convex/monotone majorization transfers on `[0, ∞)` and the
   constructive strict-positivity perturbation approximation for log-majorization (`\prec_{\log}`).
2. **Majorization with integral average (Theorems 5–6)**: full equivalence between additive weak
   (resp. full) majorization against an integral average of symmetric/Hermitian tensors and
   unitarily invariant norm bounds for convex functions `f : ℝ → [0, ∞)` (both over `RCLike 𝕜` on
   `bcirc` and for real `IsTSymm` tensors via `tEigenvalues`).

Section 3.3 (Theorem 7, Lemma 6, Theorem 8) lives in
`Papers/arxiv_2109_13831/MajorizationLogIntegral.lean`, and Section 3.4 (Lemma 7 and Theorem 9)
lives in `Papers/arxiv_2109_13831/MajorizationInequalities.lean`.

## Main declarations

- `Papers.arxiv_2109_13831.weaklySubmajorizedBy_comp_convexOn_nonneg`,
  `weaklySubmajorizedBy_comp_convexOn_mono_nonneg`, `exists_pos_antitone_logMajorizedBy_tendsto`.
- `Papers.arxiv_2109_13831.exists_isSymmetricGauge_card_forall_map_eq`,
  `eigenvalues₀_cfc_eq_decSort`, `unitarilyInvariantSeminorm_cfc_eq_gauge`,
  `kyFan_cfc_eq_sum_filter`, `nuclear_cfc_eq_sum`, `aemeasurable_eigenvalues₀_comp`,
  `integrable_eigenvalues₀_comp`, `antitone_integral_eigenvalues₀`, `measurable_bcirc_real`.
- `Papers.arxiv_2109_13831.weakMajorization_integral_iff`,
  `tWeakMajorization_integral_iff`, `majorization_integral_iff`, `tMajorization_integral_iff`.

## Source correspondence

- `TProd_Major_Expander_v2.tex` (`arXiv:2109.13831v1`, Sections 3.1–3.2):
  - Eq. (705)–(707), Lemma 4:
    `weaklySubmajorizedBy_comp_convexOn_nonneg`, `weaklySubmajorizedBy_comp_convexOn_mono_nonneg`.
  - Eq. (713)–(719), Lemma 5:
    `exists_pos_antitone_logMajorizedBy_tendsto`.
  - Eq. (737)–(746), Theorem 5:
    `weakMajorization_integral_imp`, `weakMajorization_integral_iff`,
    `tWeakMajorization_integral_iff`.
  - Eq. (788)–(797), Theorem 6:
    `majorization_integral_imp`, `majorization_integral_iff`, `tMajorization_integral_iff`.

## Formalization Notes

- Theorems 5–6: the proof that (1) implies the norm integrals uses uniform norm boundedness
  `∃ B, ∀ τ, tOpNorm (D τ) ≤ B` (stated in Section 3.2) so `τ ↦ ‖f(D_τ)‖` is bounded
  and hence `ν`-integrable when `f` is convex (hence continuous) on `ℝ`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal Real
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

/-! ### 1. Majorization Basis (Lemmas 4 and 5) -/

section MajorizationBasis

/-- Convex transfer on `[0, ∞)`: if `x ≺ y` and `f : ℝ → ℝ` is convex on `[0, ∞)`, then
`f ∘ x ≺_w f ∘ y`. -/
theorem weaklySubmajorizedBy_comp_convexOn_nonneg {r : ℕ} {x y : Fin r → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hxy : TauCeti.MajorizedBy x y) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) :
    TauCeti.WeaklySubmajorizedBy (f ∘ x) (f ∘ y) :=
  hxy.weaklySubmajorizedBy_comp_convexOn hf fun i ↦ Set.mem_Ici.mpr (hy i)

/-- Monotone convex transfer on `[0, ∞)`: if `x ≺_w y` on `[0, ∞)` and `f : ℝ → ℝ` is convex and
monotone on `[0, ∞)`, then `f ∘ x ≺_w f ∘ y`. -/
theorem weaklySubmajorizedBy_comp_convexOn_mono_nonneg {r : ℕ} {x y : Fin r → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : TauCeti.WeaklySubmajorizedBy x y)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) (hf_mono : MonotoneOn f (Ici 0)) :
    TauCeti.WeaklySubmajorizedBy (f ∘ x) (f ∘ y) :=
  hxy.comp_convexOn_mono hf hf_mono (fun i ↦ Set.mem_Ici.mpr (hx i))
    fun i ↦ Set.mem_Ici.mpr (hy i)

private lemma prod_filter_val_lt_eq_prod_take {r : ℕ} (v : Fin r → ℝ) {k : ℕ} (hk : k ≤ r) :
    (∏ j : Fin r with j.val < k, v j) = ∏ i : Fin k, v (Fin.castLE hk i) := by
  have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk) v
  simp only [Fin.castLEEmb_apply] at hmap; rw [← hmap]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

private lemma prod_filter_val_lt_of_ge {r : ℕ} (v : Fin r → ℝ) {k : ℕ} (hk : r ≤ k) :
    (∏ j : Fin r with j.val < k, v j) = ∏ j : Fin r, v j := by
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le j.isLt hk

private lemma prod_pow_le_prod_pow_of_antitone {r k : ℕ} {v : Fin r → ℝ}
    (hv_anti : Antitone v) (hv_nonneg : ∀ j, 0 ≤ v j) (hk : k ≤ r) :
    (∏ j : Fin r, v j) ^ k ≤ (∏ j : Fin r with j.val < k, v j) ^ r := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hk_lt : k - 1 < r := by omega
  have hhead : (∏ j : Fin r with j.val < k, v j) ≥ v ⟨k - 1, hk_lt⟩ ^ k := by
    calc v ⟨k - 1, hk_lt⟩ ^ k
        = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < k), v ⟨k - 1, hk_lt⟩ := by
            rw [Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hk]
      _ ≤ ∏ j : Fin r with j.val < k, v j := Finset.prod_le_prod₀ (fun _ _ ↦ hv_nonneg _)
            fun j hj ↦
              hv_anti (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; simp; omega))
  have htail : (∏ j : Fin r with ¬ j.val < k, v j) ≤ v ⟨k - 1, hk_lt⟩ ^ (r - k) := by
    calc (∏ j : Fin r with ¬ j.val < k, v j)
        ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.val < k), v ⟨k - 1, hk_lt⟩ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hv_nonneg _) fun j hj ↦
              hv_anti (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; simp; omega))
      _ = v ⟨k - 1, hk_lt⟩ ^ (r - k) := by
            rw [Finset.prod_const, show (Finset.univ.filter fun j : Fin r ↦ ¬ j.val < k).card =
              r - k from by
                have htot := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin r))) (p := fun j : Fin r ↦ j.val < k)
                rw [Fin.card_filter_val_lt, min_eq_right hk, Finset.card_univ,
                  Fintype.card_fin] at htot
                omega]
  have hsplit : ∏ j : Fin r, v j =
      (∏ j : Fin r with j.val < k, v j) * ∏ j : Fin r with ¬ j.val < k, v j :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j.val < k) v).symm
  have h1 : (∏ j : Fin r with ¬ j.val < k, v j) ^ k ≤ (v ⟨k - 1, hk_lt⟩ ^ (r - k)) ^ k :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ hv_nonneg _) htail k
  have h2 : (v ⟨k - 1, hk_lt⟩ ^ (r - k)) ^ k = (v ⟨k - 1, hk_lt⟩ ^ k) ^ (r - k) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h3 : (v ⟨k - 1, hk_lt⟩ ^ k) ^ (r - k) ≤ (∏ j : Fin r with j.val < k, v j) ^ (r - k) :=
    pow_le_pow_left₀ (pow_nonneg (hv_nonneg _) _) hhead (r - k)
  calc (∏ j : Fin r, v j) ^ k
      = (∏ j : Fin r with j.val < k, v j) ^ k * (∏ j : Fin r with ¬ j.val < k, v j) ^ k := by
          rw [hsplit, mul_pow]
    _ ≤ (∏ j : Fin r with j.val < k, v j) ^ k * (∏ j : Fin r with j.val < k, v j) ^ (r - k) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3))
            (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ hv_nonneg _) _)
    _ = (∏ j : Fin r with j.val < k, v j) ^ (k + (r - k)) := (pow_add _ k (r - k)).symm
    _ = (∏ j : Fin r with j.val < k, v j) ^ r := by rw [Nat.add_sub_cancel' hk]

private lemma tendsto_decSort {r : ℕ} {xSeq : ℕ → Fin r → ℝ} {x : Fin r → ℝ}
    (hx : Antitone x) (hlim : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ TauCeti.decSort (xSeq n)) atTop (𝓝 x) := by
  rw [← TauCeti.decSort_eq_self_of_antitone hx]
  rw [tendsto_pi_nhds] at hlim ⊢
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hchoose : ∀ j : Fin r, ∃ N, ∀ n ≥ N, dist (xSeq n j) (x j) < ε / 2 := fun j ↦
    (Metric.tendsto_atTop.mp (hlim j)) (ε / 2) (half_pos hε)
  choose N hN using hchoose
  refine ⟨Finset.univ.sup N, fun n hn ↦ ?_⟩
  have hbd : ∀ j, x j - ε / 2 ≤ xSeq n j ∧ xSeq n j ≤ x j + ε / 2 := fun j ↦ by
    have h1 := hN j n ((Finset.le_sup (Finset.mem_univ j)).trans hn)
    rw [Real.dist_eq, abs_lt] at h1; exact ⟨by linarith, by linarith⟩
  have hsub : TauCeti.decSort ((fun t : ℝ ↦ t - ε / 2) ∘ x) ≤ TauCeti.decSort (xSeq n) :=
    TauCeti.decSort_mono fun j ↦ (hbd j).1
  have hadd : TauCeti.decSort (xSeq n) ≤ TauCeti.decSort ((fun t : ℝ ↦ t + ε / 2) ∘ x) :=
    TauCeti.decSort_mono fun j ↦ (hbd j).2
  have hs1 : TauCeti.decSort ((fun t : ℝ ↦ t - ε / 2) ∘ x) =
      (fun t : ℝ ↦ t - ε / 2) ∘ TauCeti.decSort x :=
    TauCeti.decSort_comp_monotone (fun _ _ h ↦ by linarith) x
  have hs2 : TauCeti.decSort ((fun t : ℝ ↦ t + ε / 2) ∘ x) =
      (fun t : ℝ ↦ t + ε / 2) ∘ TauCeti.decSort x :=
    TauCeti.decSort_comp_monotone (fun _ _ h ↦ by linarith) x
  rw [hs1] at hsub; rw [hs2] at hadd
  have hsub_i := hsub i; have hadd_i := hadd i
  dsimp only [Function.comp_apply] at hsub_i hadd_i
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Constructive strict-positivity perturbation for log-majorization: if `x ≺_log y` with
`∏ j, x j = ∏ j, y j` and `ySeq n → y` consists of positive antitone vectors, then eventually
there exist positive antitone vectors `xSeq n → x` with `xSeq n ≺_log ySeq n` and
`∏ j, xSeq n j = ∏ j, ySeq n j`. -/
theorem exists_pos_antitone_logMajorizedBy_tendsto {r : ℕ} {x y : Fin r → ℝ}
    (hxy : TauCeti.IsLogMajorizedBy x y) (hprod : ∏ j, x j = ∏ j, y j)
    {ySeq : ℕ → Fin r → ℝ} (hySeq_anti : ∀ n, Antitone (ySeq n))
    (hySeq_pos : ∀ n j, 0 < ySeq n j) (hySeq_lim : Tendsto ySeq atTop (𝓝 y)) :
    ∃ (n₀ : ℕ) (xSeq : ℕ → Fin r → ℝ),
      (∀ n ≥ n₀, Antitone (xSeq n) ∧ (∀ j, 0 < xSeq n j) ∧
        TauCeti.IsLogMajorizedBy (xSeq n) (ySeq n) ∧ ∏ j, xSeq n j = ∏ j, ySeq n j) ∧
      Tendsto xSeq atTop (𝓝 x) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · refine ⟨0, fun _ i ↦ Fin.elim0 i, fun n _ ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ Fin.elim0 i⟩
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, by simp⟩
    exact TauCeti.isLogMajorizedBy_iff.mpr
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩
  set S : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ 0 < x j
  set k₀ : ℕ := S.card
  have hk₀_le : k₀ ≤ r := (Finset.card_le_univ S).trans_eq (Fintype.card_fin r)
  have hS_eq : S = Finset.univ.filter fun j : Fin r ↦ j.val < k₀ := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_)
      (by rw [Fin.card_filter_val_lt, min_eq_right hk₀_le])
    have hcard := Finset.card_le_card (s := Finset.univ.filter fun i : Fin r ↦ i.val < j.val + 1)
      (t := S) fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans_le (hxy.antitone_left
          (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)))
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt j.isLt)] at hcard
    simp; omega
  have hx_pos : ∀ j : Fin r, j.val < k₀ → 0 < x j := fun j hj ↦ by
    have : j ∈ S := by rw [hS_eq]; simp [hj]
    exact (Finset.mem_filter.mp this).2
  have hx_zero : ∀ j : Fin r, ¬ j.val < k₀ → x j = 0 := fun j hj ↦ by
    have hnot : j ∉ S := fun h ↦ by
      have : j ∈ Finset.univ.filter fun i : Fin r ↦ i.val < k₀ := hS_eq ▸ h
      simp [hj] at this
    exact le_antisymm (not_lt.mp (by simpa [S] using hnot)) (hxy.nonneg_left j)
  have hy_pos : ∀ j : Fin r, j.val < k₀ → 0 < y j := fun j hj ↦ by
    have hhead : 0 < ∏ i : Fin r with i.val < k₀, x i :=
      Finset.prod_pos fun i hi ↦ hx_pos i (Finset.mem_filter.mp hi).2
    have hle := hhead.trans_le (hxy.prod_le k₀)
    by_contra hle0
    have hy0 : y j = 0 := le_antisymm (not_lt.mp hle0) (hxy.nonneg_right j)
    linarith [Finset.prod_eq_zero (s := Finset.univ.filter fun i : Fin r ↦ i.val < k₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hy0]
  have hySeq_pi : ∀ j, Tendsto (fun n ↦ ySeq n j) atTop (𝓝 (y j)) := tendsto_pi_nhds.mp hySeq_lim
  rcases Nat.eq_zero_or_pos k₀ with hk₀_0 | hk₀_pos
  · have hx_all0 : ∀ j : Fin r, x j = 0 := fun j ↦ hx_zero j (by simp [hk₀_0])
    have hy_prod0 : ∏ j : Fin r, y j = 0 := by
      rw [← hprod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hrpos⟩) (hx_all0 _)]
    let xSeq : ℕ → Fin r → ℝ := fun n _ ↦ (∏ l : Fin r, ySeq n l) ^ (r : ℝ)⁻¹
    refine ⟨0, xSeq, fun n _ ↦ ?_, tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    · have hPy_pos : 0 < ∏ l : Fin r, ySeq n l := Finset.prod_pos fun l _ ↦ hySeq_pos n l
      have hx_pos_n : ∀ j, 0 < xSeq n j := fun _ ↦ Real.rpow_pos_of_pos hPy_pos _
      have hx_anti_n : Antitone (xSeq n) := fun _ _ _ ↦ le_rfl
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
      have hprod_n : ∏ j : Fin r, xSeq n j = ∏ j : Fin r, ySeq n j := by
        simp only [xSeq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul hPy_pos.le, inv_mul_cancel₀ hr_ne, Real.rpow_one]
      refine ⟨hx_anti_n, hx_pos_n, TauCeti.isLogMajorizedBy_iff.mpr
        ⟨hx_anti_n, hySeq_anti n, fun j ↦ (hx_pos_n j).le, fun j ↦ (hySeq_pos n j).le,
          fun k ↦ ?_⟩, hprod_n⟩
      rcases le_or_gt k r with hkr | hrk
      · have hcard : (Finset.univ.filter fun j : Fin r ↦ j.val < k).card = k := by
          rw [Fin.card_filter_val_lt, min_eq_right hkr]
        have hLHS : (∏ j : Fin r with j.val < k, xSeq n j) =
            ((∏ l : Fin r, ySeq n l) ^ k) ^ (r : ℝ)⁻¹ := by
          dsimp only [xSeq]
          rw [Finset.prod_const, hcard, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hPy_pos.le, mul_comm (r : ℝ)⁻¹ (k : ℝ),
            Real.rpow_mul hPy_pos.le]
        have hRHS : (∏ j : Fin r with j.val < k, ySeq n j) =
            ((∏ j : Fin r with j.val < k, ySeq n j) ^ r) ^ (r : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun l _ ↦
            (hySeq_pos n l).le), mul_inv_cancel₀ hr_ne, Real.rpow_one]
        have hpow_le : (∏ l : Fin r, ySeq n l) ^ k ≤
            (∏ j : Fin r with j.val < k, ySeq n j) ^ r :=
          prod_pow_le_prod_pow_of_antitone (hySeq_anti n) (fun l ↦ (hySeq_pos n l).le) hkr
        rw [hLHS, hRHS]
        exact Real.rpow_le_rpow (pow_nonneg hPy_pos.le k) hpow_le
          (inv_nonneg.mpr (Nat.cast_nonneg r))
      · rw [prod_filter_val_lt_of_ge (xSeq n) hrk.le, prod_filter_val_lt_of_ge (ySeq n) hrk.le,
          hprod_n]
    · have hprod_lim : Tendsto (fun n ↦ ∏ l : Fin r, ySeq n l) atTop (𝓝 0) := by
        rw [← hy_prod0]; exact tendsto_finsetProd _ fun l _ ↦ hySeq_pi l
      rw [hx_all0 j]
      have hr_inv : (r : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hrpos.ne')
      have hpow := hprod_lim.rpow_const (p := (r : ℝ)⁻¹) (Or.inr (by positivity))
      rwa [Real.zero_rpow hr_inv] at hpow
  · rcases lt_or_eq_of_le hk₀_le with hk₀_lt | hk₀_eq
    · have hxk_zero : x ⟨k₀, hk₀_lt⟩ = 0 := hx_zero ⟨k₀, hk₀_lt⟩ (by simp)
      have hprod0 : ∏ j : Fin r, y j = 0 := by
        rw [← hprod, Finset.prod_eq_zero (Finset.mem_univ ⟨k₀, hk₀_lt⟩) hxk_zero]
      let δ : ℕ → ℝ := fun n ↦
        max 0 ((Finset.Icc 1 k₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀_pos⟩⟩
          fun k ↦ (∑ j : Fin r with j.val < k, (Real.log (x j) - Real.log (ySeq n j))) / k)
      have hδ_nonneg : ∀ n, 0 ≤ δ n := fun n ↦ le_max_left _ _
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
        have hsup_tendsto_fn : ∀ (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ),
            (∀ k ∈ s, Tendsto (fun n ↦ f n k) atTop (𝓝 (g k))) →
            Tendsto (fun n ↦ s.sup' hs fun k ↦ f n k) atTop (𝓝 (s.sup' hs g)) := by
          intro s hs f g hf
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hf a (Finset.mem_singleton_self a)
          | @cons a s ha hs' ih =>
              simp only [Finset.sup'_cons hs']
              exact (hf a (Finset.mem_cons_self a s)).max
                (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))
        have hsup_tendsto : Tendsto (fun n ↦ (Finset.Icc 1 k₀).sup'
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀_pos⟩⟩ fun k ↦
              (∑ j : Fin r with j.val < k, (Real.log (x j) - Real.log (ySeq n j))) / k)
            atTop (𝓝 ((Finset.Icc 1 k₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀_pos⟩⟩ fun k ↦
              (∑ j : Fin r with j.val < k, (Real.log (x j) - Real.log (y j))) / k)) := by
          refine hsup_tendsto_fn _ _ _ _ fun k hk ↦ ?_
          refine Tendsto.div_const ?_ _
          refine tendsto_finsetSum _ fun j hj ↦ ?_
          have hjk₀ : j.val < k₀ :=
            lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (Finset.mem_Icc.mp hk).2
          exact tendsto_const_nhds.sub ((Real.continuousAt_log (hy_pos j hjk₀).ne').tendsto.comp
            (hySeq_pi j))
        have hsup_nonpos : ((Finset.Icc 1 k₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀_pos⟩⟩
            fun k ↦ (∑ j : Fin r with j.val < k, (Real.log (x j) - Real.log (y j))) / k) ≤ 0 := by
          refine Finset.sup'_le _ _ fun k hk ↦ div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
          have hkr : k ≤ k₀ := (Finset.mem_Icc.mp hk).2
          have hsum_le : ∑ j : Fin r with j.val < k, Real.log (x j) ≤
              ∑ j : Fin r with j.val < k, Real.log (y j) := by
            rw [← Real.log_prod (f := x) (s := Finset.univ.filter fun j : Fin r ↦ j.val < k)
                fun j hj ↦ (hx_pos j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hkr)).ne',
              ← Real.log_prod (f := y) (s := Finset.univ.filter fun j : Fin r ↦ j.val < k)
                fun j hj ↦ (hy_pos j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hkr)).ne']
            exact Real.log_le_log (Finset.prod_pos fun j hj ↦
              hx_pos j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hkr)) (hxy.prod_le k)
          simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr hsum_le
        have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hsup_tendsto
        rwa [max_eq_left hsup_nonpos] at hmax
      let headProd : ℕ → ℝ := fun n ↦
        ∏ j : Fin r with j.val < k₀, (x j * Real.exp (-δ n))
      let tailVal : ℕ → ℝ := fun n ↦
        ((∏ l : Fin r, ySeq n l) / headProd n) ^ ((r - k₀ : ℝ)⁻¹)
      let xSeq : ℕ → Fin r → ℝ := fun n j ↦
        if j.val < k₀ then x j * Real.exp (-δ n) else tailVal n
      have hhead_lim : Tendsto headProd atTop (𝓝 (∏ j : Fin r with j.val < k₀, x j)) := by
        refine tendsto_finsetProd _ fun j hj ↦ ?_
        simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp hδ_tendsto.neg)
      have hhead_pos_lim : 0 < ∏ j : Fin r with j.val < k₀, x j :=
        Finset.prod_pos fun j hj ↦ hx_pos j (Finset.mem_filter.mp hj).2
      have htail_lim : Tendsto tailVal atTop (𝓝 0) := by
        have hPy_lim : Tendsto (fun n ↦ ∏ l : Fin r, ySeq n l) atTop (𝓝 0) := by
          rw [← hprod0]; exact tendsto_finsetProd _ fun l _ ↦ hySeq_pi l
        have hdiv : Tendsto (fun n ↦ (∏ l : Fin r, ySeq n l) / headProd n) atTop (𝓝 0) :=
          (zero_div (∏ j : Fin r with j.val < k₀, x j)) ▸ hPy_lim.div hhead_lim hhead_pos_lim.ne'
        have hrk_pos : (0 : ℝ) < (r - k₀ : ℝ)⁻¹ :=
          inv_pos.mpr (by exact_mod_cast Nat.sub_pos_of_lt hk₀_lt)
        have hpow := hdiv.rpow_const (p := (r - k₀ : ℝ)⁻¹) (Or.inr hrk_pos.le)
        rwa [Real.zero_rpow hrk_pos.ne'] at hpow
      have hlast_pos : 0 < x ⟨k₀ - 1, by omega⟩ := hx_pos ⟨k₀ - 1, by omega⟩ (by simp; omega)
      have hlast_lim : Tendsto (fun n ↦ x ⟨k₀ - 1, by omega⟩ * Real.exp (-δ n)) atTop
          (𝓝 (x ⟨k₀ - 1, by omega⟩)) := by
        simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp hδ_tendsto.neg)
      have hev_cmp : ∀ᶠ n in atTop,
          tailVal n ≤ x ⟨k₀ - 1, by omega⟩ * Real.exp (-δ n) :=
        Filter.Eventually.mono ((tendsto_order.mp htail_lim |>.2 _ (half_pos hlast_pos)).and
          (tendsto_order.mp hlast_lim |>.1 _ (half_lt_self hlast_pos))) fun n ⟨ht1, ht2⟩ ↦ by
            linarith
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev_cmp
      refine ⟨n₀, xSeq, fun n hn ↦ ?_, tendsto_pi_nhds.mpr fun j ↦ ?_⟩
      · have hhead_pos_n : 0 < headProd n :=
          Finset.prod_pos fun j hj ↦ mul_pos (hx_pos j (Finset.mem_filter.mp hj).2) (Real.exp_pos _)
        have hPy_pos_n : 0 < ∏ l : Fin r, ySeq n l := Finset.prod_pos fun l _ ↦ hySeq_pos n l
        have htail_pos_n : 0 < tailVal n :=
          Real.rpow_pos_of_pos (div_pos hPy_pos_n hhead_pos_n) _
        have hx_pos_n : ∀ j, 0 < xSeq n j := fun j ↦ by
          dsimp only [xSeq]; split_ifs with hj
          · exact mul_pos (hx_pos j hj) (Real.exp_pos _)
          · exact htail_pos_n
        have hx_anti_n : Antitone (xSeq n) := fun i j hij ↦ by
          dsimp only [xSeq]
          by_cases hi : i.val < k₀ <;> by_cases hj : j.val < k₀
          · simp only [hi, hj, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hxy.antitone_left hij) (Real.exp_pos _).le
          · simp only [hi, hj, ↓reduceIte]
            have hle_last : x ⟨k₀ - 1, by omega⟩ ≤ x i :=
              hxy.antitone_left (Fin.le_def.mpr (by simp; omega))
            exact (hn₀ n hn).trans (mul_le_mul_of_nonneg_right hle_last (Real.exp_pos _).le)
          · exfalso; exact hi (lt_of_le_of_lt (Fin.le_def.mp hij) hj)
          · simp [hi, hj]
        have hprod_head_n : (∏ j : Fin r with j.val < k₀, xSeq n j) = headProd n :=
          Finset.prod_congr rfl fun j hj ↦ by simp [xSeq, (Finset.mem_filter.mp hj).2]
        have hprod_tail_n : (∏ j : Fin r with ¬ j.val < k₀, xSeq n j) =
            (∏ l : Fin r, ySeq n l) / headProd n := by
          have hcard_not : (Finset.univ.filter fun j : Fin r ↦ ¬ j.val < k₀).card = r - k₀ := by
            have htot := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin r))) (p := fun j : Fin r ↦ j.val < k₀)
            rw [Fin.card_filter_val_lt, min_eq_right hk₀_le, Finset.card_univ,
              Fintype.card_fin] at htot
            omega
          have hconst : (∏ j : Fin r with ¬ j.val < k₀, xSeq n j) = tailVal n ^ (r - k₀) := by
            calc (∏ j : Fin r with ¬ j.val < k₀, xSeq n j)
                = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.val < k₀), tailVal n :=
                    Finset.prod_congr rfl fun j hj ↦ by
                      simp [xSeq, (Finset.mem_filter.mp hj).2]
              _ = tailVal n ^ (r - k₀) := by rw [Finset.prod_const, hcard_not]
          rw [hconst]; dsimp only [tailVal]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hPy_pos_n hhead_pos_n).le]
          have hrk_ne : ((r - k₀ : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk₀_lt).ne'
          have hcast : ((r - k₀ : ℕ) : ℝ) = (r : ℝ) - k₀ := by
            rw [Nat.cast_sub hk₀_le]
          rw [← hcast, inv_mul_cancel₀ hrk_ne, Real.rpow_one]
        have hprod_n : ∏ j : Fin r, xSeq n j = ∏ j : Fin r, ySeq n j := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j.val < k₀),
            hprod_head_n, hprod_tail_n, mul_div_cancel₀ _ hhead_pos_n.ne']
        refine ⟨hx_anti_n, hx_pos_n, TauCeti.isLogMajorizedBy_iff.mpr
          ⟨hx_anti_n, hySeq_anti n, fun j ↦ (hx_pos_n j).le, fun j ↦ (hySeq_pos n j).le,
            fun k ↦ ?_⟩, hprod_n⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        rcases le_or_gt k k₀ with hkk₀ | hk₀k
        · have hlog_le : ∑ j : Fin r with j.val < k, Real.log (xSeq n j) ≤
              ∑ j : Fin r with j.val < k, Real.log (ySeq n j) := by
            have hk_mem : k ∈ Finset.Icc 1 k₀ := Finset.mem_Icc.mpr ⟨hk_pos, hkk₀⟩
            have hle_sup : (∑ j : Fin r with j.val < k,
                (Real.log (x j) - Real.log (ySeq n j))) / k ≤ δ n :=
              (Finset.le_sup' (fun k ↦ (∑ j : Fin r with j.val < k,
                (Real.log (x j) - Real.log (ySeq n j))) / k) hk_mem).trans (le_max_right _ _)
            have hcard_k : (Finset.univ.filter fun j : Fin r ↦ j.val < k).card = k := by
              rw [Fin.card_filter_val_lt, min_eq_right (hkk₀.trans hk₀_le)]
            have hsum_δ : (∑ j : Fin r with j.val < k, (Real.log (x j) - δ n)) =
                (∑ j : Fin r with j.val < k, Real.log (x j)) - k * δ n := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_k, nsmul_eq_mul]
            have hk_cast_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
            have hmul := (div_le_iff₀ hk_cast_pos).mp hle_sup
            have hrew : ∑ j : Fin r with j.val < k, Real.log (xSeq n j) =
                ∑ j : Fin r with j.val < k, (Real.log (x j) - δ n) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hjk : j.val < k₀ := lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hkk₀
                simp only [xSeq, hjk, ↓reduceIte,
                  Real.log_mul (hx_pos j hjk).ne' (Real.exp_pos _).ne', Real.log_exp]
                ring
            rw [hrew, hsum_δ]; rw [Finset.sum_sub_distrib] at hmul; linarith
          rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hlog_le
          refine le_of_eq_of_le ?_ (hlog_le.trans_eq ?_)
          · exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hx_pos_n j)).symm
          · exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hySeq_pos n j)
        · rcases le_or_gt k r with hkr | hrk
          · let m : ℕ := k - k₀
            have hmk : k₀ + m = k := Nat.add_sub_cancel' hk₀k.le
            have hsub_le : r - k ≤ r - k₀ := Nat.sub_le_sub_left hk₀k.le r
            have hrem_pos : 0 < r - k₀ := Nat.sub_pos_of_lt hk₀_lt
            have hhead_le_prod : headProd n ≤ ∏ j : Fin r with j.val < k₀, ySeq n j := by
              have hlog_le : ∑ j : Fin r with j.val < k₀, Real.log (xSeq n j) ≤
                  ∑ j : Fin r with j.val < k₀, Real.log (ySeq n j) := by
                have hk_mem : k₀ ∈ Finset.Icc 1 k₀ := Finset.mem_Icc.mpr ⟨hk₀_pos, le_rfl⟩
                have hle_sup : (∑ j : Fin r with j.val < k₀,
                    (Real.log (x j) - Real.log (ySeq n j))) / k₀ ≤ δ n :=
                  (Finset.le_sup' (fun k ↦ (∑ j : Fin r with j.val < k,
                    (Real.log (x j) - Real.log (ySeq n j))) / k) hk_mem).trans (le_max_right _ _)
                have hcard_k : (Finset.univ.filter fun j : Fin r ↦ j.val < k₀).card = k₀ := by
                  rw [Fin.card_filter_val_lt, min_eq_right hk₀_le]
                have hsum_δ : (∑ j : Fin r with j.val < k₀, (Real.log (x j) - δ n)) =
                    (∑ j : Fin r with j.val < k₀, Real.log (x j)) - k₀ * δ n := by
                  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_k, nsmul_eq_mul]
                have hmul := (div_le_iff₀ (Nat.cast_pos.mpr hk₀_pos)).mp hle_sup
                have hrew : ∑ j : Fin r with j.val < k₀, Real.log (xSeq n j) =
                    ∑ j : Fin r with j.val < k₀, (Real.log (x j) - δ n) :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    have hjk := (Finset.mem_filter.mp hj).2
                    simp only [xSeq, hjk, ↓reduceIte,
                      Real.log_mul (hx_pos j hjk).ne' (Real.exp_pos _).ne', Real.log_exp]
                    ring
                rw [hrew, hsum_δ]; rw [Finset.sum_sub_distrib] at hmul; linarith
              rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hlog_le
              rw [← hprod_head_n]
              refine le_of_eq_of_le (Finset.prod_congr rfl fun j _ ↦
                (Real.exp_log (hx_pos_n j)).symm) (hlog_le.trans_eq
                  (Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hySeq_pos n j)))
            set Qy : ℝ := ∏ j : Fin r with j.val < k, ySeq n j
            set Py : ℝ := ∏ j : Fin r, ySeq n j
            have hQy_pos : 0 < Qy := Finset.prod_pos fun j _ ↦ hySeq_pos n j
            have hPy_eq : Py = Qy * ∏ j : Fin r with ¬ j.val < k, ySeq n j :=
              (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j.val < k)
                (ySeq n)).symm
            have hQy_eq : Qy = (∏ j : Fin r with j.val < k₀, ySeq n j) *
                ∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j := by
              have hpart : (Finset.univ.filter fun j : Fin r ↦ j.val < k) =
                  (Finset.univ.filter fun j : Fin r ↦ j.val < k₀) ∪
                    (Finset.univ.filter fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                omega
              change ∏ j : Fin r with j.val < k, ySeq n j = _
              rw [hpart, Finset.prod_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
                by omega)]
            set Hy : ℝ := ∏ j : Fin r with j.val < k₀, ySeq n j
            have hHy_pos : 0 < Hy := Finset.prod_pos fun j _ ↦ hySeq_pos n j
            have hmid_ge_tail :
                (∏ j : Fin r with ¬ j.val < k, ySeq n j) ^ m ≤
                  (∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j) ^ (r - k) := by
              rcases Nat.eq_zero_or_pos (r - k) with hrk0 | hrk_pos
              · have hkeq : k = r := by omega
                have hsub0 : r - k = 0 := hrk0
                rw [hsub0, pow_zero]
                have hempty : (Finset.univ.filter fun j : Fin r ↦ ¬ j.val < k) = ∅ := by
                  ext j; simp [hkeq]
                rw [hempty, Finset.prod_empty, one_pow]
              · have hkm_lt : k - 1 < r := by omega
                have hupper : (∏ j : Fin r with ¬ j.val < k, ySeq n j) ≤
                    ySeq n ⟨k - 1, hkm_lt⟩ ^ (r - k) := by
                  calc (∏ j : Fin r with ¬ j.val < k, ySeq n j)
                      ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.val < k),
                          ySeq n ⟨k - 1, hkm_lt⟩ :=
                        Finset.prod_le_prod₀ (fun _ _ ↦ (hySeq_pos n _).le) fun j hj ↦
                          hySeq_anti n (Fin.le_def.mpr (by
                            have := (Finset.mem_filter.mp hj).2; simp; omega))
                    _ = ySeq n ⟨k - 1, hkm_lt⟩ ^ (r - k) := by
                        rw [Finset.prod_const, show (Finset.univ.filter fun j : Fin r ↦
                          ¬ j.val < k).card = r - k from by
                            have htot := Finset.card_filter_add_card_filter_not
                              (s := (Finset.univ : Finset (Fin r))) (p := fun j : Fin r ↦ j.val < k)
                            rw [Fin.card_filter_val_lt, min_eq_right hkr, Finset.card_univ,
                              Fintype.card_fin] at htot
                            omega]
                have hlower : ySeq n ⟨k - 1, hkm_lt⟩ ^ m ≤
                    ∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j := by
                  have hcard_mid : (Finset.univ.filter fun j : Fin r ↦
                      k₀ ≤ j.val ∧ j.val < k).card = m := by
                    have hsub_part : (Finset.univ.filter fun j : Fin r ↦ j.val < k) =
                        (Finset.univ.filter fun j : Fin r ↦ j.val < k₀) ∪
                          (Finset.univ.filter fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k) := by
                      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_union]; omega
                    have hcup := Finset.card_union_of_disjoint
                      (s := Finset.univ.filter fun j : Fin r ↦ j.val < k₀)
                      (t := Finset.univ.filter fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k)
                      (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega)
                    rw [← hsub_part, Fin.card_filter_val_lt, min_eq_right hkr,
                      Fin.card_filter_val_lt, min_eq_right hk₀_le] at hcup
                    omega
                  calc ySeq n ⟨k - 1, hkm_lt⟩ ^ m
                      = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k),
                          ySeq n ⟨k - 1, hkm_lt⟩ := by rw [Finset.prod_const, hcard_mid]
                    _ ≤ ∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j :=
                        Finset.prod_le_prod₀ (fun _ _ ↦ (hySeq_pos n _).le) fun j hj ↦
                          hySeq_anti n (Fin.le_def.mpr (by
                            have := (Finset.mem_filter.mp hj).2; simp; omega))
                calc (∏ j : Fin r with ¬ j.val < k, ySeq n j) ^ m
                    ≤ (ySeq n ⟨k - 1, hkm_lt⟩ ^ (r - k)) ^ m :=
                      pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ (hySeq_pos n _).le) hupper m
                  _ = (ySeq n ⟨k - 1, hkm_lt⟩ ^ m) ^ (r - k) := by
                      rw [← pow_mul, ← pow_mul, mul_comm]
                  _ ≤ (∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j) ^ (r - k) :=
                      pow_le_pow_left₀ (pow_nonneg (hySeq_pos n _).le _) hlower (r - k)
            have hpow_rk₀ : (headProd n ^ (r - k) * Py ^ m) ≤ Qy ^ (r - k₀) := by
              have hadd_rk : (r - k) + m = r - k₀ := by omega
              calc headProd n ^ (r - k) * Py ^ m
                  ≤ Hy ^ (r - k) * (Qy ^ m * (∏ j : Fin r with ¬ j.val < k, ySeq n j) ^ m) := by
                    rw [hPy_eq, mul_pow]
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ hhead_pos_n.le hhead_le_prod _)
                      (mul_nonneg (pow_nonneg hQy_pos.le _) (pow_nonneg
                        (Finset.prod_nonneg fun _ _ ↦ (hySeq_pos n _).le) _))
                _ ≤ Hy ^ (r - k) *
                      (Qy ^ m * (∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j) ^ (r - k)) := by
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid_ge_tail
                      (pow_nonneg hQy_pos.le _)) (pow_nonneg hHy_pos.le _)
                _ = (Hy * ∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, ySeq n j) ^ (r - k) *
                      Qy ^ m := by rw [mul_pow]; ring
                _ = Qy ^ (r - k) * Qy ^ m := by rw [← hQy_eq]
                _ = Qy ^ (r - k₀) := by rw [← pow_add, hadd_rk]
            have hLHS_pow : (∏ j : Fin r with j.val < k, xSeq n j) ^ (r - k₀) =
                headProd n ^ (r - k) * Py ^ m := by
              have hpart : (Finset.univ.filter fun j : Fin r ↦ j.val < k) =
                  (Finset.univ.filter fun j : Fin r ↦ j.val < k₀) ∪
                    (Finset.univ.filter fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                omega
              have hcard_mid : (Finset.univ.filter fun j : Fin r ↦
                  k₀ ≤ j.val ∧ j.val < k).card = m := by
                have hcup := Finset.card_union_of_disjoint
                  (s := Finset.univ.filter fun j : Fin r ↦ j.val < k₀)
                  (t := Finset.univ.filter fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k)
                  (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega)
                rw [← hpart, Fin.card_filter_val_lt, min_eq_right hkr,
                  Fin.card_filter_val_lt, min_eq_right hk₀_le] at hcup
                omega
              have hprod_split : (∏ j : Fin r with j.val < k, xSeq n j) =
                  headProd n * tailVal n ^ m := by
                rw [hpart, Finset.prod_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega),
                  hprod_head_n]
                congr 1
                calc (∏ j : Fin r with k₀ ≤ j.val ∧ j.val < k, xSeq n j)
                    = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ k₀ ≤ j.val ∧ j.val < k),
                        tailVal n := Finset.prod_congr rfl fun j hj ↦ by
                        have hnot : ¬ j.val < k₀ := not_lt.mpr (Finset.mem_filter.mp hj).2.1
                        simp [xSeq, hnot]
                  _ = tailVal n ^ m := by rw [Finset.prod_const, hcard_mid]
              have htail_pow : (tailVal n ^ m) ^ (r - k₀) = (Py / headProd n) ^ m := by
                have h1 : (tailVal n ^ (r - k₀)) = Py / headProd n := by
                  dsimp only [tailVal]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hPy_pos_n hhead_pos_n).le]
                  have hrk_ne : ((r - k₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrem_pos.ne'
                  have hcast : ((r - k₀ : ℕ) : ℝ) = (r : ℝ) - k₀ := Nat.cast_sub hk₀_le
                  rw [← hcast, inv_mul_cancel₀ hrk_ne, Real.rpow_one]
                calc (tailVal n ^ m) ^ (r - k₀) = (tailVal n ^ (r - k₀)) ^ m := by
                      rw [← pow_mul, ← pow_mul, mul_comm]
                  _ = (Py / headProd n) ^ m := by rw [h1]
              have hrkm : r - k₀ - m = r - k := by omega
              calc (∏ j : Fin r with j.val < k, xSeq n j) ^ (r - k₀)
                  = headProd n ^ (r - k₀) * (tailVal n ^ m) ^ (r - k₀) := by
                      rw [hprod_split, mul_pow]
                _ = headProd n ^ (r - k₀) * (Py ^ m / headProd n ^ m) := by
                      rw [htail_pow, div_pow]
                _ = headProd n ^ (r - k₀ - m) * Py ^ m := by
                      have hmle : m ≤ r - k₀ := by omega
                      rw [← pow_sub_mul_pow (headProd n) hmle]
                      have hne : headProd n ^ m ≠ 0 := pow_ne_zero _ hhead_pos_n.ne'
                      field_simp
                _ = headProd n ^ (r - k) * Py ^ m := by rw [hrkm]
            exact le_of_pow_le_pow_left₀ hrem_pos.ne' hQy_pos.le (hLHS_pow.trans_le hpow_rk₀)
          · rw [prod_filter_val_lt_of_ge (xSeq n) hrk.le, prod_filter_val_lt_of_ge (ySeq n) hrk.le,
              hprod_n]
      · dsimp only [xSeq]; split_ifs with hj
        · simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp hδ_tendsto.neg)
        · rw [hx_zero j hj]; exact htail_lim
    · have hx_pos' : ∀ j : Fin r, 0 < x j := fun j ↦ hx_pos j (hk₀_eq.symm ▸ j.isLt)
      have hy_pos' : ∀ j : Fin r, 0 < y j := fun j ↦ hy_pos j (hk₀_eq.symm ▸ j.isLt)
      let u : Fin r → ℝ := Real.log ∘ x
      let v : Fin r → ℝ := Real.log ∘ y
      have hu_anti : Antitone u := fun i j hij ↦ Real.log_le_log (hx_pos' j) (hxy.antitone_left hij)
      have hv_anti : Antitone v := fun i j hij ↦
        Real.log_le_log (hy_pos' j) (hxy.antitone_right hij)
      have hle_pref : ∀ k, TauCeti.prefixSum k u ≤ TauCeti.prefixSum k v := fun k ↦ by
        rw [← TauCeti.prefixSum_min k u, ← TauCeti.prefixSum_min k v]
        have hm : min k r ≤ r := min_le_right k r
        rw [TauCeti.prefixSum_eq_sum_castLE hm, TauCeti.prefixSum_eq_sum_castLE hm]
        have hsum_log : ∀ (w : Fin r → ℝ) (hw : ∀ j, 0 < w j),
            (∑ i : Fin (min k r), Real.log (w (Fin.castLE hm i))) =
              Real.log (∏ j : Fin r with j.val < min k r, w j) := fun w hw ↦ by
          rw [prod_filter_val_lt_eq_prod_take w hm, Real.log_prod fun i _ ↦ (hw _).ne']
        change (∑ i : Fin (min k r), Real.log (x (Fin.castLE hm i))) ≤
          ∑ i : Fin (min k r), Real.log (y (Fin.castLE hm i))
        rw [hsum_log x hx_pos', hsum_log y hy_pos']
        exact Real.log_le_log (Finset.prod_pos fun j _ ↦ hx_pos' j) (hxy.prod_le (min k r))
      have hsum_uv : ∑ j : Fin r, u j = ∑ j : Fin r, v j := by
        dsimp only [u, v, Function.comp_apply]
        rw [← Real.log_prod (f := x) (s := Finset.univ) (fun j _ ↦ (hx_pos' j).ne'),
          ← Real.log_prod (f := y) (s := Finset.univ) (fun j _ ↦ (hy_pos' j).ne'), hprod]
      let K : Set (Fin r → ℝ) := convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ)
      have hK_conv : Convex ℝ K := convex_convexHull ℝ _
      have hK_perm : ∀ w ∈ K, ∀ σ : Equiv.Perm (Fin r), w ∘ σ ∈ K := by
        intro w hw σ
        let L : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) := LinearMap.funLeft ℝ ℝ σ
        have hLw : L w = w ∘ σ := rfl
        rw [← hLw]
        have hmem : L w ∈ L '' K := ⟨w, hw, rfl⟩
        rw [L.image_convexHull] at hmem
        refine convexHull_mono ?_ hmem
        rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
        exact ⟨τ * σ, by ext i; simp [L, Equiv.Perm.coe_mul]⟩
      have hvK : v ∈ K := subset_convexHull ℝ _ ⟨1, by ext i; simp⟩
      have huK : u ∈ K := TauCeti.mem_of_prefixSum_le_of_sum_eq
        (fun w hw i j δ hδ hδ' ↦ hK_conv.robinHood_mem hw (hK_perm w hw (Equiv.swap i j)) hδ hδ')
        hvK hu_anti hle_pref hsum_uv
      have huK' : u ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin r) ↦ v ∘ σ) := huK
      rw [mem_convexHull_iff_exists_fintype] at huK'
      obtain ⟨ι, hιF, c₀, g₀, hc₀_nn, hc₀_sum, hg₀_mem, hu_eq⟩ := huK'
      have hpick : ∀ a : ι, ∃ σ : Equiv.Perm (Fin r), v ∘ σ = g₀ a := fun a ↦ hg₀_mem a
      choose σ₀ hσ₀ using hpick
      let c : Equiv.Perm (Fin r) → ℝ := fun σ ↦ ∑ a : ι with σ₀ a = σ, c₀ a
      have hc_nn : ∀ σ, 0 ≤ c σ := fun σ ↦ Finset.sum_nonneg fun a _ ↦ hc₀_nn a
      have hc_sum : ∑ σ : Equiv.Perm (Fin r), c σ = 1 := by
        dsimp only [c]
        rw [Finset.sum_fiberwise (s := Finset.univ) σ₀ c₀]
        exact hc₀_sum
      have hu_rep : u = ∑ σ : Equiv.Perm (Fin r), c σ • (v ∘ σ) := by
        rw [← hu_eq]
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Finset.sum_mul]
        rw [← Finset.sum_fiberwise (s := Finset.univ) σ₀ (fun a ↦ c₀ a * g₀ a j)]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← (Finset.mem_filter.mp ha).2, hσ₀ a]
      let uSeq : ℕ → Fin r → ℝ := fun n ↦
        TauCeti.decSort (∑ σ : Equiv.Perm (Fin r), c σ • ((Real.log ∘ ySeq n) ∘ σ))
      let xSeq : ℕ → Fin r → ℝ := fun n j ↦ Real.exp (uSeq n j)
      have huSeq_lim : Tendsto uSeq atTop (𝓝 u) := by
        refine tendsto_decSort hu_anti ?_
        have hpt : Tendsto (fun n ↦ ∑ σ : Equiv.Perm (Fin r), c σ • ((Real.log ∘ ySeq n) ∘ σ))
            atTop (𝓝 (∑ σ : Equiv.Perm (Fin r), c σ • (v ∘ σ))) := by
          refine tendsto_finsetSum _ fun σ _ ↦ Tendsto.smul tendsto_const_nhds ?_
          exact tendsto_pi_nhds.mpr fun j ↦
            (Real.continuousAt_log (hy_pos' (σ j)).ne').tendsto.comp (hySeq_pi (σ j))
        rwa [← hu_rep] at hpt
      refine ⟨0, xSeq, fun n _ ↦ ?_, tendsto_pi_nhds.mpr fun j ↦ ?_⟩
      · have hx_pos_n : ∀ j, 0 < xSeq n j := fun j ↦ Real.exp_pos _
        have hx_anti_n : Antitone (xSeq n) := fun i j hij ↦
          Real.exp_le_exp.mpr (TauCeti.decSort_antitone _ hij)
        let w : Fin r → ℝ := ∑ σ : Equiv.Perm (Fin r), c σ • ((Real.log ∘ ySeq n) ∘ σ)
        have hu_anti_n : Antitone (uSeq n) := TauCeti.decSort_antitone w
        have hylog_anti : Antitone (Real.log ∘ ySeq n) := fun i j hij ↦
          Real.log_le_log (hySeq_pos n j) (hySeq_anti n hij)
        have hw_pref : ∀ k, TauCeti.prefixSum k (uSeq n) ≤
            TauCeti.prefixSum k (Real.log ∘ ySeq n) := fun k ↦ by
          rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
          rcases le_or_gt k r with hkr | hrk
          · obtain ⟨σw, hσw⟩ : ∃ σ : Equiv.Perm (Fin r), uSeq n = w ∘ σ :=
              TauCeti.decSort_eq_iff_exists_perm.mp
                (TauCeti.decSort_eq_self_of_antitone hu_anti_n)
            let S : Finset (Fin r) :=
              (Finset.univ.filter fun j : Fin r ↦ j.val < k).map σw.toEmbedding
            have hScard : S.card = k := by
              dsimp only [S]
              rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hkr]
            have hS : TauCeti.prefixSum k (uSeq n) = ∑ j ∈ S, w j := by
              rw [TauCeti.prefixSum_def]; dsimp only [S]
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact congr_fun hσw j
            have hw_sum : ∑ j ∈ S, w j =
                ∑ σ : Equiv.Perm (Fin r), c σ * ∑ j ∈ S, ((Real.log ∘ ySeq n) ∘ σ) j := by
              simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_comm
            have hle_y : ∀ σ : Equiv.Perm (Fin r),
                (∑ j ∈ S, ((Real.log ∘ ySeq n) ∘ σ) j) ≤
                  TauCeti.prefixSum k (Real.log ∘ ySeq n) := fun σ ↦ by
              calc ∑ j ∈ S, ((Real.log ∘ ySeq n) ∘ σ) j
                  = ∑ j ∈ S.map σ.toEmbedding, (Real.log ∘ ySeq n) j :=
                      (Finset.sum_map S σ.toEmbedding (Real.log ∘ ySeq n)).symm
                _ ≤ TauCeti.prefixSum (S.map σ.toEmbedding).card
                      (TauCeti.decSort (Real.log ∘ ySeq n)) :=
                      TauCeti.sum_le_prefixSum_decSort _ _
                _ = TauCeti.prefixSum k (Real.log ∘ ySeq n) := by
                      rw [Finset.card_map, hScard, TauCeti.decSort_eq_self_of_antitone hylog_anti]
            rw [TauCeti.prefixSum_def] at hS
            rw [hS, hw_sum]
            calc ∑ σ : Equiv.Perm (Fin r), c σ * ∑ j ∈ S, ((Real.log ∘ ySeq n) ∘ σ) j
                ≤ ∑ σ : Equiv.Perm (Fin r), c σ * TauCeti.prefixSum k (Real.log ∘ ySeq n) :=
                    Finset.sum_le_sum fun σ _ ↦
                      mul_le_mul_of_nonneg_left (hle_y σ) (hc_nn σ)
              _ = ∑ i : Fin r with i.val < k, (Real.log ∘ ySeq n) i := by
                    rw [← Finset.sum_mul, hc_sum, one_mul, TauCeti.prefixSum_def]
          · have hfilter : (Finset.univ.filter fun j : Fin r ↦ j.val < k) = Finset.univ := by
              ext j; simp [lt_trans j.isLt hrk]
            rw [hfilter]; dsimp only [uSeq]
            rw [TauCeti.sum_decSort]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            have hperm_sum : ∀ σ : Equiv.Perm (Fin r),
                ∑ i : Fin r, c σ * (Real.log ∘ ySeq n) (σ i) =
                  c σ * ∑ i : Fin r, (Real.log ∘ ySeq n) i := fun σ ↦ by
              rw [← Finset.mul_sum, Equiv.sum_comp σ (Real.log ∘ ySeq n)]
            have hsum_eq : ∑ i : Fin r, ∑ σ : Equiv.Perm (Fin r),
                c σ * (Real.log ∘ ySeq n) (σ i) = ∑ i : Fin r, (Real.log ∘ ySeq n) i := by
              rw [Finset.sum_comm]
              calc ∑ σ : Equiv.Perm (Fin r), ∑ i : Fin r, c σ * (Real.log ∘ ySeq n) (σ i)
                  = ∑ σ : Equiv.Perm (Fin r), c σ * ∑ i : Fin r, (Real.log ∘ ySeq n) i :=
                      Finset.sum_congr rfl fun σ _ ↦ hperm_sum σ
                _ = ∑ i : Fin r, (Real.log ∘ ySeq n) i := by
                      rw [← Finset.sum_mul, hc_sum, one_mul]
            rw [← Finset.sum_comm] at hsum_eq; exact hsum_eq.le
        have hprod_n : ∏ j : Fin r, xSeq n j = ∏ j : Fin r, ySeq n j := by
          have hsum_eq : ∑ j : Fin r, uSeq n j = ∑ j : Fin r, (Real.log ∘ ySeq n) j := by
            dsimp only [uSeq]
            rw [TauCeti.sum_decSort]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            have hperm_sum : ∀ σ : Equiv.Perm (Fin r),
                ∑ i : Fin r, c σ * (Real.log ∘ ySeq n) (σ i) =
                  c σ * ∑ i : Fin r, (Real.log ∘ ySeq n) i := fun σ ↦ by
              rw [← Finset.mul_sum, Equiv.sum_comp σ (Real.log ∘ ySeq n)]
            calc ∑ σ : Equiv.Perm (Fin r), ∑ i : Fin r, c σ * (Real.log ∘ ySeq n) (σ i)
                = ∑ σ : Equiv.Perm (Fin r), c σ * ∑ i : Fin r, (Real.log ∘ ySeq n) i :=
                    Finset.sum_congr rfl fun σ _ ↦ hperm_sum σ
              _ = ∑ i : Fin r, (Real.log ∘ ySeq n) i := by
                    rw [← Finset.sum_mul, hc_sum, one_mul]
          calc ∏ j : Fin r, xSeq n j
              = Real.exp (∑ j : Fin r, uSeq n j) := (Real.exp_sum _ _).symm
            _ = Real.exp (∑ j : Fin r, (Real.log ∘ ySeq n) j) := by rw [hsum_eq]
            _ = ∏ j : Fin r, ySeq n j := by
                  rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j _ ↦
                    Real.exp_log (hySeq_pos n j)
        refine ⟨hx_anti_n, hx_pos_n, TauCeti.isLogMajorizedBy_iff.mpr
          ⟨hx_anti_n, hySeq_anti n, fun j ↦ (hx_pos_n j).le, fun j ↦ (hySeq_pos n j).le,
            fun k ↦ ?_⟩, hprod_n⟩
        have hle_k := hw_pref k
        rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hle_k
        rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hle_k
        exact hle_k.trans_eq (Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hySeq_pos n j))
      · have h1 : Tendsto (fun n ↦ Real.exp (uSeq n j)) atTop (𝓝 (Real.exp (u j))) :=
          (Real.continuous_exp.tendsto (u j)).comp ((tendsto_pi_nhds.mp huSeq_lim) j)
        have h2 : Real.exp (u j) = x j := by simp [u, Real.exp_log (hx_pos' j)]
        simpa only [xSeq, h2] using h1

end MajorizationBasis

/-! ### 2. Majorization with Integral Average (Theorems 5 and 6) -/

section MajorizationWithIntegralAverage

section Helpers

/-- Reindex the symmetric gauge of a `UnitarilyInvariantSeminorm` on `EuclideanSpace 𝕜 ι` to
`Fin (Fintype.card ι) → ℝ`. -/
theorem exists_isSymmetricGauge_card_forall_map_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι]
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)) :
    ∃ g : Seminorm ℝ (Fin (Fintype.card ι) → ℝ), g.IsSymmetricGauge ∧
      ∀ M : Matrix ι ι 𝕜,
        N M.toEuclideanLin =
          g fun i : Fin (Fintype.card ι) ↦ M.toEuclideanLin.singularValues i := by
  obtain ⟨g₀, hg₀, hmap⟩ := N.exists_isSymmetricGauge_forall_map_eq
  let e : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 ι)) ≃ Fin (Fintype.card ι) :=
    finCongr finrank_euclideanSpace
  refine ⟨g₀.comp (LinearMap.funLeft ℝ ℝ e), hg₀.comp_funLeft e, fun M ↦ ?_⟩
  rw [hmap M.toEuclideanLin, Seminorm.comp_apply]
  congr 1

/-- Every seminorm on `Fin r → ℝ` is continuous. -/
theorem seminorm_fin_continuous {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) : Continuous g := by
  let C : ℝ := ∑ i : Fin r, g (Pi.single i 1)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ apply_nonneg g _
  have hbound : ∀ v : Fin r → ℝ, g v ≤ C * ‖v‖ := fun v ↦ by
    have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum : g (∑ i : Fin r, v i • Pi.single i (1 : ℝ)) ≤
        ∑ i : Fin r, g (v i • Pi.single i (1 : ℝ)) := by
      classical
      induction Finset.univ (α := Fin r) using Finset.induction_on with
      | empty => simp [map_zero]
      | @insert i S hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (map_add_le_add g _ _).trans (add_le_add le_rfl ih)
    calc g v = g (∑ i : Fin r, v i • Pi.single i (1 : ℝ)) := congrArg g hv
      _ ≤ ∑ i : Fin r, g (v i • Pi.single i (1 : ℝ)) := hsum
      _ = ∑ i : Fin r, ‖v i‖ * g (Pi.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul g (v i) _
      _ ≤ ∑ i : Fin r, ‖v‖ * g (Pi.single i 1) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (apply_nonneg g _)
      _ = C * ‖v‖ := by simp only [C, mul_comm ‖v‖, ← Finset.sum_mul]
  refine (LipschitzWith.of_dist_le_mul (K := (⟨C, hC⟩ : ℝ≥0)) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : g x ≤ g (x - y) + g y := by simpa using map_add_le_add g (x - y) y
  have h2 : g y ≤ g (x - y) + g x := by
    have hneg : g (y - x) = g (x - y) := by rw [← neg_sub, map_neg_eq_map]
    simpa [hneg] using map_add_le_add g (y - x) x
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hbound (x - y))

/-- Sorted eigenvalues of `cfc f A` when `A` is Hermitian and `f ≥ 0` on `spectrum ℝ A`. -/
theorem eigenvalues₀_cfc_eq_decSort {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) :
    (Matrix.posSemidef_cfc_of_nonneg hf).isHermitian.eigenvalues₀ =
      TauCeti.decSort (fun i : Fin (Fintype.card ι) ↦ f (hA.eigenvalues₀ i)) := by
  have hB : (cfc f A).PosSemidef := Matrix.posSemidef_cfc_of_nonneg hf
  let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
  have hUU : Matrix.conjTranspose U * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : cfc f A =
      U * Matrix.diagonal (fun i ↦ (f (hA.eigenvalues i) : 𝕜)) * Matrix.conjTranspose U := by
    rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hchar : (cfc f A).charpoly = ∏ i : Fin (Fintype.card ι),
      (Polynomial.X - Polynomial.C (f (hA.eigenvalues₀ i) : 𝕜)) := by
    rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    exact (Fintype.prod_equiv e _ _ fun i ↦ by rw [hA.eigenvalues_apply_equivOfCardEq i]).symm
  have hroots : (cfc f A).charpoly.roots.map RCLike.re =
      Multiset.map (fun i ↦ f (hA.eigenvalues₀ i)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hB.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  obtain ⟨σ, hσ⟩ :=
    TauCeti.exists_perm_decSort (fun i : Fin (Fintype.card ι) ↦ f (hA.eigenvalues₀ i))
  have hperm_ms : Multiset.map (fun i ↦ f (hA.eigenvalues₀ i)) Finset.univ.val =
      Multiset.map (TauCeti.decSort (fun i ↦ f (hA.eigenvalues₀ i))) Finset.univ.val := by
    rw [hσ, ← Multiset.map_map (fun i ↦ f (hA.eigenvalues₀ i)) σ Finset.univ.val,
      Multiset.map_univ_val_equiv]
  rw [hperm_ms, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  exact (List.sortedGE_iff_pairwise.mp
    (TauCeti.decSort_antitone _).sortedGE_ofFn).imp fun h ↦ decide_eq_true h

/-- Evaluation of any unitarily invariant seminorm on `cfc f A` via its symmetric gauge. -/
theorem unitarilyInvariantSeminorm_cfc_eq_gauge {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {g : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)} (hg : g.IsSymmetricGauge)
    (hNg : ∀ M : Matrix ι ι 𝕜,
      N M.toEuclideanLin = g fun i : Fin (Fintype.card ι) ↦ M.toEuclideanLin.singularValues i)
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) :
    N (cfc f A).toEuclideanLin = g (fun i ↦ f (hA.eigenvalues₀ i)) := by
  have hB : (cfc f A).PosSemidef := Matrix.posSemidef_cfc_of_nonneg hf
  rw [hNg (cfc f A)]
  have hsing : (fun i : Fin (Fintype.card ι) ↦ (cfc f A).toEuclideanLin.singularValues i) =
      TauCeti.decSort (fun i ↦ f (hA.eigenvalues₀ i)) := by
    ext i
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hB i, eigenvalues₀_cfc_eq_decSort hA hf]
  obtain ⟨σ, hσ⟩ :=
    TauCeti.exists_perm_decSort (fun i : Fin (Fintype.card ι) ↦ f (hA.eigenvalues₀ i))
  rw [hsing, hσ, hg.map_comp_perm]

/-- Evaluation of the Ky Fan `k`-seminorm on `cfc f A` when `f` is nonnegative and monotone on
`spectrum ℝ A`. -/
theorem kyFan_cfc_eq_sum_filter {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (k : ℕ) {f : ℝ → ℝ}
    (hf_nn : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) (hf_mono : Monotone f) :
    TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) k
        (cfc f A).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι) with j.val < k, f (hA.eigenvalues₀ j) := by
  have hB : (cfc f A).PosSemidef := Matrix.posSemidef_cfc_of_nonneg hf_nn
  rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, LinearMap.kyFanSum_def]
  have hanti : Antitone (fun i : Fin (Fintype.card ι) ↦ f (hA.eigenvalues₀ i)) :=
    fun i j hij ↦ hf_mono (hA.eigenvalues₀_antitone hij)
  have hdec : (Matrix.posSemidef_cfc_of_nonneg hf_nn).isHermitian.eigenvalues₀ =
      fun i ↦ f (hA.eigenvalues₀ i) := by
    rw [eigenvalues₀_cfc_eq_decSort hA hf_nn, TauCeti.decSort_eq_self_of_antitone hanti]
  rcases le_or_gt k (Fintype.card ι) with hkr | hrk
  · rw [← Fin.sum_univ_eq_sum_range _ k]
    have hmap : (∑ j : Fin (Fintype.card ι) with j.val < k, f (hA.eigenvalues₀ j)) =
        ∑ i : Fin k, f (hA.eigenvalues₀ (Fin.castLE hkr i)) := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
        (fun _ _ ↦ rfl)
      intro i _; exact ⟨Fin.castLE hkr i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    rw [hmap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < Fintype.card ι := lt_of_lt_of_le i.isLt hkr
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hB ⟨i.val, hi⟩, hdec]; rfl
  · have hfilter : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ j.val < k) = Finset.univ := by
      ext j; simp [lt_trans j.isLt hrk]
    rw [hfilter, ← Finset.sum_range_add_sum_Ico _ hrk.le]
    have hzero : ∑ j ∈ Finset.Ico (Fintype.card ι) k, (cfc f A).toEuclideanLin.singularValues j =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ge : Fintype.card ι ≤ j := (Finset.mem_Ico.mp hj).1
      exact LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace] using hj_ge)
    rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range _ (Fintype.card ι)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hB j, hdec]

/-- Evaluation of the nuclear seminorm (`kyFan (Fintype.card ι)`) on `cfc f A` when `f ≥ 0` on
`spectrum ℝ A`. -/
theorem nuclear_cfc_eq_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ} (hf_nn : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)
        (cfc f A).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι), f (hA.eigenvalues₀ j) := by
  have hB : (cfc f A).PosSemidef := Matrix.posSemidef_cfc_of_nonneg hf_nn
  rw [← (cfc f A).toEuclideanLin.kyFanSum_eq_nuclear (k := Fintype.card ι)
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace),
    LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range]
  have h2 : ∑ j : Fin (Fintype.card ι), (cfc f A).toEuclideanLin.singularValues j =
      ∑ j : Fin (Fintype.card ι), TauCeti.decSort (fun i ↦ f (hA.eigenvalues₀ i)) j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hB j,
        eigenvalues₀_cfc_eq_decSort hA hf_nn]
  rw [h2, TauCeti.sum_decSort]

/-- Every sorted eigenvalue of a Hermitian matrix is bounded in absolute value by `‖A‖`. -/
theorem abs_eigenvalues₀_le_norm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i| ≤ ‖A‖ := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← hA.eigenvalues_apply_equivOfCardEq i]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues (e i)

/-- Every sorted eigenvalue of `A` belongs to `spectrum ℝ A`. -/
theorem eigenvalues₀_mem_spectrum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ∈ spectrum ℝ A := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  exact ⟨e i, hA.eigenvalues_apply_equivOfCardEq i⟩

/-- Measurability of `τ ↦ (hD τ).eigenvalues₀` from `AEMeasurable D ν`. -/
theorem aemeasurable_eigenvalues₀_comp {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian) (hD_meas : AEMeasurable D ν) :
    AEMeasurable (fun τ ↦ (hD τ).eigenvalues₀) ν := by
  let g : Matrix ι ι 𝕜 → {M : Matrix ι ι 𝕜 // M.IsHermitian} :=
    fun M ↦ if hM : M.IsHermitian then ⟨M, hM⟩ else ⟨0, Matrix.isHermitian_zero⟩
  have hclosed : IsClosed {M : Matrix ι ι 𝕜 | M.IsHermitian} := by
    simp_rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact isClosed_eq (by fun_prop) continuous_id
  let g₀ : Matrix ι ι 𝕜 → Matrix ι ι 𝕜 :=
    fun M ↦ if M.IsHermitian then M else 0
  have hg₀ : Measurable g₀ :=
    measurable_id.ite hclosed.measurableSet measurable_const
  have hg_sub : Measurable fun M ↦ (⟨g₀ M, by
      dsimp only [g₀]; split_ifs with hM
      · exact hM
      · exact Matrix.isHermitian_zero⟩ : {M : Matrix ι ι 𝕜 // M.IsHermitian}) :=
    hg₀.subtype_mk
  have hg_eq : g = fun M ↦ ⟨g₀ M, by
      dsimp only [g₀]; split_ifs with hM
      · exact hM
      · exact Matrix.isHermitian_zero⟩ := by
    ext M i j; dsimp only [g, g₀]; split_ifs <;> rfl
  have hg : Measurable g := hg_eq ▸ hg_sub
  have heq : (fun τ ↦ (hD τ).eigenvalues₀) = fun τ ↦ (g (D τ)).2.eigenvalues₀ := by
    ext τ i; simp [g, hD τ]
  rw [heq]
  exact Matrix.measurable_eigenvalues₀.comp_aemeasurable (hg.comp_aemeasurable hD_meas)

/-- Coordinate projections of an integrable vector-valued function `Ω → Fin r → ℝ` are
integrable. -/
theorem integrable_coord_of_integrable_pi {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {r : ℕ}
    {f : Ω → Fin r → ℝ} (hf : Integrable f ν) (k : Fin r) :
    Integrable (fun τ ↦ f τ k) ν :=
  hf.norm.mono'
    ((continuous_apply k).measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all ν fun τ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f τ) k)

/-- Integrability of `τ ↦ (hD τ).eigenvalues₀` under uniform norm boundedness on a finite measure
space. -/
theorem integrable_eigenvalues₀_comp {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    Integrable (fun τ ↦ (hD τ).eigenvalues₀) ν := by
  refine Integrable.of_bound (aemeasurable_eigenvalues₀_comp hD hD_meas).aestronglyMeasurable
    (max B 0) (ae_of_all ν fun τ ↦ ?_)
  refine (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mpr fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using
    ((abs_eigenvalues₀_le_norm (hD τ) i).trans (hD_bdd τ)).trans (le_max_left B 0)

/-- Antitonicity of the coordinatewise integral `i ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν`. -/
theorem antitone_integral_eigenvalues₀ {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    Antitone (fun i : Fin (Fintype.card ι) ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν) := by
  have hint := integrable_eigenvalues₀_comp hD hD_meas hD_bdd
  intro i j hij
  exact integral_mono (integrable_coord_of_integrable_pi hint j)
    (integrable_coord_of_integrable_pi hint i) fun τ ↦ (hD τ).eigenvalues₀_antitone hij

/-- Measurability of the block-circulant map `bcirc` on real third-order tensors. -/
theorem measurable_bcirc_real {m n p : ℕ} :
    Measurable (bcirc : Tensor3 m n p ℝ → Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) := by
  refine Measurable.of_eval fun ⟨i, a⟩ ↦ Measurable.of_eval fun ⟨j, b⟩ ↦ ?_
  change Measurable fun C : Tensor3 m n p ℝ ↦ bcirc C (i, a) (j, b)
  simp only [bcirc_apply]
  exact ((continuous_apply (A := fun _ : Fin n ↦ ℝ) b).comp
    ((continuous_apply a).comp (continuous_apply (i - j)))).measurable

end Helpers

/-- Forward direction of **Theorem 5** for Hermitian
matrices over `RCLike 𝕜`: weak majorization against the integral average of `D τ` implies
`‖f(A)‖_N ≤ ∫ ‖f(D τ)‖_N dν` for any non-decreasing convex `f : ℝ → [0, ∞)` and any unitarily
invariant seminorm `N`. -/
theorem weakMajorization_integral_imp {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian)
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.WeaklySubmajorizedBy hA.eigenvalues₀
      (fun i ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_mono : Monotone f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    N (cfc f A).toEuclideanLin ≤ ∫ τ, N (cfc f (D τ)).toEuclideanLin ∂ν := by
  obtain ⟨g, hg, hNg⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hf_conv)
  have hg_cont : Continuous g := seminorm_fin_continuous g
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hA0 : cfc f A = 0 := Subsingleton.elim _ _
    have hD0 : ∀ τ, cfc f (D τ) = 0 := fun τ ↦ Subsingleton.elim _ _
    simp [hA0, hD0, map_zero]
  · have hD_int_vec := integrable_eigenvalues₀_comp hD hD_meas hD_bdd
    have hD_int_coord : ∀ k, Integrable (fun τ ↦ (hD τ).eigenvalues₀ k) ν := fun k ↦
      integrable_coord_of_integrable_pi hD_int_vec k
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hf_cont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right M₀ 0
    have hM : ∀ τ k, |f ((hD τ).eigenvalues₀ k)| ≤ M := fun τ k ↦ by
      rw [abs_of_nonneg (hf_nn _)]
      have hmem : (hD τ).eigenvalues₀ k ∈ Set.Icc (-B) B :=
        abs_le.mp ((abs_eigenvalues₀_le_norm (hD τ) k).trans (hD_bdd τ))
      exact (hM₀ ⟨_, hmem, rfl⟩).trans (le_max_left M₀ 0)
    have hf_meas : AEMeasurable (fun τ ↦ fun k ↦ f ((hD τ).eigenvalues₀ k)) ν :=
      (continuous_pi fun k ↦ hf_cont.comp (continuous_apply k)).measurable.comp_aemeasurable
        (aemeasurable_eigenvalues₀_comp hD hD_meas)
    have hf_int_vec : Integrable (fun τ ↦ fun k ↦ f ((hD τ).eigenvalues₀ k)) ν :=
      Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all ν fun τ ↦
        (pi_norm_le_iff_of_nonneg hM_nn).mpr fun k ↦ by simpa [Real.norm_eq_abs] using hM τ k)
    have hf_int_coord : ∀ k, Integrable (fun τ ↦ f ((hD τ).eigenvalues₀ k)) ν := fun k ↦
      integrable_coord_of_integrable_pi hf_int_vec k
    have hg_int : Integrable (fun τ ↦ g (fun k ↦ f ((hD τ).eigenvalues₀ k))) ν :=
      Integrable.of_bound
        (hg_cont.measurable.comp_aemeasurable hf_meas).aestronglyMeasurable
        (g (fun _ ↦ M)) (ae_of_all ν fun τ ↦ by
          rw [Real.norm_of_nonneg (apply_nonneg g _)]
          exact hg.apply_le_of_abs_le fun k ↦ by simpa [abs_of_nonneg hM_nn] using hM τ k)
    have hstep1 : g (f ∘ hA.eigenvalues₀) ≤
        g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) := by
      have h1 : Antitone (f ∘ hA.eigenvalues₀) :=
        fun _ _ h ↦ hf_mono (hA.eigenvalues₀_antitone h)
      have h2 : Antitone (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) :=
        fun _ _ h ↦ hf_mono (antitone_integral_eigenvalues₀ hD hD_meas hD_bdd h)
      refine hg.apply_le_of_prefixSum_le h1 (fun k ↦ hf_nn _) fun k ↦ ?_
      have hle := TauCeti.weaklySubmajorizedBy_def.mp
        (hmaj.comp_convexOn_mono hf_conv (hf_mono.monotoneOn _)
          (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)) k
      rwa [TauCeti.decSort_eq_self_of_antitone h1, TauCeti.decSort_eq_self_of_antitone h2] at hle
    have hstep2 : g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) ≤
        g (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) := by
      refine hg.apply_le_of_abs_le fun k ↦ ?_
      have hjens : f (∫ τ, (hD τ).eigenvalues₀ k ∂ν) ≤ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν :=
        hf_conv.map_integral_le hf_cont.continuousOn isClosed_univ
          (ae_of_all ν fun _ ↦ Set.mem_univ _) (hD_int_coord k) (hf_int_coord k)
      have hnn1 : 0 ≤ f (∫ τ, (hD τ).eigenvalues₀ k ∂ν) := hf_nn _
      have hnn2 : 0 ≤ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν := integral_nonneg fun τ ↦ hf_nn _
      change |f (∫ τ, (hD τ).eigenvalues₀ k ∂ν)| ≤ |∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν|
      rwa [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have hstep3 : g (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) ≤
        ∫ τ, g (fun k ↦ f ((hD τ).eigenvalues₀ k)) ∂ν := by
      have heval : (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) =
          ∫ τ, (fun k ↦ f ((hD τ).eigenvalues₀ k)) ∂ν := by
        ext k
        simpa only [ContinuousLinearMap.proj_apply] using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) ↦ ℝ)
            k).integral_comp_comm hf_int_vec
      rw [heval]
      exact g.convexOn.map_integral_le hg_cont.continuousOn isClosed_univ
        (ae_of_all ν fun _ ↦ Set.mem_univ _) hf_int_vec hg_int
    calc N (cfc f A).toEuclideanLin
        = g (f ∘ hA.eigenvalues₀) :=
            unitarilyInvariantSeminorm_cfc_eq_gauge N hg hNg hA fun _ _ ↦ hf_nn _
      _ ≤ g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) := hstep1
      _ ≤ g (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) := hstep2
      _ ≤ ∫ τ, g (fun k ↦ f ((hD τ).eigenvalues₀ k)) ∂ν := hstep3
      _ = ∫ τ, N (cfc f (D τ)).toEuclideanLin ∂ν := by
            refine integral_congr_ae (ae_of_all ν fun τ ↦ ?_)
            exact (unitarilyInvariantSeminorm_cfc_eq_gauge (f := f)
              N hg hNg (hD τ) (fun _ _ ↦ hf_nn _)).symm

/-- **Theorem 5** for Hermitian matrices over `RCLike 𝕜`:
weak majorization against the integral average is equivalent to the unitarily invariant norm
inequality for all non-decreasing convex `f : ℝ → [0, ∞)` and all unitarily invariant seminorms. -/
theorem weakMajorization_integral_iff {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian)
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    TauCeti.WeaklySubmajorizedBy hA.eigenvalues₀ (fun i ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν) ↔
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
        (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → Monotone f → (∀ x, 0 ≤ f x) →
        N (cfc f A).toEuclideanLin ≤ ∫ τ, N (cfc f (D τ)).toEuclideanLin ∂ν := by
  refine ⟨fun hmaj N f hf_conv hf_mono hf_nn ↦
    weakMajorization_integral_imp hA hD hD_meas hD_bdd hmaj N hf_conv hf_mono hf_nn, fun h ↦ ?_⟩
  have hanti_D := antitone_integral_eigenvalues₀ hD hD_meas hD_bdd
  rw [TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone hA.eigenvalues₀_antitone,
    TauCeti.decSort_eq_self_of_antitone hanti_D]
  intro k
  let c : ℝ := max ‖A‖ B
  let f : ℝ → ℝ := fun x ↦ max (x + c) 0
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ((convexOn_id convex_univ).add (convexOn_const c convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hf_mono : Monotone f := fun x y hxy ↦ max_le_max_right 0 (by gcongr)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hspec := h (TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 _ _ k) f hf_conv hf_mono hf_nn
  have hA_val : TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι)
      (EuclideanSpace 𝕜 ι) k (cfc f A).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι) with j.val < k, (hA.eigenvalues₀ j + c) := by
    rw [kyFan_cfc_eq_sum_filter hA k (fun _ _ ↦ hf_nn _) hf_mono]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn : 0 ≤ hA.eigenvalues₀ j + c := by
      have h1 := (abs_le.mp (abs_eigenvalues₀_le_norm hA j)).1
      linarith [le_max_left ‖A‖ B]
    exact max_eq_left hnn
  have hD_val : ∀ τ, TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι)
      (EuclideanSpace 𝕜 ι) k (cfc f (D τ)).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι) with j.val < k, ((hD τ).eigenvalues₀ j + c) := fun τ ↦ by
    rw [kyFan_cfc_eq_sum_filter (hD τ) k (fun _ _ ↦ hf_nn _) hf_mono]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn : 0 ≤ (hD τ).eigenvalues₀ j + c := by
      have h1 := (abs_le.mp (abs_eigenvalues₀_le_norm (hD τ) j)).1
      linarith [hD_bdd τ, le_max_right ‖A‖ B]
    exact max_eq_left hnn
  have hD_int_vec := integrable_eigenvalues₀_comp hD hD_meas hD_bdd
  have hD_int_coord : ∀ j, Integrable (fun τ ↦ (hD τ).eigenvalues₀ j) ν := fun j ↦
    integrable_coord_of_integrable_pi hD_int_vec j
  have hD_int : (∫ τ, TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι)
      (EuclideanSpace 𝕜 ι) k (cfc f (D τ)).toEuclideanLin ∂ν) =
      ∑ j : Fin (Fintype.card ι) with j.val < k, ((∫ τ, (hD τ).eigenvalues₀ j ∂ν) + c) := by
    simp_rw [hD_val]
    rw [integral_finsetSum (f := fun j τ ↦ (hD τ).eigenvalues₀ j + c) _
      fun j _ ↦ (hD_int_coord j).add (integrable_const c)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_add (hD_int_coord j) (integrable_const c), integral_const]; simp
  rw [hA_val, hD_int, Finset.sum_add_distrib, Finset.sum_add_distrib] at hspec
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; linarith

/-- Forward direction of **Theorem 6** for Hermitian
matrices over `RCLike 𝕜`: majorization against the integral average of `D τ` implies
`‖f(A)‖_N ≤ ∫ ‖f(D τ)‖_N dν` for any convex `f : ℝ → [0, ∞)` and any unitarily invariant
seminorm `N`. -/
theorem majorization_integral_imp {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian)
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.MajorizedBy hA.eigenvalues₀ (fun i ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_nn : ∀ x, 0 ≤ f x) :
    N (cfc f A).toEuclideanLin ≤ ∫ τ, N (cfc f (D τ)).toEuclideanLin ∂ν := by
  obtain ⟨g, hg, hNg⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hf_conv)
  have hg_cont : Continuous g := seminorm_fin_continuous g
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hA0 : cfc f A = 0 := Subsingleton.elim _ _
    have hD0 : ∀ τ, cfc f (D τ) = 0 := fun τ ↦ Subsingleton.elim _ _
    simp [hA0, hD0, map_zero]
  · have hD_int_vec := integrable_eigenvalues₀_comp hD hD_meas hD_bdd
    have hD_int_coord : ∀ k, Integrable (fun τ ↦ (hD τ).eigenvalues₀ k) ν := fun k ↦
      integrable_coord_of_integrable_pi hD_int_vec k
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hf_cont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right M₀ 0
    have hM : ∀ τ k, |f ((hD τ).eigenvalues₀ k)| ≤ M := fun τ k ↦ by
      rw [abs_of_nonneg (hf_nn _)]
      have hmem : (hD τ).eigenvalues₀ k ∈ Set.Icc (-B) B :=
        abs_le.mp ((abs_eigenvalues₀_le_norm (hD τ) k).trans (hD_bdd τ))
      exact (hM₀ ⟨_, hmem, rfl⟩).trans (le_max_left M₀ 0)
    have hf_meas : AEMeasurable (fun τ ↦ fun k ↦ f ((hD τ).eigenvalues₀ k)) ν :=
      (continuous_pi fun k ↦ hf_cont.comp (continuous_apply k)).measurable.comp_aemeasurable
        (aemeasurable_eigenvalues₀_comp hD hD_meas)
    have hf_int_vec : Integrable (fun τ ↦ fun k ↦ f ((hD τ).eigenvalues₀ k)) ν :=
      Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all ν fun τ ↦
        (pi_norm_le_iff_of_nonneg hM_nn).mpr fun k ↦ by simpa [Real.norm_eq_abs] using hM τ k)
    have hf_int_coord : ∀ k, Integrable (fun τ ↦ f ((hD τ).eigenvalues₀ k)) ν := fun k ↦
      integrable_coord_of_integrable_pi hf_int_vec k
    have hg_int : Integrable (fun τ ↦ g (fun k ↦ f ((hD τ).eigenvalues₀ k))) ν :=
      Integrable.of_bound
        (hg_cont.measurable.comp_aemeasurable hf_meas).aestronglyMeasurable
        (g (fun _ ↦ M)) (ae_of_all ν fun τ ↦ by
          rw [Real.norm_of_nonneg (apply_nonneg g _)]
          exact hg.apply_le_of_abs_le fun k ↦ by simpa [abs_of_nonneg hM_nn] using hM τ k)
    have hstep1 : g (f ∘ hA.eigenvalues₀) ≤
        g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) := by
      have hwm := hmaj.weaklySubmajorizedBy_comp_convexOn hf_conv fun _ ↦ Set.mem_univ _
      obtain ⟨σA, hσA⟩ := TauCeti.exists_perm_decSort (f ∘ hA.eigenvalues₀)
      obtain ⟨σD, hσD⟩ := TauCeti.exists_perm_decSort (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν)
      have hwm' : TauCeti.IsWeaklyMajorizedBy (TauCeti.decSort (f ∘ hA.eigenvalues₀))
          (TauCeti.decSort (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν)) :=
        ⟨TauCeti.decSort_antitone _, TauCeti.decSort_antitone _,
          fun k ↦ by rw [hσA]; exact hf_nn _, fun k ↦ by rw [hσD]; exact hf_nn _,
          fun k ↦ by
            simpa only [TauCeti.decSort_decSort] using TauCeti.weaklySubmajorizedBy_def.mp hwm k⟩
      calc g (f ∘ hA.eigenvalues₀)
          = g (TauCeti.decSort (f ∘ hA.eigenvalues₀)) := by
              rw [hσA, hg.map_comp_perm]
        _ ≤ g (TauCeti.decSort (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν)) :=
              hwm'.apply_le hg
        _ = g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) := by
              rw [hσD, hg.map_comp_perm]
    have hstep2 : g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) ≤
        g (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) := by
      refine hg.apply_le_of_abs_le fun k ↦ ?_
      have hjens : f (∫ τ, (hD τ).eigenvalues₀ k ∂ν) ≤ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν :=
        hf_conv.map_integral_le hf_cont.continuousOn isClosed_univ
          (ae_of_all ν fun _ ↦ Set.mem_univ _) (hD_int_coord k) (hf_int_coord k)
      have hnn1 : 0 ≤ f (∫ τ, (hD τ).eigenvalues₀ k ∂ν) := hf_nn _
      have hnn2 : 0 ≤ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν := integral_nonneg fun τ ↦ hf_nn _
      change |f (∫ τ, (hD τ).eigenvalues₀ k ∂ν)| ≤ |∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν|
      rwa [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have hstep3 : g (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) ≤
        ∫ τ, g (fun k ↦ f ((hD τ).eigenvalues₀ k)) ∂ν := by
      have heval : (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) =
          ∫ τ, (fun k ↦ f ((hD τ).eigenvalues₀ k)) ∂ν := by
        ext k
        simpa only [ContinuousLinearMap.proj_apply] using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) ↦ ℝ)
            k).integral_comp_comm hf_int_vec
      rw [heval]
      exact g.convexOn.map_integral_le hg_cont.continuousOn isClosed_univ
        (ae_of_all ν fun _ ↦ Set.mem_univ _) hf_int_vec hg_int
    calc N (cfc f A).toEuclideanLin
        = g (f ∘ hA.eigenvalues₀) :=
            unitarilyInvariantSeminorm_cfc_eq_gauge N hg hNg hA fun _ _ ↦ hf_nn _
      _ ≤ g (f ∘ fun k ↦ ∫ τ, (hD τ).eigenvalues₀ k ∂ν) := hstep1
      _ ≤ g (fun k ↦ ∫ τ, f ((hD τ).eigenvalues₀ k) ∂ν) := hstep2
      _ ≤ ∫ τ, g (fun k ↦ f ((hD τ).eigenvalues₀ k)) ∂ν := hstep3
      _ = ∫ τ, N (cfc f (D τ)).toEuclideanLin ∂ν := by
            refine integral_congr_ae (ae_of_all ν fun τ ↦ ?_)
            exact (unitarilyInvariantSeminorm_cfc_eq_gauge (f := f)
              N hg hNg (hD τ) (fun _ _ ↦ hf_nn _)).symm

/-- **Theorem 6** for Hermitian matrices over `RCLike 𝕜`:
majorization against the integral average is equivalent to the unitarily invariant norm inequality
for all convex `f : ℝ → [0, ∞)` and all unitarily invariant seminorms. -/
theorem majorization_integral_iff {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).IsHermitian)
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    TauCeti.MajorizedBy hA.eigenvalues₀ (fun i ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν) ↔
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
        (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → (∀ x, 0 ≤ f x) →
        N (cfc f A).toEuclideanLin ≤ ∫ τ, N (cfc f (D τ)).toEuclideanLin ∂ν := by
  refine ⟨fun hmaj N f hf_conv hf_nn ↦
    majorization_integral_imp hA hD hD_meas hD_bdd hmaj N hf_conv hf_nn, fun h ↦ ?_⟩
  have hwm : TauCeti.WeaklySubmajorizedBy hA.eigenvalues₀
      (fun i ↦ ∫ τ, (hD τ).eigenvalues₀ i ∂ν) :=
    (weakMajorization_integral_iff hA hD hD_meas hD_bdd).mpr
      fun N f hf_conv _ hf_nn ↦ h N f hf_conv hf_nn
  refine TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr
    ⟨hwm, le_antisymm hwm.sum_le ?_⟩
  let c : ℝ := max ‖A‖ B
  let f : ℝ → ℝ := fun x ↦ max (c - x) 0
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ((convexOn_const c convex_univ).sub (concaveOn_id convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hspec := h (TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 _ _) f hf_conv hf_nn
  have hA_val : TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 ι)
      (EuclideanSpace 𝕜 ι) (cfc f A).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι), (c - hA.eigenvalues₀ j) := by
    rw [nuclear_cfc_eq_sum hA fun _ _ ↦ hf_nn _]
    refine Finset.sum_congr rfl fun j _ ↦ max_eq_left ?_
    have h1 := (abs_le.mp (abs_eigenvalues₀_le_norm hA j)).2
    linarith [le_max_left ‖A‖ B]
  have hD_val : ∀ τ, TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 ι)
      (EuclideanSpace 𝕜 ι) (cfc f (D τ)).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι), (c - (hD τ).eigenvalues₀ j) := fun τ ↦ by
    rw [nuclear_cfc_eq_sum (hD τ) fun _ _ ↦ hf_nn _]
    refine Finset.sum_congr rfl fun j _ ↦ max_eq_left ?_
    have h1 := (abs_le.mp (abs_eigenvalues₀_le_norm (hD τ) j)).2
    linarith [hD_bdd τ, le_max_right ‖A‖ B]
  have hD_int_vec := integrable_eigenvalues₀_comp hD hD_meas hD_bdd
  have hD_int_coord : ∀ j, Integrable (fun τ ↦ (hD τ).eigenvalues₀ j) ν := fun j ↦
    integrable_coord_of_integrable_pi hD_int_vec j
  have hD_int : (∫ τ, TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 ι)
      (EuclideanSpace 𝕜 ι) (cfc f (D τ)).toEuclideanLin ∂ν) =
      ∑ j : Fin (Fintype.card ι), (c - ∫ τ, (hD τ).eigenvalues₀ j ∂ν) := by
    simp_rw [hD_val]
    rw [integral_finsetSum (f := fun j τ ↦ c - (hD τ).eigenvalues₀ j) _
      fun j _ ↦ (integrable_const c).sub (hD_int_coord j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_sub (integrable_const c) (hD_int_coord j), integral_const]; simp
  rw [hA_val, hD_int, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hspec
  linarith

/-- **Theorem 5** for real symmetric T-product tensors. -/
theorem tWeakMajorization_integral_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p]
    {C : Tensor3 m m p ℝ} (hC : IsTSymm C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTSymm (D τ))
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B) :
    TauCeti.WeaklySubmajorizedBy (tEigenvalues hC)
        (fun i ↦ ∫ τ, tEigenvalues (hD τ) i ∂ν) ↔
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
          (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
        (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → Monotone f → (∀ x, 0 ≤ f x) →
        tUnitarilyInvariantNorm N (tCfc f C) ≤
          ∫ τ, tUnitarilyInvariantNorm N (tCfc f (D τ)) ∂ν := by
  have hC' : (bcirc C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)
  have hD' : ∀ τ, (bcirc (D τ)).IsHermitian := fun τ ↦
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm (D τ)).mp (hD τ))
  have hres := weakMajorization_integral_iff hC' hD'
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hD_bdd
  simp_rw [← bcirc_tCfc] at hres
  change TauCeti.WeaklySubmajorizedBy hC'.eigenvalues₀ (fun i ↦ ∫ τ, (hD' τ).eigenvalues₀ i ∂ν) ↔
    ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
        (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
      (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → Monotone f → (∀ x, 0 ≤ f x) →
      N (bcirc (tCfc f C)).toEuclideanLin ≤
        ∫ τ, N (bcirc (tCfc f (D τ))).toEuclideanLin ∂ν
  exact hres

/-- **Theorem 6** for real symmetric T-product tensors. -/
theorem tMajorization_integral_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p]
    {C : Tensor3 m m p ℝ} (hC : IsTSymm C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTSymm (D τ))
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B) :
    TauCeti.MajorizedBy (tEigenvalues hC)
        (fun i ↦ ∫ τ, tEigenvalues (hD τ) i ∂ν) ↔
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
          (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
        (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → (∀ x, 0 ≤ f x) →
        tUnitarilyInvariantNorm N (tCfc f C) ≤
          ∫ τ, tUnitarilyInvariantNorm N (tCfc f (D τ)) ∂ν := by
  have hC' : (bcirc C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)
  have hD' : ∀ τ, (bcirc (D τ)).IsHermitian := fun τ ↦
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm (D τ)).mp (hD τ))
  have hres := majorization_integral_iff hC' hD'
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hD_bdd
  simp_rw [← bcirc_tCfc] at hres
  change TauCeti.MajorizedBy hC'.eigenvalues₀ (fun i ↦ ∫ τ, (hD' τ).eigenvalues₀ i ∂ν) ↔
    ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
        (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
      (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → (∀ x, 0 ≤ f x) →
      N (bcirc (tCfc f C)).toEuclideanLin ≤
        ∫ τ, N (bcirc (tCfc f (D τ))).toEuclideanLin ∂ν
  exact hres

end MajorizationWithIntegralAverage

end Papers.arxiv_2109_13831
