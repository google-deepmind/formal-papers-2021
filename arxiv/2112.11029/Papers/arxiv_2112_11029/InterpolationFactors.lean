module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_11029.Periodic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Log-Concave Factors, Interlacing Simplices, and Interpolation Bridges

This module develops the general log-concave factor and interlacing-simplex machinery needed for
Section 9 of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész, *A homeomorphism theorem for sums of
translates* (`arXiv:2112.11029v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11029.IsLogConcaveFactor`,
  `Papers.arxiv_2112_11029.IsStrictlyLogConcaveFactor`,
  `Papers.arxiv_2112_11029.isLogConcaveFactor_of_concaveOn_log`,
  `Papers.arxiv_2112_11029.IsLogConcaveFactor.concaveOn_log_Ioo`,
  `Papers.arxiv_2112_11029.IsLogConcaveFactor.isSingularKernel_log_abs`,
  `Papers.arxiv_2112_11029.IsStrictlyLogConcaveFactor.isStrictConcaveKernel_log_abs`:
  log-concave and strictly log-concave factors `L : ℝ → ℝ` on `[0, 1]`, yielding singular and
  strictly concave kernels `t ↦ log (L |t|)` when `L(t) → 0` as `t ↓ 0`.
* `Papers.arxiv_2112_11029.satisfiesPM_log_abs_iff_ae_deriv`: equivalence between `(PM_c)` for
  `t ↦ log (L |t|)` and the a.e. lower bound `c ≤ d/dt log (L(t) / L(1 - t))` on `(0, 1)`
  (`eq:logcbelow`).
* `Papers.arxiv_2112_11029.log_factor_bddBelow_Ico`,
  `Papers.arxiv_2112_11029.log_factor_bddBelow_near_one`: uniform lower bounds for `log (L t)`
  away from `0` when `0 < L 1`.
* `Papers.arxiv_2112_11029.interlacingSimplex`,
  `Papers.arxiv_2112_11029.mem_interlacingSimplex_of_strictMono`,
  `Papers.arxiv_2112_11029.isOpen_interlacingSimplex`,
  `Papers.arxiv_2112_11029.convex_interlacingSimplex`,
  `Papers.arxiv_2112_11029.isFieldFunction_of_range`,
  `Papers.arxiv_2112_11029.fieldOfNodes`,
  `Papers.arxiv_2112_11029.isFieldFunction_fieldOfNodes`,
  `Papers.arxiv_2112_11029.intervalMaxEReal_eq_sumTranslates_of_mem_interlacingSimplex`,
  `Papers.arxiv_2112_11029.intervalMax_eq_of_mem_interlacingSimplex`,
  `Papers.arxiv_2112_11029.regularitySet_eq_interlacingSimplex`,
  `Papers.arxiv_2112_11029.interlacingHomeomorph`: interlacing simplex, node-supported
  external fields, and homeomorphism (`rem:absint`, `eq:mjetak`, `eq:homeoment`).
* `Papers.arxiv_2112_11029.interpolation_of_interlacing_homeomorph`,
  `Papers.arxiv_2112_11029.interpolation_of_homeomorph`,
  `Papers.arxiv_2112_11029.isLocalHomeomorph_domRestrict_of_locally_injOn`: general
  homeomorphism-to-interpolation extraction bridges and invariance-of-domain criterion.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Lagr` (`eq:logcbelow`,
  `rem:absint`, `eq:mjetak`, `eq:homeoment`).

## Formalization Notes

* In `arXiv:2112.11029v3`, Remark 9.5 (`rem:absint`) displays a subscript typo `\xeta_2` in
  `\xeta_0 < y_1 < \xeta_2 < \dots < y_n < \xeta_n`; the intended interlacing condition is
  `η i.castSucc < y i < η i.succ` for all `i : Fin n`.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory

/-! ### Log-concave base factors and `(PM_c)` derivative reformulation -/

/-- A function `L : ℝ → ℝ` is a log-concave factor on `[0, 1]` if `0 ≤ L` on `[0, 1]`, `0 < L`
on `(0, 1)`, and `L(x)^a * L(y)^b ≤ L(a * x + b * y)` for all `x, y ∈ [0, 1]` and `a, b > 0`
with `a + b = 1`. -/
def IsLogConcaveFactor (L : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L t) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ,
      0 < a → 0 < b → a + b = 1 → (L x) ^ a * (L y) ^ b ≤ L (a * x + b * y))

/-- Unapplied unfolding equation for `IsLogConcaveFactor`. -/
theorem isLogConcaveFactor_def :
    IsLogConcaveFactor = fun L : ℝ → ℝ ↦
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L t) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ,
          0 < a → 0 < b → a + b = 1 → (L x) ^ a * (L y) ^ b ≤ L (a * x + b * y)) := by
  rfl

@[simp, grind =]
theorem isLogConcaveFactor_iff (L : ℝ → ℝ) :
    IsLogConcaveFactor L ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L t) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ,
          0 < a → 0 < b → a + b = 1 → (L x) ^ a * (L y) ^ b ≤ L (a * x + b * y)) := by
  rfl

/-- Nonnegativity of a log-concave factor on `[0, 1]`. -/
theorem IsLogConcaveFactor.nonneg_Icc {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ L t :=
  hL.1 t ht

/-- Strict positivity of a log-concave factor on `(0, 1)`. -/
theorem IsLogConcaveFactor.pos_Ioo {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < L t :=
  hL.2.1 t ht

/-- Log-concavity inequality `L(x)^a * L(y)^b ≤ L(a * x + b * y)` on `[0, 1]`. -/
theorem IsLogConcaveFactor.rpow_le {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) {x y a b : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (L x) ^ a * (L y) ^ b ≤ L (a * x + b * y) :=
  hL.2.2 x hx y hy a b ha hb hab

/-- A log-concave factor `L` on `[0, 1]` is strictly log-concave if `log ∘ L` is strictly concave
on `(0, 1)`. -/
def IsStrictlyLogConcaveFactor (L : ℝ → ℝ) : Prop :=
  IsLogConcaveFactor L ∧ StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t))

/-- Unapplied unfolding equation for `IsStrictlyLogConcaveFactor`. -/
theorem isStrictlyLogConcaveFactor_def :
    IsStrictlyLogConcaveFactor = fun L : ℝ → ℝ ↦
      IsLogConcaveFactor L ∧ StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
  rfl

@[simp, grind =]
theorem isStrictlyLogConcaveFactor_iff (L : ℝ → ℝ) :
    IsStrictlyLogConcaveFactor L ↔
      IsLogConcaveFactor L ∧ StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
  rfl

/-- Every strictly log-concave factor is a log-concave factor. -/
theorem IsStrictlyLogConcaveFactor.isLogConcaveFactor {L : ℝ → ℝ}
    (hL : IsStrictlyLogConcaveFactor L) : IsLogConcaveFactor L :=
  hL.1

/-- Strict concavity of `t ↦ log (L t)` on `(0, 1)` for a strictly log-concave factor. -/
theorem IsStrictlyLogConcaveFactor.strictConcaveOn_log_Ioo {L : ℝ → ℝ}
    (hL : IsStrictlyLogConcaveFactor L) :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) :=
  hL.2

/-- For a log-concave factor `L`, `t ↦ log (L t)` is concave on `(0, 1)`. -/
theorem IsLogConcaveFactor.concaveOn_log_Ioo {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    · have hLx : 0 < L x := hL.pos_Ioo hx
      have hLy : 0 < L y := hL.pos_Ioo hy
      have hineq := hL.rpow_le (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)
        hapos hbpos hab
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hLx a)
        (Real.rpow_pos_of_pos hLy b)) hineq
      rwa [Real.log_mul (Real.rpow_pos_of_pos hLx a).ne' (Real.rpow_pos_of_pos hLy b).ne',
        Real.log_rpow hLx, Real.log_rpow hLy] at hlog

/-- Construct `IsLogConcaveFactor L` from nonnegativity on `[0, 1]`, positivity on `(0, 1)`,
concavity of `log ∘ L` on `(0, 1)`, and the endpoint log-concavity bounds at `0` and `1`. -/
theorem isLogConcaveFactor_of_concaveOn_log {L : ℝ → ℝ}
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L t)
    (hconc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)))
    (hlim0 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (L 0) ^ a * (L y) ^ b ≤ L (a * 0 + b * y))
    (hlim1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (L x) ^ a * (L 1) ^ b ≤ L (a * x + b * 1))
    (hlim01 : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (L 0) ^ a * (L 1) ^ b ≤ L (a * 0 + b * 1)) :
    IsLogConcaveFactor L := by
  refine ⟨hnonneg, hpos, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · have h0 := hnonneg 0 hx
      rw [← Real.rpow_add_of_nonneg h0 ha.le hb.le, hab, Real.rpow_one]
      simp [mul_zero, add_zero]
    · rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · exact hlim01 a b ha hb hab
      · exact hlim0 y ⟨hy0, hy1⟩ a b ha hb hab
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simpa only [mul_comm, add_comm] using hlim01 b a hb ha (by linarith)
      · rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · have h1 := hnonneg 1 hy
          rw [← Real.rpow_add_of_nonneg h1 ha.le hb.le, hab, Real.rpow_one,
            show a * 1 + b * 1 = 1 by linarith]
        · simpa only [mul_comm, add_comm] using hlim1 y ⟨hy0, hy1⟩ b a hb ha (by linarith)
    · rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simpa only [mul_comm, add_comm] using hlim0 x ⟨hx0, hx1⟩ b a hb ha (by linarith)
      · rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · exact hlim1 x ⟨hx0, hx1⟩ a b ha hb hab
        · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
          have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
          have hLx : 0 < L x := hpos x hxIoo
          have hLy : 0 < L y := hpos y hyIoo
          have hLcomb : 0 < L (a * x + b * y) :=
            hpos _ (convex_Ioo 0 1 hxIoo hyIoo ha.le hb.le hab)
          have hle := hconc.2 hxIoo hyIoo ha.le hb.le hab
          simp only [smul_eq_mul] at hle
          rw [← Real.log_rpow hLx, ← Real.log_rpow hLy,
            ← Real.log_mul (Real.rpow_pos_of_pos hLx a).ne'
              (Real.rpow_pos_of_pos hLy b).ne'] at hle
          exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hLx a)
            (Real.rpow_pos_of_pos hLy b)) hLcomb).mp hle

private lemma concaveOn_log_abs_Ioo {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) :
    ConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) (fun s ↦ Real.log (L |s|)) ∧
      ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun s ↦ Real.log (L |s|)) := by
  have hpos : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun s ↦ Real.log (L |s|)) :=
    hL.concaveOn_log_Ioo.congr fun s hs ↦ by rw [abs_of_pos hs.1]
  have hneg : ConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) (fun s ↦ Real.log (L |s|)) := by
    have hcomp := hL.concaveOn_log_Ioo.comp_linearMap (-LinearMap.id)
    have hpre : (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
      ext s; simp only [Set.mem_preimage, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_Ioo]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    rw [hpre] at hcomp
    exact hcomp.congr fun s hs ↦ by
      change Real.log (L (-s)) = Real.log (L |s|)
      rw [abs_of_neg hs.2]
  exact ⟨hneg, hpos⟩

/-- For a log-concave factor `L` with `Filter.Tendsto L (𝓝[>] 0) (𝓝 0)`, `t ↦ log (L |t|)` is
a singular kernel function (`IsSingularKernel`). -/
theorem IsLogConcaveFactor.isSingularKernel_log_abs {L : ℝ → ℝ} (hL : IsLogConcaveFactor L)
    (hlim0 : Filter.Tendsto L (𝓝[>] 0) (𝓝 0)) :
    IsSingularKernel (fun t ↦ Real.log (L |t|)) := by
  obtain ⟨hneg, hpos⟩ := concaveOn_log_abs_Ioo hL
  have hlim_pos : Filter.Tendsto L (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hL.pos_Ioo ht)
  have hbot_pos : Filter.Tendsto (fun t ↦ Real.log (L |t|)) (𝓝[>] 0) Filter.atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hlim_pos).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      change Real.log (L t) = Real.log (L |t|)
      rw [abs_of_pos ht.1])
  have hneg_tend : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_pos.mpr ht
  have hbot_neg : Filter.Tendsto (fun t ↦ Real.log (L |t|)) (𝓝[<] 0) Filter.atBot :=
    ((Real.tendsto_log_nhdsGT_zero.comp hlim_pos).comp hneg_tend).congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
      change Real.log (L (-t)) = Real.log (L |t|)
      rw [abs_of_neg ht.2])
  rw [isSingularKernel_iff_tendsto_atBot, isKernelFunction_iff]
  exact ⟨⟨hneg, hpos, ⊥, EReal.tendsto_coe_nhds_bot_iff.mpr hbot_pos,
    EReal.tendsto_coe_nhds_bot_iff.mpr hbot_neg⟩, hbot_pos, hbot_neg⟩

/-- For a strictly log-concave factor `L` with `Filter.Tendsto L (𝓝[>] 0) (𝓝 0)`,
`t ↦ log (L |t|)` is a strictly concave kernel function (`IsStrictConcaveKernel`). -/
theorem IsStrictlyLogConcaveFactor.isStrictConcaveKernel_log_abs {L : ℝ → ℝ}
    (hL : IsStrictlyLogConcaveFactor L) (hlim0 : Filter.Tendsto L (𝓝[>] 0) (𝓝 0)) :
    IsStrictConcaveKernel (fun t ↦ Real.log (L |t|)) := by
  have hsing := hL.isLogConcaveFactor.isSingularKernel_log_abs hlim0
  have hpos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun s ↦ Real.log (L |s|)) :=
    hL.strictConcaveOn_log_Ioo.congr fun s hs ↦ by rw [abs_of_pos hs.1]
  have hneg : StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) (fun s ↦ Real.log (L |s|)) := by
    refine ⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx' : -x ∈ Set.Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
    have hy' : -y ∈ Set.Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hy.2, by linarith [hy.1]⟩
    have hlt := hL.strictConcaveOn_log_Ioo.2 hx' hy' (neg_injective.ne hxy) ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    have hneg_comb : a * x + b * y < 0 := by nlinarith [hx.2, hy.2]
    rw [abs_of_neg hx.2, abs_of_neg hy.2, abs_of_neg hneg_comb]
    simpa only [show a * (-x) + b * (-y) = -(a * x + b * y) by ring] using hlt
  exact (isStrictConcaveKernel_iff _).mpr ⟨hsing.isKernelFunction, hneg, hpos⟩

/-- For a log-concave factor `L` with `Filter.Tendsto L (𝓝[>] 0) (𝓝 0)`, periodized
`c`-monotonicity `SatisfiesPM c (fun s ↦ Real.log (L |s|))` is equivalent to the a.e. lower
bound `c ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t` on `(0, 1)` (`eq:logcbelow`). -/
theorem satisfiesPM_log_abs_iff_ae_deriv {c : ℝ} {L : ℝ → ℝ} (hL : IsLogConcaveFactor L)
    (hlim0 : Filter.Tendsto L (𝓝[>] 0) (𝓝 0)) :
    SatisfiesPM c (fun s ↦ Real.log (L |s|)) ↔
      ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.Ioo (0 : ℝ) 1 → c ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t := by
  let K : ℝ → ℝ := fun s ↦ Real.log (L |s|)
  have hsing := hL.isSingularKernel_log_abs hlim0
  have hker : IsKernelFunction K := hsing.isKernelFunction
  have hae_pos := ae_differentiableAt_of_concaveOn_Ioo hker.concaveOn_Ioo_pos
  have hae_neg :=
    (MeasureTheory.measurePreserving_sub_right
      MeasureTheory.volume (1 : ℝ)).quasiMeasurePreserving.ae
        (ae_differentiableAt_of_concaveOn_Ioo hker.concaveOn_Ioo_neg)
  have hae_deriv_eq : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      deriv (fun s ↦ Real.log (L s / L (1 - s))) t = deriv K t - deriv K (t - 1) := by
    filter_upwards [hae_pos, hae_neg] with t hdp hdn ht
    have htm1 : t - 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd1 : DifferentiableAt ℝ K t := hdp ht
    have hd2 : DifferentiableAt ℝ K (t - 1) := hdn htm1
    have hd1' : HasDerivAt (fun s ↦ Real.log (L s)) (deriv K t) t := by
      have hev : K =ᶠ[𝓝 t] fun s ↦ Real.log (L s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        change Real.log (L |s|) = Real.log (L s)
        rw [abs_of_pos hs.1]
      exact hd1.hasDerivAt.congr_of_eventuallyEq hev.symm
    have hd2' : HasDerivAt (fun s ↦ Real.log (L (1 - s))) (deriv K (t - 1)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
      have hcomp : HasDerivAt (fun s ↦ K (s - 1)) (deriv K (t - 1)) t := by
        simpa [Function.comp_def] using hd2.hasDerivAt.comp t hsub
      have hev : (fun s ↦ K (s - 1)) =ᶠ[𝓝 t] fun s ↦ Real.log (L (1 - s)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        change Real.log (L |s - 1|) = Real.log (L (1 - s))
        rw [abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      exact hcomp.congr_of_eventuallyEq hev.symm
    have hev_div : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t]
        fun s ↦ Real.log (L s) - Real.log (L (1 - s)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hLs : L s ≠ 0 := (hL.pos_Ioo hs).ne'
      have hL1s : L (1 - s) ≠ 0 := (hL.pos_Ioo ⟨by linarith [hs.2], by linarith [hs.1]⟩).ne'
      exact Real.log_div hLs hL1s
    exact ((hd1'.sub hd2').congr_of_eventuallyEq hev_div).deriv
  rw [satisfiesPM_iff]
  constructor
  · rintro ⟨_, hae⟩
    filter_upwards [hae, hae_deriv_eq] with t h1 h2 ht
    rw [h2 ht]
    exact h1 ht
  · intro hae
    refine ⟨hker, ?_⟩
    filter_upwards [hae, hae_deriv_eq] with t h1 h2 ht
    rw [← h2 ht]
    exact h1 ht

/-- If `L` is a log-concave factor with `0 < L 1`, then `log ∘ L` is bounded below on `[δ, 1)`
for every `δ ∈ (0, 1)`. -/
theorem log_factor_bddBelow_Ico {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) (hL1 : 0 < L 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B : ℝ, ∀ t ∈ Set.Ico δ 1, B ≤ Real.log (L t) := by
  have hδpos : 0 < L δ := hL.pos_Ioo hδ
  let B : ℝ := min (Real.log (L δ)) (Real.log (L 1))
  refine ⟨B, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · exact min_le_left _ _
  · let b : ℝ := (t - δ) / (1 - δ)
    let a : ℝ := (1 - t) / (1 - δ)
    have hden : 0 < 1 - δ := sub_pos.mpr hδ.2
    have ha : 0 < a := div_pos (sub_pos.mpr ht.2) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hgt) hden
    have hab : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hcomb : a * δ + b * 1 = t := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    have hineq := hL.rpow_le (Set.Ioo_subset_Icc_self hδ) ⟨zero_le_one, le_rfl⟩
      ha hb hab
    rw [hcomb] at hineq
    have hLt_pos : 0 < L t := hL.pos_Ioo ⟨hδ.1.trans hgt, ht.2⟩
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hδpos a)
      (Real.rpow_pos_of_pos hL1 b)) hineq
    rw [Real.log_mul (Real.rpow_pos_of_pos hδpos a).ne' (Real.rpow_pos_of_pos hL1 b).ne',
      Real.log_rpow hδpos, Real.log_rpow hL1] at hlog
    have hB1 : B ≤ Real.log (L δ) := min_le_left _ _
    have hB2 : B ≤ Real.log (L 1) := min_le_right _ _
    have hcomb_B : a * B + b * B = B := by linear_combination B * hab
    nlinarith [mul_le_mul_of_nonneg_left hB1 ha.le, mul_le_mul_of_nonneg_left hB2 hb.le]

/-- If `L` is a log-concave factor with `0 < L 1`, then `log ∘ L` is bounded below on `[1/2, 1)`. -/
theorem log_factor_bddBelow_near_one {L : ℝ → ℝ} (hL : IsLogConcaveFactor L) (hL1 : 0 < L 1) :
    ∃ B : ℝ, ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, B ≤ Real.log (L t) :=
  log_factor_bddBelow_Ico hL hL1 ⟨by norm_num, by norm_num⟩

/-! ### Remark 9.5 (`rem:absint`): Interlacing simplex and regularity set identification -/

/-- The interlacing simplex `S_{(η₀, ..., η_n)} = {y ∈ S_n | ∀ i, η_i < y_i < η_{i+1}}`. -/
def interlacingSimplex {n : ℕ} (η : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {y ∈ openSimplex n | ∀ i : Fin n, η i.castSucc < y i ∧ y i < η i.succ}

/-- Unapplied unfolding equation for `interlacingSimplex`. -/
theorem interlacingSimplex_def {n : ℕ} :
    interlacingSimplex (n := n) = fun η ↦
      {y ∈ openSimplex n | ∀ i : Fin n, η i.castSucc < y i ∧ y i < η i.succ} := by
  rfl

@[simp, grind =]
theorem mem_interlacingSimplex_iff {n : ℕ} {η : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    y ∈ interlacingSimplex η ↔
      y ∈ openSimplex n ∧ ∀ i : Fin n, η i.castSucc < y i ∧ y i < η i.succ := by
  rfl

/-- If `0 ≤ η 0`, `StrictMono η`, and `η (Fin.last n) ≤ 1`, then the interlacing inequalities
`η i.castSucc < y i < η i.succ` automatically imply `y ∈ openSimplex n`. -/
theorem mem_interlacingSimplex_of_strictMono {n : ℕ} {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0)
    (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, η i.castSucc < y i ∧ y i < η i.succ) : y ∈ interlacingSimplex η := by
  refine (mem_interlacingSimplex_iff).mpr ⟨(mem_openSimplex_iff).mpr ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩, hy⟩
  · exact (hη0.trans (hη.monotone (Fin.zero_le i.castSucc))).trans_lt (hy i).1
  · exact (hy i).2.trans_le ((hη.monotone (Fin.le_last i.succ)).trans hηn)
  · intro i j hij
    exact (hy i).2.trans_le
      ((hη.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)

/-- `interlacingSimplex η` is open in `Fin n → ℝ`. -/
theorem isOpen_interlacingSimplex {n : ℕ} (η : Fin (n + 1) → ℝ) :
    IsOpen (interlacingSimplex η) := by
  have heq : interlacingSimplex η =
      openSimplex n ∩ ⋂ i : Fin n,
        (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ioo (η i.castSucc) (η i.succ) := by
    ext y; simp [mem_interlacingSimplex_iff]
  rw [heq]
  exact (isOpen_openSimplex n).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i))

/-- `interlacingSimplex η` is convex in `Fin n → ℝ`. -/
theorem convex_interlacingSimplex {n : ℕ} (η : Fin (n + 1) → ℝ) :
    Convex ℝ (interlacingSimplex η) := by
  intro x hx y hy a b ha hb hab
  refine (mem_interlacingSimplex_iff).mpr
    ⟨convex_openSimplex n hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
  exact convex_Ioo (η i.castSucc) (η i.succ) (hx.2 i) (hy.2 i) ha hb hab

/-- Any function `J : ℝ → EReal` bounded above on `[0, 1]` and finite on `Set.range η` (for
`0 ≤ η 0`, `StrictMono η`, `η (Fin.last n) ≤ 1`) with `η (Fin.last n) - η 0 < 1` (so not both
`0` and `1` lie in `Set.range η`) is an external `n`-field function. -/
theorem isFieldFunction_of_range {n : ℕ} {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0)
    (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1) (hgap : η (Fin.last n) - η 0 < 1)
    {J : ℝ → EReal} (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal))
    (hfin : ∀ j : Fin (n + 1), J (η j) ≠ ⊥) : IsFieldFunction n J := by
  classical
  refine (isFieldFunction_iff n J).mpr ⟨hbdd, ?_⟩
  have hη_mem : ∀ j : Fin (n + 1), η j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨hη0.trans (hη.monotone (Fin.zero_le j)), (hη.monotone (Fin.le_last j)).trans hηn⟩
  by_cases h0_hit : η 0 = 0
  · refine Or.inr ⟨⟨(Finset.univ.erase (0 : Fin (n + 1))).image η, fun t ht ↦ ?_, ?_⟩,
      Or.inl (h0_hit ▸ hfin 0)⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hj0 : 0 < j := Fin.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      exact ⟨⟨h0_hit ▸ hη hj0, (hη.monotone (Fin.le_last j)).trans_lt (by linarith)⟩, hfin j⟩
    · rw [Finset.card_image_of_injective _ hη.injective,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Nat.add_sub_cancel]
  · by_cases h1_hit : η (Fin.last n) = 1
    · refine Or.inr ⟨⟨(Finset.univ.erase (Fin.last n)).image η, fun t ht ↦ ?_, ?_⟩,
        Or.inr (h1_hit ▸ hfin (Fin.last n))⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
        have hjn : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) (Finset.mem_erase.mp hj).1
        exact ⟨⟨(lt_of_le_of_ne hη0 (Ne.symm h0_hit)).trans_le (hη.monotone (Fin.zero_le j)),
          h1_hit ▸ hη hjn⟩, hfin j⟩
      · rw [Finset.card_image_of_injective _ hη.injective,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Nat.add_sub_cancel]
    · refine Or.inl ⟨Finset.univ.image η, fun t ht ↦ ?_, ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact ⟨⟨(lt_of_le_of_ne hη0 (Ne.symm h0_hit)).trans_le (hη.monotone (Fin.zero_le j)),
          (hη.monotone (Fin.le_last j)).trans_lt (lt_of_le_of_ne hηn h1_hit)⟩, hfin j⟩
      · rw [Finset.card_image_of_injective _ hη.injective, Finset.card_fin]

/-- Concrete zero-on-nodes external field `fieldOfNodes η` equal to `0` on `Set.range η` and `⊥`
on `ℝ \ Set.range η`. -/
noncomputable def fieldOfNodes {n : ℕ} (η : Fin (n + 1) → ℝ) (t : ℝ) : EReal :=
  if t ∈ Set.range η then (0 : EReal) else ⊥

/-- Unapplied unfolding equation for `fieldOfNodes`. -/
theorem fieldOfNodes_def {n : ℕ} :
    fieldOfNodes (n := n) = fun η t ↦ if t ∈ Set.range η then (0 : EReal) else ⊥ := by
  rfl

@[simp, grind =]
theorem fieldOfNodes_apply {n : ℕ} (η : Fin (n + 1) → ℝ) (t : ℝ) :
    fieldOfNodes η t = if t ∈ Set.range η then (0 : EReal) else ⊥ := by
  rfl

/-- `fieldOfNodes η` is an external `n`-field function whenever `0 ≤ η 0`, `StrictMono η`,
`η (Fin.last n) ≤ 1`, and `η (Fin.last n) - η 0 < 1`. -/
theorem isFieldFunction_fieldOfNodes {n : ℕ} {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0)
    (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1) (hgap : η (Fin.last n) - η 0 < 1) :
    IsFieldFunction n (fieldOfNodes η) := by
  classical
  refine isFieldFunction_of_range hη0 hη hηn hgap ⟨0, fun t _ ↦ ?_⟩ fun j ↦ ?_
  · rw [fieldOfNodes_apply]; split_ifs <;> simp
  · rw [fieldOfNodes_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨j, rfl⟩ h]
    exact EReal.zero_ne_bot

private lemma η_mem_relIntIcc_nodeInterval {n : ℕ} {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0)
    (hηn : η (Fin.last n) ≤ 1) {y : Fin n → ℝ} (hy : y ∈ interlacingSimplex η)
    (j : Fin (n + 1)) : η j ∈ relIntIcc (nodeInterval y j) := by
  rw [relIntIcc_nodeInterval_eq hy.1 j, Set.mem_ofPred_eq, mem_nodeInterval_iff]
  have hleft : (extNode y j.castSucc = 0 ∧ 0 ≤ η j) ∨ extNode y j.castSucc < η j := by
    by_cases hj0 : j.1 = 0
    · have hcs : j.castSucc = 0 := Fin.ext hj0
      have hj_eq : j = 0 := Fin.ext hj0
      exact Or.inl ⟨by rw [hcs, extNode_zero], hj_eq ▸ hη0⟩
    · right
      let i : Fin n := ⟨j.1 - 1, by omega⟩
      have hcs : j.castSucc = i.castSucc.succ := Fin.ext (by simp [i]; omega)
      have hisucc : i.succ = j := Fin.ext (by simp [i]; omega)
      rw [hcs, extNode_succ_castSucc]
      simpa [hisucc] using (hy.2 i).2
  have hright : (extNode y j.succ = 1 ∧ η j ≤ 1) ∨ η j < extNode y j.succ := by
    by_cases hjn : j.1 = n
    · have hsc : j.succ = Fin.last (n + 1) := Fin.ext (by simp [hjn])
      have hj_eq : j = Fin.last n := Fin.ext hjn
      exact Or.inl ⟨by rw [hsc, extNode_last], hj_eq ▸ hηn⟩
    · right
      let i : Fin n := ⟨j.1, by omega⟩
      have hsc : j.succ = i.castSucc.succ := Fin.ext (by simp [i])
      have hics : i.castSucc = j := Fin.ext rfl
      rw [hsc, extNode_succ_castSucc]
      simpa [hics] using (hy.2 i).1
  refine ⟨⟨?_, ?_⟩, fun ha ↦ ?_, fun hb ↦ ?_⟩
  · rcases hleft with ⟨h0, hge⟩ | hlt <;> linarith
  · rcases hright with ⟨h1, hle⟩ | hlt <;> linarith
  · rcases hleft with ⟨h0, _⟩ | hlt
    · linarith
    · exact hlt
  · rcases hright with ⟨h1, _⟩ | hlt
    · linarith
    · exact hlt

/-- Remark 9.5 (`eq:mjetak`): for `y ∈ interlacingSimplex η`, if `J = ⊥` on `[0, 1] \ Set.range η`
and `J(η j)` is finite, then `intervalMaxEReal K J y j = sumTranslates K J y (η j)`. -/
theorem intervalMaxEReal_eq_sumTranslates_of_mem_interlacingSimplex {n : ℕ} {K : Fin n → ℝ → ℝ}
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hηn : η (Fin.last n) ≤ 1)
    {J : ℝ → EReal} (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    {y : Fin n → ℝ} (hy : y ∈ interlacingSimplex η) (j : Fin (n + 1)) :
    intervalMaxEReal K J y j = sumTranslates K J y (η j) := by
  have hyc := openSimplex_subset_closedSimplex n hy.1
  have hη_mem : η j ∈ nodeInterval y j :=
    relIntIcc_subset _ (η_mem_relIntIcc_nodeInterval hη0 hηn hy j)
  rw [intervalMaxEReal_apply]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨η j, hη_mem, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  by_cases htr : t ∈ Set.range η
  · obtain ⟨k, rfl⟩ := htr
    by_cases hkj : k = j
    · rw [hkj]
    · exfalso
      obtain ⟨hge, hle⟩ := mem_nodeInterval_iff.mp ht
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hlt' : k.1 < j.1 := hlt
        let i : Fin n := ⟨k.1, Nat.lt_of_lt_of_le hlt' (Nat.lt_succ_iff.mp j.2)⟩
        have h1 : (η k : ℝ) < y i := by simpa [i] using (hy.2 i).1
        have h2 : extNode y i.castSucc.succ ≤ extNode y j.castSucc :=
          (strictMono_extNode hy.1).monotone
            (Fin.le_iff_val_le_val.mpr (by simp [i]; omega))
        rw [extNode_succ_castSucc] at h2
        linarith
      · have hgt' : j.1 < k.1 := hgt
        let i : Fin n := ⟨k.1 - 1, by omega⟩
        have h1 : (y i : ℝ) < η k := by
          simpa [show i.succ = k from Fin.ext (by simp [i]; omega)] using (hy.2 i).2
        have h2 : extNode y j.succ ≤ extNode y i.castSucc.succ :=
          (strictMono_extNode hy.1).monotone
            (Fin.le_iff_val_le_val.mpr (by simp [i]; omega))
        rw [extNode_succ_castSucc] at h2
        linarith
  · have htJ : J t = ⊥ := hJ_bot t ⟨nodeInterval_subset_Icc hyc j ht, htr⟩
    rw [sumTranslates_apply, htJ, EReal.bot_add]
    exact bot_le

/-- Real-valued version of `intervalMaxEReal_eq_sumTranslates_of_mem_interlacingSimplex`. -/
theorem intervalMax_eq_of_mem_interlacingSimplex {n : ℕ} {K : Fin n → ℝ → ℝ}
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {J : ℝ → EReal} (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    (hJ_ne_top : ∀ j, J (η j) ≠ ⊤) (hJ_ne_bot : ∀ j, J (η j) ≠ ⊥)
    {y : Fin n → ℝ} (hy : y ∈ interlacingSimplex η) (j : Fin (n + 1)) :
    intervalMax K J y j = (J (η j)).toReal + ∑ i : Fin n, K i (η j - y i) := by
  have hη_mem : η j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hη0.trans (hη.monotone (Fin.zero_le j)), (hη.monotone (Fin.le_last j)).trans hηn⟩
  have hy_Ioo := (mem_openSimplex_iff.mp hy.1).1
  have hmem : ∀ i : Fin n, η j - y i ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hy_Ioo i).2, hη_mem.1], by linarith [(hy_Ioo i).1, hη_mem.2]⟩
  have hne : ∀ i : Fin n, η j ≠ y i := fun i heq ↦
    not_mem_relIntIcc_nodeInterval_node hy.1 j i
      (heq ▸ η_mem_relIntIcc_nodeInterval hη0 hηn hy j)
  rw [intervalMax_apply, intervalMaxEReal_eq_sumTranslates_of_mem_interlacingSimplex hη0 hηn
    hJ_bot hy j, sumTranslates_apply, pureSumTranslates_eq_coe_of_sub_mem_Ioo hmem hne,
    ← EReal.coe_toReal (hJ_ne_top j) (hJ_ne_bot j), ← EReal.coe_add, EReal.toReal_coe]
  simp

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin (n + 1) → Fin (n + 1)} (hf : StrictMono f)
    (j : Fin (n + 1)) : f j = j := by
  have le_id : ∀ {g : Fin (n + 1) → Fin (n + 1)}, StrictMono g → ∀ k, k ≤ g k := by
    intro g hg k
    induction k using Fin.inductionOn with
    | zero => exact Fin.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hg (Fin.castSucc_lt_succ)))
  have hrev : StrictMono (fun k ↦ Fin.rev (f (Fin.rev k))) :=
    fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  have h2 : f j ≤ j := by simpa [Fin.rev_le_rev] using le_id hrev (Fin.rev j)
  exact le_antisymm h2 (le_id hf j)

/-- For singular kernels `K` and an external field `J` supported on `Set.range η` (`J = ⊥` on
`[0, 1] \ Set.range η` and finite on `Set.range η`), `regularitySet K J` equals
`interlacingSimplex η` (`rem:absint`). -/
theorem regularitySet_eq_interlacingSimplex {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0)
    (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1) {J : ℝ → EReal}
    (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    (hJ_ne_bot : ∀ j : Fin (n + 1), J (η j) ≠ ⊥) :
    regularitySet K J = interlacingSimplex η := by
  ext y
  rw [mem_regularitySet_iff, mem_interlacingSimplex_iff]
  constructor
  · rintro ⟨hy, hm⟩
    refine ⟨hy, fun i ↦ ?_⟩
    have hη_count : ∀ j : Fin (n + 1), ∃ k : Fin (n + 1), η k ∈ relIntIcc (nodeInterval y j) := by
      intro j
      have hne_bot := hm j
      rw [ne_eq, intervalMaxEReal_eq_bot_iff_relIntIcc_subset hK J hy j] at hne_bot
      obtain ⟨t, ht_rel, ht_not⟩ := Set.not_subset.mp hne_bot
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
        nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy) j
          (relIntIcc_subset _ ht_rel)
      have htr : t ∈ Set.range η := by
        by_contra hntr
        exact ht_not (mem_singularitySet_iff.mpr ⟨ht01, hJ_bot t ⟨ht01, hntr⟩⟩)
      obtain ⟨k, rfl⟩ := htr
      exact ⟨k, ht_rel⟩
    choose φ hφ using hη_count
    have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ by_contra fun hne ↦
      (disjoint_relIntIcc_nodeInterval hy hne).le_bot ⟨hφ j₁, heq ▸ hφ j₂⟩
    have hφ_mono : StrictMono φ := fun j₁ j₂ hj ↦ by
      have hle1 := (mem_nodeInterval_iff.mp (relIntIcc_subset _ (hφ j₁))).2
      have hle2 := (mem_nodeInterval_iff.mp (relIntIcc_subset _ (hφ j₂))).1
      have hnode_le := (strictMono_extNode hy).monotone (Fin.succ_le_castSucc_iff.mpr hj)
      exact hη.lt_iff_lt.mp (lt_of_le_of_ne (hle1.trans (hnode_le.trans hle2))
        fun heq ↦ hj.ne (hφ_inj (hη.injective heq)))
    have hφ_id : ∀ j : Fin (n + 1), φ j = j := strictMono_fin_eq_id hφ_mono
    have hrel_i : η i.castSucc ∈ relIntIcc (nodeInterval y i.castSucc) := by
      simpa [hφ_id i.castSucc] using hφ i.castSucc
    have hrel_succ : η i.succ ∈ relIntIcc (nodeInterval y i.succ) := by
      simpa [hφ_id i.succ] using hφ i.succ
    have hnode_i : η i.castSucc ≤ extNode y i.castSucc.succ :=
      (mem_nodeInterval_iff.mp (relIntIcc_subset _ hrel_i)).2
    have hnode_succ : extNode y i.succ.castSucc ≤ η i.succ :=
      (mem_nodeInterval_iff.mp (relIntIcc_subset _ hrel_succ)).1
    rw [extNode_succ_castSucc] at hnode_i
    rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl,
      extNode_succ_castSucc] at hnode_succ
    exact ⟨lt_of_le_of_ne hnode_i fun heq ↦
        not_mem_relIntIcc_nodeInterval_node hy i.castSucc i (heq ▸ hrel_i),
      lt_of_le_of_ne hnode_succ fun heq ↦
        not_mem_relIntIcc_nodeInterval_node hy i.succ i (heq.symm ▸ hrel_succ)⟩
  · rintro ⟨hy, hinter⟩
    refine ⟨hy, fun j hbot ↦ ?_⟩
    rw [intervalMaxEReal_eq_sumTranslates_of_mem_interlacingSimplex hη0 hηn hJ_bot
      ((mem_interlacingSimplex_iff).mpr ⟨hy, hinter⟩) j, sumTranslates_apply,
      EReal.add_eq_bot_iff] at hbot
    rcases hbot with hJ | hpure
    · exact hJ_ne_bot j hJ
    · have hη_mem : η j ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hη0.trans (hη.monotone (Fin.zero_le j)), (hη.monotone (Fin.le_last j)).trans hηn⟩
      have hy_Ioo := (mem_openSimplex_iff.mp hy).1
      have hmem : ∀ i : Fin n, η j - y i ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦
        ⟨by linarith [(hy_Ioo i).2, hη_mem.1], by linarith [(hy_Ioo i).1, hη_mem.2]⟩
      have hne : ∀ i : Fin n, η j ≠ y i := fun i heq ↦
        not_mem_relIntIcc_nodeInterval_node hy j i
          (heq ▸ η_mem_relIntIcc_nodeInterval hη0 hηn
            ((mem_interlacingSimplex_iff).mpr ⟨hy, hinter⟩) j)
      rw [pureSumTranslates_eq_coe_of_sub_mem_Ioo hmem hne] at hpure
      exact EReal.coe_ne_bot _ hpure

/-- Under `(PM_c)` with `c > 0`, `diffFun K J` restricts to a global homeomorphism
`interlacingSimplex η ≃ₜ (Fin n → ℝ)` (`eq:homeoment`). -/
noncomputable def interlacingHomeomorph {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    (hJ_ne_bot : ∀ j : Fin (n + 1), J (η j) ≠ ⊥) :
    interlacingSimplex η ≃ₜ (Fin n → ℝ) :=
  (Homeomorph.setCongr
    (regularitySet_eq_interlacingSimplex hK hη0 hη hηn hJ_bot hJ_ne_bot).symm).trans
    (diffFunHomeomorph hc hK hPM hJ)

/-- Unapplied unfolding equation for `interlacingHomeomorph`. -/
theorem interlacingHomeomorph_def {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    (hJ_ne_bot : ∀ j : Fin (n + 1), J (η j) ≠ ⊥) :
    interlacingHomeomorph hc hK hPM hη0 hη hηn hJ hJ_bot hJ_ne_bot =
      (Homeomorph.setCongr
        (regularitySet_eq_interlacingSimplex hK hη0 hη hηn hJ_bot hJ_ne_bot).symm).trans
        (diffFunHomeomorph hc hK hPM hJ) := by
  rfl

@[simp, grind =]
theorem interlacingHomeomorph_apply {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    (hJ_ne_bot : ∀ j : Fin (n + 1), J (η j) ≠ ⊥) (y : interlacingSimplex η) :
    interlacingHomeomorph hc hK hPM hη0 hη hηn hJ hJ_bot hJ_ne_bot y = diffFun K J y.1 := by
  rw [interlacingHomeomorph_def, Homeomorph.trans_apply, diffFunHomeomorph_apply]
  rfl

/-! ### Homeomorphism-to-interpolation bridges and invariance-of-domain helper -/

/-- Extraction of unique `(C, y)` solving `C * ∏ i, L_i |η j - y i| = α j` on
`interlacingSimplex η` directly from a homeomorphism `e : interlacingSimplex η ≃ₜ (Fin n → ℝ)`
evaluating as the log-ratio differences. -/
theorem interpolation_of_interlacing_homeomorph {n : ℕ} {L : Fin n → ℝ → ℝ}
    (hL : ∀ i, IsLogConcaveFactor (L i))
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    (e : interlacingSimplex η ≃ₜ (Fin n → ℝ))
    (he_apply : ∀ (y : interlacingSimplex η) (i : Fin n),
      e y i = (∑ r : Fin n, Real.log (L r |η i.succ - y.1 r|)) -
        ∑ r : Fin n, Real.log (L r |η i.castSucc - y.1 r|))
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1), cy.1 * (∏ i : Fin n, L i |η j - cy.2 i|) = α j := by
  have hη_mem : ∀ j : Fin (n + 1), η j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨hη0.trans (hη.monotone (Fin.zero_le j)), (hη.monotone (Fin.le_last j)).trans hηn⟩
  have hpos_factor : ∀ {y : Fin n → ℝ}, y ∈ interlacingSimplex η →
      ∀ (j : Fin (n + 1)) (i : Fin n), 0 < L i |η j - y i| := by
    intro y hy j i
    have hy_Ioo := (mem_openSimplex_iff.mp hy.1).1
    have hne_y : η j ≠ y i := fun heq ↦
      not_mem_relIntIcc_nodeInterval_node hy.1 j i
        (heq ▸ η_mem_relIntIcc_nodeInterval hη0 hηn hy j)
    have hsub_pos : 0 < |η j - y i| := abs_pos.mpr (sub_ne_zero.mpr hne_y)
    have hsub_lt1 : |η j - y i| < 1 := abs_lt.mpr
      ⟨by linarith [(hy_Ioo i).2, (hη_mem j).1], by linarith [(hy_Ioo i).1, (hη_mem j).2]⟩
    exact (hL i).pos_Ioo ⟨hsub_pos, hsub_lt1⟩
  let d : Fin n → ℝ := fun i ↦ Real.log (α i.succ / α i.castSucc)
  let x := e.symm d
  have hx_int : x.1 ∈ interlacingSimplex η := x.2
  have hx_diff : e x = d := e.apply_symm_apply d
  let G₁ : Fin (n + 1) → ℝ := fun j ↦ ∏ i : Fin n, L i |η j - x.1 i|
  have hG₁_pos : ∀ j, 0 < G₁ j := fun j ↦
    Finset.prod_pos fun i _ ↦ hpos_factor hx_int j i
  have hratio : ∀ j : Fin (n + 1), G₁ j / G₁ 0 = α j / α 0 := by
    intro j
    induction j using Fin.inductionOn with
    | zero => rw [div_self (hG₁_pos 0).ne', div_self (hα 0).ne']
    | succ i ih =>
      have hdi := (congrArg (fun v ↦ v i) hx_diff).symm.trans (he_apply x i)
      rw [← Real.log_prod (fun r _ ↦ (hpos_factor hx_int i.succ r).ne'),
        ← Real.log_prod (fun r _ ↦ (hpos_factor hx_int i.castSucc r).ne'),
        ← Real.log_div (hG₁_pos i.succ).ne' (hG₁_pos i.castSucc).ne'] at hdi
      have hstep := Real.log_injOn_pos (div_pos (hG₁_pos i.succ) (hG₁_pos i.castSucc))
        (div_pos (hα i.succ) (hα i.castSucc)) hdi.symm
      calc G₁ i.succ / G₁ 0 = (G₁ i.succ / G₁ i.castSucc) * (G₁ i.castSucc / G₁ 0) := by
            field_simp [(hG₁_pos i.castSucc).ne', (hG₁_pos 0).ne']
        _ = (α i.succ / α i.castSucc) * (α i.castSucc / α 0) := by rw [hstep, ih]
        _ = α i.succ / α 0 := by field_simp [(hα i.castSucc).ne', (hα 0).ne']
  let C : ℝ := α 0 / G₁ 0
  refine ⟨(C, x.1), ⟨div_pos (hα 0) (hG₁_pos 0), hx_int.2, fun j ↦ ?_⟩, ?_⟩
  · change C * G₁ j = α j
    calc C * G₁ j = α 0 * (G₁ j / G₁ 0) := by dsimp [C]; ring
      _ = α 0 * (α j / α 0) := by rw [hratio j]
      _ = α j := by field_simp [(hα 0).ne']
  · rintro ⟨C', y'⟩ ⟨hC'_pos, hy'_int, heq'⟩
    have hy'_mem : y' ∈ interlacingSimplex η :=
      mem_interlacingSimplex_of_strictMono hη0 hη hηn hy'_int
    have hy'_eq : (⟨y', hy'_mem⟩ : interlacingSimplex η) = x := by
      apply e.injective
      rw [hx_diff]
      ext i
      rw [he_apply ⟨y', hy'_mem⟩ i,
        ← Real.log_prod (fun r _ ↦ (hpos_factor hy'_mem i.succ r).ne'),
        ← Real.log_prod (fun r _ ↦ (hpos_factor hy'_mem i.castSucc r).ne')]
      have hp1 : 0 < ∏ k : Fin n, L k |η i.succ - y' k| := by
        have := heq' i.succ; nlinarith [hα i.succ, hC'_pos]
      have hp0 : 0 < ∏ k : Fin n, L k |η i.castSucc - y' k| := by
        have := heq' i.castSucc; nlinarith [hα i.castSucc, hC'_pos]
      rw [← Real.log_div hp1.ne' hp0.ne']
      congr 1
      calc (∏ k : Fin n, L k |η i.succ - y' k|) / (∏ k : Fin n, L k |η i.castSucc - y' k|)
          = (C' * ∏ k : Fin n, L k |η i.succ - y' k|) /
              (C' * ∏ k : Fin n, L k |η i.castSucc - y' k|) := by
            rw [mul_div_mul_left _ _ hC'_pos.ne']
        _ = α i.succ / α i.castSucc := by rw [heq' i.succ, heq' i.castSucc]
    have hy_eq : y' = x.1 := congrArg Subtype.val hy'_eq
    subst hy_eq
    have h0 := heq' 0
    change C' * G₁ 0 = α 0 at h0
    exact Prod.ext (eq_div_of_mul_eq (hG₁_pos 0).ne' h0) rfl

/-- Shared interpolation bridge: given `K_i = log (L_i |·|)` with `IsSingularKernel (K i)` and a
global homeomorphism `e : regularitySet K J ≃ₜ (Fin n → ℝ)` acting as `diffFun K J`, where `J`
is supported on `Set.range η` with `J (η j) = 0`, extract unique `(C, y)` solving
`C * ∏ i, L_i |η j - y i| = α j` on `interlacingSimplex η`. -/
theorem interpolation_of_homeomorph {n : ℕ} {L : Fin n → ℝ → ℝ}
    (hL : ∀ i, IsLogConcaveFactor (L i)) (hlim0 : ∀ i, Filter.Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {J : ℝ → EReal} (hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥)
    (hJ_zero : ∀ j : Fin (n + 1), J (η j) = 0)
    (e : regularitySet (fun i s ↦ Real.log (L i |s|)) J ≃ₜ (Fin n → ℝ))
    (he_apply : ∀ x, e x = diffFun (fun i s ↦ Real.log (L i |s|)) J x.1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1), cy.1 * (∏ i : Fin n, L i |η j - cy.2 i|) = α j := by
  let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
  have hK : ∀ i, IsSingularKernel (K i) := fun i ↦ (hL i).isSingularKernel_log_abs (hlim0 i)
  have hJ_ne_bot : ∀ j, J (η j) ≠ ⊥ := fun j ↦ by rw [hJ_zero j]; exact EReal.zero_ne_bot
  have hJ_ne_top : ∀ j, J (η j) ≠ ⊤ := fun j ↦ by rw [hJ_zero j]; exact EReal.zero_ne_top
  let e' : interlacingSimplex η ≃ₜ (Fin n → ℝ) :=
    (Homeomorph.setCongr
      (regularitySet_eq_interlacingSimplex hK hη0 hη hηn hJ_bot hJ_ne_bot).symm).trans e
  refine interpolation_of_interlacing_homeomorph hL hη0 hη hηn e' (fun y i ↦ ?_) hα
  have hy_reg : y.1 ∈ regularitySet K J :=
    (regularitySet_eq_interlacingSimplex hK hη0 hη hηn hJ_bot hJ_ne_bot).symm ▸ y.2
  have he_eq := he_apply ⟨y.1, hy_reg⟩
  have h1 := congrArg (fun v ↦ v i) he_eq
  change e' y i = diffFun K J y.1 i at h1
  rw [h1, diffFun_apply,
    intervalMax_eq_of_mem_interlacingSimplex hη0 hη hηn hJ_bot hJ_ne_top hJ_ne_bot y.2 i.succ,
    intervalMax_eq_of_mem_interlacingSimplex hη0 hη hηn hJ_bot hJ_ne_top hJ_ne_bot y.2 i.castSucc,
    hJ_zero i.succ, hJ_zero i.castSucc, EReal.toReal_zero, zero_add, zero_add]

/-- A map `f : (Fin n → ℝ) → (Fin n → ℝ)` that is continuous on an open set `S` and locally
injective on `S` restricts to a local homeomorphism on `S`. -/
theorem isLocalHomeomorph_domRestrict_of_locally_injOn {n : ℕ} {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f S)
    (hloc : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧ Set.InjOn f U) :
    IsLocalHomeomorph (S.domRestrict f) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨U, hU_open, hxU, hUS, hU_inj⟩ := hloc x.1 x.2
  let W : Set S := Subtype.val ⁻¹' U
  have hW_nhds : W ∈ 𝓝 x := (hU_open.preimage continuous_subtype_val).mem_nhds hxU
  let ψ : W ≃ₜ U :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hUS u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk (fun u : U ↦ hUS u.2)).subtype_mk _ }
  refine ⟨W, hW_nhds, ?_⟩
  have heq : W.domRestrict (S.domRestrict f) = U.domRestrict f ∘ ψ := by
    funext w; rfl
  rw [heq]
  exact (hU_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
    (E := Fin n → ℝ) (F := Fin n → ℝ) (hf.mono hUS) hU_inj rfl).comp ψ.isOpenEmbedding

end Papers.arxiv_2112_11029
