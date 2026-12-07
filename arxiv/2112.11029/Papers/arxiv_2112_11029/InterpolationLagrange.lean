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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_11029.InterpolationFactors
import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Abstract Log-Concave Interpolation and Algebraic Specializations

Subsection 9.1 of Farkas, Nagy, and Révész, *A homeomorphism theorem for sums of translates*
(`arXiv:2112.11029v3`) under standard Lean axioms, building on `InterpolationFactors.lean`.

## Main declarations

* `Papers.arxiv_2112_11029.abstint_counterexample_discontinuous_at_zero`,
  `Papers.arxiv_2112_11029.abstint_counterexample_vanishing_at_one`: counterexamples to
  unrepaired `thm:abstint` (`L(0) = 0` without `L(t) → 0` at `0`, and `L(1) = 0`, `η_n - η_0 = 1`).
* `Papers.arxiv_2112_11029.abstract_logConcave_interpolation_of_pos_one`,
  `Papers.arxiv_2112_11029.abstract_logConcave_interpolation`: repaired Theorem 9.2
  (`thm:abstint`).
* `Papers.arxiv_2112_11029.bojanov_lagrange_interpolation`,
  `Papers.arxiv_2112_11029.bojanov_lagrange_interpolation_nat`,
  `Papers.arxiv_2112_11029.sign_restricted_lagrange_interpolation`: Remarks 9.4 and 9.3.
* `Papers.arxiv_2112_11029.abstract_logConcave_interpolation_periodic`,
  `Papers.arxiv_2112_11029.abstint2_counterexample_not_strictly_logConcave`: repaired
  Theorem 9.6 (`thm:abstint2`) and piecewise log-linear non-uniqueness counterexample.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Lagr` (`thm:abstint`,
  `eq:logcbelow`, Remarks 9.3--9.4, `thm:abstint2`).

## Formalization Notes

* In `arXiv:2112.11029v3`, Theorem 9.2 (`thm:abstint`) omits `Filter.Tendsto (L i) (𝓝[>] 0) (𝓝 0)`
  and requires `η (Fin.last n) - η 0 < 1 ∨ ∀ i, 0 < L i 1`; Theorem 9.6 (`thm:abstint2`) omits
  right-continuity at `0` and strict log-concavity on `(0, 1)`.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory

/-! ### Theorem 9.2 (`thm:abstint`): Counterexamples and repaired interpolation theorem -/

/-- Erratum counterexample for `arXiv:2112.11029v3`, Theorem 9.2 (`thm:abstint`):
`L(t) = if t ≤ 0 then 0 else exp t` is a log-concave factor vanishing at `0` with
`d/dt log (L(t)/L(1 - t)) = 2 > 0` on `(0, 1)`, yet for `n = 1`, `η = ![0, 1]`, `α = ![1, 100]`
there are no `C > 0` and `y ∈ (0, 1)` matching `α`. -/
theorem abstint_counterexample_discontinuous_at_zero :
    ∃ (L : ℝ → ℝ) (c : ℝ) (η α : Fin 2 → ℝ),
      IsLogConcaveFactor L ∧ L 0 = 0 ∧ 0 < c ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t) ∧
      0 ≤ η 0 ∧ StrictMono η ∧ η (Fin.last 1) ≤ 1 ∧ (∀ j, 0 < α j) ∧
      ¬ ∃ (C : ℝ) (y : Fin 1 → ℝ), 0 < C ∧
        (∀ i : Fin 1, η i.castSucc < y i ∧ y i < η i.succ) ∧
        ∀ j : Fin 2, C * (∏ i : Fin 1, L |η j - y i|) = α j := by
  let L : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else Real.exp t
  let η : Fin 2 → ℝ := ![0, 1]; let α : Fin 2 → ℝ := ![1, 100]
  have hL_pos : ∀ {t : ℝ}, 0 < t → L t = Real.exp t := fun ht ↦ ite_eq_right (not_le.mpr ht)
  have hL : IsLogConcaveFactor L := by
    refine (isLogConcaveFactor_iff L).mpr
      ⟨fun t _ ↦ ?_, fun t ht ↦ ?_, fun x _ y _ a b ha hb hab ↦ ?_⟩
    · dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos t).le]
    · rw [hL_pos ht.1]; exact Real.exp_pos t
    · by_cases hx0 : x ≤ 0
      · rw [show L x = 0 from ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, Real.zero_rpow ha.ne',
          zero_mul]; dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
      · by_cases hy0 : y ≤ 0
        · rw [show L y = 0 from ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, Real.zero_rpow hb.ne',
            mul_zero]; dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
        · rw [hL_pos (lt_of_not_ge hx0), hL_pos (lt_of_not_ge hy0), hL_pos (by nlinarith),
            ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (2 : ℝ) ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t := fun t ht ↦ by
    have hev : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t] fun s ↦ 2 * s - 1 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hL_pos hs.1, hL_pos (sub_pos.mpr hs.2), ← Real.exp_sub, Real.log_exp]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    rw [(hd.congr_of_eventuallyEq hev).deriv]
  refine ⟨L, 2, η, α, hL, by dsimp [L]; simp, by norm_num, hderiv, by norm_num [η],
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [η],
    by norm_num [η], Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  rintro ⟨C, y, hC, hy, heq⟩
  have hy0 := hy 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, η, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hy0
  have he0 := heq 0; have he1 := heq 1
  simp only [Fin.prod_univ_one, η, α, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
    abs_neg, abs_of_pos hy0.1, abs_of_pos (sub_pos.mpr hy0.2), hL_pos hy0.1,
    hL_pos (sub_pos.mpr hy0.2)] at he0 he1
  have hdiv : Real.exp (1 - 2 * y 0) = 100 := by
    rw [show (100 : ℝ) = (C * Real.exp (1 - y 0)) / (C * Real.exp (y 0)) by
      rw [he0, he1]; norm_num, mul_div_mul_left _ _ hC.ne', ← Real.exp_sub]
    congr 1; ring
  linarith [Real.exp_lt_exp.mpr (by linarith [hy0.1] : 1 - 2 * y 0 < 1), Real.exp_one_lt_three]

/-- Second erratum counterexample for `arXiv:2112.11029v3`, Theorem 9.2 (`thm:abstint`):
even when `L` is strictly log-concave, continuous at `0` with `L 0 = 0`, and satisfies
`(log (L(t) / L(1 - t)))' = 4 > 0` on `(0, 1)`, if `L 1 = 0` and `η = ![0, 1]` (`η_n - η_0 = 1`),
`L(t) = t * (1 - t) * exp (2 * t)` on `[0, 1]` gives `G(1)/G(0) = exp (2 - 4 y_1) < exp 2 < 100`,
so `α = ![1, 100]` has no solution. -/
theorem abstint_counterexample_vanishing_at_one :
    ∃ (L : ℝ → ℝ) (c : ℝ) (η α : Fin 2 → ℝ),
      IsStrictlyLogConcaveFactor L ∧ L 0 = 0 ∧ Filter.Tendsto L (𝓝[>] 0) (𝓝 0) ∧ 0 < c ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t) ∧
      0 ≤ η 0 ∧ StrictMono η ∧ η (Fin.last 1) ≤ 1 ∧ (∀ j, 0 < α j) ∧
      ¬ ∃ (C : ℝ) (y : Fin 1 → ℝ), 0 < C ∧
        (∀ i : Fin 1, η i.castSucc < y i ∧ y i < η i.succ) ∧
        ∀ j : Fin 2, C * (∏ i : Fin 1, L |η j - y i|) = α j := by
  let L : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then t * (1 - t) * Real.exp (2 * t) else 0
  let η : Fin 2 → ℝ := ![0, 1]; let α : Fin 2 → ℝ := ![1, 100]
  have hL_icc : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → L t = t * (1 - t) * Real.exp (2 * t) :=
    fun ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hL_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t := fun t ht ↦ by
    rw [hL_icc ht]; exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (Real.exp_pos _).le
  have hL_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < L t := fun t ht ↦ by
    rw [hL_icc (Set.Ioo_subset_Icc_self ht)]
    exact mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (Real.exp_pos _)
  have hlog_eq : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      Real.log (L t) = Real.log t + Real.log (1 - t) + 2 * t := fun {t} ht ↦ by
    rw [hL_icc (Set.Ioo_subset_Icc_self ht),
      Real.log_mul (mul_pos ht.1 (sub_pos.mpr ht.2)).ne' (Real.exp_pos _).ne',
      Real.log_mul ht.1.ne' (sub_pos.mpr ht.2).ne', Real.log_exp]
  have hstrict : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
    have h1 := strictConcaveOn_log_Ioi.subset (fun (_ : ℝ) (ht : _ ∈ Set.Ioo 0 1) ↦ ht.1)
      (convex_Ioo 0 1)
    have h2 : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t : ℝ ↦ Real.log (1 - t)) := by
      refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      have hlt := strictConcaveOn_log_Ioi.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
        (fun h ↦ hxy (by linarith)) ha hb hab
      simp only [smul_eq_mul] at hlt ⊢
      simpa only [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by
        linear_combination hab] using hlt
    exact ((h1.add h2).add_concaveOn ⟨convex_Ioo 0 1, fun x _ y _ a b _ _ _ ↦ by
      simp only [smul_eq_mul]; linarith⟩).congr fun t ht ↦ (hlog_eq ht).symm
  have hL0 : L 0 = 0 := by dsimp [L]; simp
  have hL1 : L 1 = 0 := by dsimp [L]; simp
  have hL : IsLogConcaveFactor L := by
    refine isLogConcaveFactor_of_concaveOn_log hL_nn hL_pos hstrict.concaveOn
      (fun y hy a _ ha _ _ ↦ ?_) (fun x hx _ b _ hb _ ↦ ?_) (fun a _ ha _ _ ↦ ?_)
    · rw [hL0, Real.zero_rpow ha.ne', zero_mul]
      exact hL_nn _ ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    · rw [hL1, Real.zero_rpow hb.ne', mul_zero]
      exact hL_nn _ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · rw [hL0, Real.zero_rpow ha.ne', zero_mul]; exact hL_nn _ ⟨by nlinarith, by nlinarith⟩
  have hlim0 : Filter.Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ t * (1 - t) * Real.exp (2 * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ t * (1 - t) * Real.exp (2 * t)) 0)
        |>.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact (hL_icc (Set.Ioo_subset_Icc_self ht)).symm)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (4 : ℝ) ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t := fun t ht ↦ by
    have hev : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t] fun s ↦ 4 * s - 2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h1s : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [Real.log_div (hL_pos s hs).ne' (hL_pos (1 - s) h1s).ne', hlog_eq hs, hlog_eq h1s,
        sub_sub_cancel]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ 4 * s - 2) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (2 : ℝ)
    rw [(hd.congr_of_eventuallyEq hev).deriv]
  refine ⟨L, 4, η, α, (isStrictlyLogConcaveFactor_iff L).mpr ⟨hL, hstrict⟩, hL0, hlim0,
    by norm_num, hderiv, by norm_num [η],
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [η],
    by norm_num [η], Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  rintro ⟨C, y, hC, hy, heq⟩
  have hy0 := hy 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, η, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hy0
  have he0 := heq 0; have he1 := heq 1
  simp only [Fin.prod_univ_one, η, α, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
    abs_neg, abs_of_pos hy0.1, abs_of_pos (sub_pos.mpr hy0.2)] at he0 he1
  rw [hL_icc (Set.Ioo_subset_Icc_self hy0)] at he0
  rw [hL_icc ⟨by linarith [hy0.2], by linarith [hy0.1]⟩] at he1
  have hfac_pos : 0 < y 0 * (1 - y 0) := mul_pos hy0.1 (sub_pos.mpr hy0.2)
  have hdiv : Real.exp (2 - 4 * y 0) = 100 := by
    have hq : (C * ((1 - y 0) * (1 - (1 - y 0)) * Real.exp (2 * (1 - y 0)))) /
        (C * (y 0 * (1 - y 0) * Real.exp (2 * y 0))) = 100 := by rw [he0, he1]; norm_num
    rw [show (1 - y 0) * (1 - (1 - y 0)) = y 0 * (1 - y 0) by ring,
      mul_div_mul_left _ _ hC.ne', mul_div_mul_left _ _ hfac_pos.ne', ← Real.exp_sub] at hq
    simpa [show 2 * (1 - y 0) - 2 * y 0 = 2 - 4 * y 0 by ring] using hq
  have hexp2 : Real.exp (2 - 4 * y 0) < Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith [hy0.1])
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

private lemma isFieldFunction_insert_fieldOfNodes {n : ℕ} {η : Fin (n + 1) → ℝ}
    (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (ht₀_not : t₀ ∉ Set.range η) (R : ℝ) :
    IsFieldFunction n (fun t ↦ if t = t₀ then (R : EReal) else fieldOfNodes η t) := by
  classical
  let J : ℝ → EReal := fun t ↦ if t = t₀ then (R : EReal) else fieldOfNodes η t
  have hJ_η : ∀ j : Fin (n + 1), J (η j) ≠ ⊥ := fun j ↦ by
    dsimp [J]; rw [ite_eq_right fun h ↦ ht₀_not ⟨j, h⟩, fieldOfNodes_apply, ite_eq_left ⟨j, rfl⟩]
    exact EReal.zero_ne_bot
  refine (isFieldFunction_iff n J).mpr ⟨⟨max R 0, fun t _ ↦ ?_⟩, ?_⟩
  · dsimp [J]; split_ifs
    · exact EReal.coe_le_coe_iff.mpr (le_max_left R 0)
    · rw [fieldOfNodes_apply]; split_ifs <;> simp [le_max_right R 0]
  · let F := Finset.univ.filter fun j : Fin (n + 1) ↦ η j ∈ Set.Ioo (0 : ℝ) 1
    have hpick : ∀ {m : ℕ} (A : Finset (Fin (n + 1))), A ⊆ F → m ≤ A.card + 1 →
        ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ T.card = m := by
      intro m A hAF hm
      have hnt : t₀ ∉ A.image η := fun h ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact ht₀_not ⟨j, hj⟩
      have hcard : m ≤ (insert t₀ (A.image η)).card := by
        rw [Finset.card_insert_of_notMem hnt, Finset.card_image_of_injective _ hη.injective]; omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
      refine ⟨T, fun t ht ↦ ?_, hT_card⟩
      rcases Finset.mem_insert.mp (hT_sub ht) with rfl | hmem
      · exact ⟨ht₀, by dsimp [J]; simp⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
        exact ⟨(Finset.mem_filter.mp (hAF hj)).2, hJ_η j⟩
    by_cases h0 : 0 < η 0
    · refine Or.inl (hpick (Finset.univ.erase (Fin.last n)) (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, h0.trans_le (hη.monotone (Fin.zero_le j)),
          (hη (lt_of_le_of_ne (Fin.le_last j) (Finset.mem_erase.mp hj).1)).trans_le hηn⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega))
    · by_cases h1 : η (Fin.last n) < 1
      · refine Or.inl (hpick (Finset.univ.erase (0 : Fin (n + 1))) (fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            hη0.trans_lt (hη (Fin.pos_of_ne_zero (Finset.mem_erase.mp hj).1)),
            (hη.monotone (Fin.le_last j)).trans_lt h1⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega))
      · have hη0_eq : η 0 = 0 := le_antisymm (not_lt.mp h0) hη0
        have hηn_eq : η (Fin.last n) = 1 := le_antisymm hηn (not_lt.mp h1)
        refine Or.inr ⟨hpick ((Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n))
          (fun j hj ↦ ?_) ?_, Or.inl (hη0_eq ▸ hJ_η 0)⟩
        · have hj1 := Finset.mem_erase.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            hη0_eq ▸ hη (Fin.pos_of_ne_zero (Finset.mem_erase.mp hj1.2).1),
            hηn_eq ▸ hη (lt_of_le_of_ne (Fin.le_last j) hj1.1)⟩
        · have hle := Finset.pred_card_le_card_erase
            (s := Finset.univ.erase (0 : Fin (n + 1))) (a := Fin.last n)
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle; omega

private lemma eta_sub_mem_Ioo_of_mem_interlacing {n : ℕ} {η : Fin (n + 1) → ℝ}
    (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {y : Fin n → ℝ} (hy : y ∈ interlacingSimplex η) (j : Fin (n + 1)) (r : Fin n) :
    η j - y r ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
  have ⟨hy_os, hy_int⟩ := mem_interlacingSimplex_iff.mp hy
  have hy_Ioo := (mem_openSimplex_iff.mp hy_os).1 r
  have hη_mem : η j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hη0.trans (hη.monotone (Fin.zero_le j)), (hη.monotone (Fin.le_last j)).trans hηn⟩
  by_cases hjr : j.1 ≤ r.1
  · left; exact ⟨by linarith [hy_Ioo.2, hη_mem.1], sub_neg.mpr
      ((hη.monotone (Fin.le_iff_val_le_val.mpr hjr)).trans_lt (hy_int r).1)⟩
  · right; exact ⟨sub_pos.mpr ((hy_int r).2.trans_le
      (hη.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega) : r.succ ≤ j))),
      by linarith [hy_Ioo.1, hη_mem.2]⟩

private lemma eta_mem_nodeInterval_iff_eq {n : ℕ} {η : Fin (n + 1) → ℝ}
    (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {y : Fin n → ℝ} (hy : y ∈ interlacingSimplex η) {k j : Fin (n + 1)} :
    η k ∈ nodeInterval y j ↔ k = j := by
  have ⟨hy_os, hy_int⟩ := mem_interlacingSimplex_iff.mp hy
  constructor
  · intro hk; by_contra hkj; obtain ⟨hge, hle⟩ := mem_nodeInterval_iff.mp hk
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · let i : Fin n := ⟨k.1, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j.2)⟩
      have h2 := (strictMono_extNode hy_os).monotone
        (Fin.le_iff_val_le_val.mpr (by simp [i]; omega) : i.castSucc.succ ≤ j.castSucc)
      rw [extNode_succ_castSucc] at h2; linarith [show η k < y i from (hy_int i).1]
    · let i : Fin n := ⟨k.1 - 1, by omega⟩
      have h2 := (strictMono_extNode hy_os).monotone
        (Fin.le_iff_val_le_val.mpr (by simp [i]; omega) : j.succ ≤ i.castSucc.succ)
      rw [extNode_succ_castSucc] at h2
      linarith [show y i < η k by
        simpa [show i.succ = k from Fin.ext (by simp [i]; omega)] using (hy_int i).2]
  · rintro rfl; rw [mem_nodeInterval_iff]; constructor
    · by_cases hk0 : k.1 = 0
      · rw [show k.castSucc = 0 from Fin.ext hk0, extNode_zero]
        exact hη0.trans (hη.monotone (Fin.zero_le k))
      · let i : Fin n := ⟨k.1 - 1, by omega⟩
        rw [show k.castSucc = i.castSucc.succ from Fin.ext (by simp [i]; omega),
          extNode_succ_castSucc]
        simpa [show i.succ = k from Fin.ext (by simp [i]; omega)] using (hy_int i).2.le
    · by_cases hkn : k.1 = n
      · rw [show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]), extNode_last]
        exact (hη.monotone (Fin.le_last k)).trans hηn
      · let i : Fin n := ⟨k.1, by omega⟩
        rw [show k.succ = i.castSucc.succ from Fin.ext (by simp [i]), extNode_succ_castSucc]
        exact (hy_int i).1.le

/-- Repaired Theorem 9.2 (`thm:abstint`) in the case where `0 < L i 1` for every `i`, allowing
the boundary gap `η (Fin.last n) - η 0 = 1`. -/
theorem abstract_logConcave_interpolation_of_pos_one {n : ℕ} {c : ℝ} (hc : 0 < c)
    {L : Fin n → ℝ → ℝ} (hL : ∀ i, IsLogConcaveFactor (L i))
    (hlim0 : ∀ i, Filter.Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    (hPM : ∀ i, SatisfiesPM c (fun s ↦ Real.log (L i |s|)))
    (hL1 : ∀ i, 0 < L i 1)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1), cy.1 * (∏ i : Fin n, L i |η j - cy.2 i|) = α j := by
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨(α 0, ![]), ⟨hα 0, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩, ?_⟩
    · have hj : j = 0 := Fin.ext (by omega); subst hj; simp
    · rintro ⟨C', y'⟩ ⟨_, _, heq'⟩; have h0 := heq' 0
      simp only [Fin.prod_univ_zero, mul_one] at h0; exact Prod.ext h0 (funext fun i ↦ Fin.elim0 i)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
    have hK : ∀ i, IsSingularKernel (K i) := fun i ↦ (hL i).isSingularKernel_log_abs (hlim0 i)
    let S : Set (Fin n → ℝ) := interlacingSimplex η
    have hS_ne : S.Nonempty := ⟨fun i ↦ (η i.castSucc + η i.succ) / 2,
      mem_interlacingSimplex_of_strictMono hη0 hη hηn fun i ↦
        let hlt := hη (Fin.castSucc_lt_succ (i := i)); ⟨by linarith, by linarith⟩⟩
    let Ssum : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun y j ↦ ∑ r : Fin n, K r (η j - y r)
    let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ Ssum y i.succ - Ssum y i.castSucc
    have hSsum_cont : ∀ j : Fin (n + 1), ContinuousOn (fun y : Fin n → ℝ ↦ Ssum y j) S := fun j ↦
      continuousOn_finsetSum Finset.univ fun r _ y hy ↦ by
        have hker := (hK r).isKernelFunction
        have hK_cont : ContinuousAt (K r) (η j - y r) := by
          rcases eta_sub_mem_Ioo_of_mem_interlacing hη0 hη hηn hy j r with h | h
          · exact (ConcaveOn.continuousOn_Ioo hker.concaveOn_Ioo_neg).continuousAt
              (Ioo_mem_nhds h.1 h.2)
          · exact (ConcaveOn.continuousOn_Ioo hker.concaveOn_Ioo_pos).continuousAt
              (Ioo_mem_nhds h.1 h.2)
        have hc_sub : ContinuousAt (fun z : Fin n → ℝ ↦ η j - z r) y :=
          continuousAt_const.sub (continuous_apply r).continuousAt
        exact (ContinuousAt.comp (f := fun z : Fin n → ℝ ↦ η j - z r) (g := K r)
          hK_cont hc_sub).continuousWithinAt
    have hΦ_cont : ContinuousOn Φ S :=
      continuousOn_pi.mpr fun i ↦ (hSsum_cont i.succ).sub (hSsum_cont i.castSucc)
    have hΦ_inj : Set.InjOn Φ S := by
      intro y₁ hy₁ y₂ hy₂ hΦ_eq
      have hy₁_int := (mem_interlacingSimplex_iff.mp hy₁).2
      have hy₂_int := (mem_interlacingSimplex_iff.mp hy₂).2
      let i0 : Fin n := ⟨0, hn_pos⟩
      let t₀ : ℝ := (η 0 + min (y₁ i0) (y₂ i0)) / 2
      have hy0_lt : η 0 < min (y₁ i0) (y₂ i0) :=
        lt_min (by simpa [i0] using (hy₁_int i0).1) (by simpa [i0] using (hy₂_int i0).1)
      have ht₀_gt : η 0 < t₀ := by dsimp [t₀]; linarith
      have ht₀_lt : t₀ < min (y₁ i0) (y₂ i0) := by dsimp [t₀]; linarith
      have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη0.trans_lt ht₀_gt,
        ht₀_lt.trans_le ((min_le_left (y₁ i0) (y₂ i0)).trans
          ((mem_openSimplex_iff.mp (mem_interlacingSimplex_iff.mp hy₁).1).1 i0).2.le)⟩
      have ht₀_not : t₀ ∉ Set.range η := by
        rintro ⟨j, hj⟩; rcases eq_or_ne j 0 with rfl | hj0
        · linarith
        · have hj1 : i0.succ ≤ j :=
            Fin.le_iff_val_le_val.mpr (by change 1 ≤ j.1; exact Fin.pos_of_ne_zero hj0)
          linarith [ht₀_lt.trans_le (min_le_left (y₁ i0) (y₂ i0)),
            (hy₁_int i0).2, hη.monotone hj1]
      let R : ℝ := min (Ssum y₁ 0) (Ssum y₂ 0) -
        max (∑ r : Fin n, K r (t₀ - y₁ r)) (∑ r : Fin n, K r (t₀ - y₂ r)) - 1
      let J : ℝ → EReal := fun t ↦ if t = t₀ then (R : EReal) else fieldOfNodes η t
      have hJ := isFieldFunction_insert_fieldOfNodes hη0 hη hηn ht₀_Ioo ht₀_not R
      have hmax_eq : ∀ {y : Fin n → ℝ}, y ∈ S → t₀ < y i0 →
          min (Ssum y₁ 0) (Ssum y₂ 0) ≤ Ssum y 0 →
          ∑ r : Fin n, K r (t₀ - y r) ≤
            max (∑ r : Fin n, K r (t₀ - y₁ r)) (∑ r : Fin n, K r (t₀ - y₂ r)) →
          ∀ j : Fin (n + 1), intervalMaxEReal K J y j = ((Ssum y j : ℝ) : EReal) := by
        intro y hy ht₀_y hmin_le hmax_le j
        have hy_os := (mem_interlacingSimplex_iff.mp hy).1
        have hJ_η : J (η j) = 0 := by
          dsimp [J]
          rw [ite_eq_right fun h ↦ ht₀_not ⟨j, h⟩, fieldOfNodes_apply, ite_eq_left ⟨j, rfl⟩]
        have heval_η : sumTranslates K J y (η j) = ((Ssum y j : ℝ) : EReal) := by
          have hsub := fun r ↦ eta_sub_mem_Ioo_of_mem_interlacing hη0 hη hηn hy j r
          rw [sumTranslates_apply, hJ_η, zero_add, pureSumTranslates_eq_coe_of_sub_mem_Ioo
            (fun r ↦ (hsub r).elim (fun h ↦ ⟨h.1, h.2.trans zero_lt_one⟩)
              (fun h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩))
            (fun r heq ↦ (hsub r).elim (fun h ↦ absurd (sub_eq_zero.mpr heq) h.2.ne)
              (fun h ↦ absurd (sub_eq_zero.mpr heq) h.1.ne'))]
        rw [intervalMaxEReal_apply]
        refine le_antisymm (sSup_le ?_) (heval_η ▸ le_sSup
          ⟨η j, (eta_mem_nodeInterval_iff_eq hη0 hη hηn hy).mpr rfl, rfl⟩)
        rintro _ ⟨t, ht, rfl⟩
        by_cases htt₀ : t = t₀
        · subst htt₀; by_cases hj0 : j = 0
          · subst hj0
            have hJt₀ : J t₀ = (R : EReal) := by dsimp [J]; simp
            rw [sumTranslates_apply, hJt₀, pureSumTranslates_eq_coe_of_sub_mem_Ioo
              (fun r ↦ ⟨by linarith [((mem_openSimplex_iff.mp hy_os).1 r).2, ht₀_Ioo.1],
                by linarith [((mem_openSimplex_iff.mp hy_os).1 r).1, ht₀_Ioo.2]⟩)
              (fun r _ ↦ by
                have := (mem_openSimplex_iff.mp hy_os).2.monotone
                  (Fin.le_iff_val_le_val.mpr (Nat.zero_le r.1) : i0 ≤ r)
                linarith), ← EReal.coe_add]
            exact EReal.coe_le_coe_iff.mpr (by dsimp [R]; linarith)
          · exfalso; let i : Fin n := ⟨j.1 - 1, by have := Fin.pos_of_ne_zero hj0; omega⟩
            have hge := (mem_nodeInterval_iff.mp ht).1
            rw [show j.castSucc = i.castSucc.succ from
              Fin.ext (by have := Fin.pos_of_ne_zero hj0; simp [i]; omega),
              extNode_succ_castSucc] at hge
            have := (mem_openSimplex_iff.mp hy_os).2.monotone
              (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1) : i0 ≤ i)
            linarith
        · by_cases htr : t ∈ Set.range η
          · obtain ⟨k, rfl⟩ := htr
            rw [(eta_mem_nodeInterval_iff_eq hη0 hη hηn hy).mp ht]; exact heval_η.le
          · have hJt : J t = ⊥ := by
              dsimp [J]; rw [ite_eq_right htt₀, fieldOfNodes_apply, ite_eq_right htr]
            rw [sumTranslates_apply, hJt, EReal.bot_add]; exact bot_le
      have hy₁_max := hmax_eq hy₁ (ht₀_lt.trans_le (min_le_left _ _))
        (min_le_left _ _) (le_max_left _ _)
      have hy₂_max := hmax_eq hy₂ (ht₀_lt.trans_le (min_le_right _ _))
        (min_le_right _ _) (le_max_right _ _)
      have hy₁_reg : y₁ ∈ regularitySet K J := (mem_regularitySet_iff).mpr
        ⟨(mem_interlacingSimplex_iff.mp hy₁).1, fun j ↦ by rw [hy₁_max j]; exact EReal.coe_ne_bot _⟩
      have hy₂_reg : y₂ ∈ regularitySet K J := (mem_regularitySet_iff).mpr
        ⟨(mem_interlacingSimplex_iff.mp hy₂).1, fun j ↦ by rw [hy₂_max j]; exact EReal.coe_ne_bot _⟩
      have hdiff_eq : ∀ {y : Fin n → ℝ},
          (∀ j : Fin (n + 1), intervalMaxEReal K J y j = ((Ssum y j : ℝ) : EReal)) →
          diffFun K J y = Φ y := fun {y} hm ↦ by
        ext i; rw [diffFun_apply, intervalMax_apply, intervalMax_apply, hm i.succ, hm i.castSucc]
        rfl
      let eJ := diffFunHomeomorph hc hK hPM hJ
      exact congrArg Subtype.val (eJ.injective (show eJ ⟨y₁, hy₁_reg⟩ = eJ ⟨y₂, hy₂_reg⟩ by
        rw [diffFunHomeomorph_apply, diffFunHomeomorph_apply, hdiff_eq hy₁_max, hdiff_eq hy₂_max,
          hΦ_eq]))
    have hΦ_loc : IsLocalHomeomorph (S.domRestrict Φ) :=
      isLocalHomeomorph_domRestrict_of_locally_injOn
        hΦ_cont fun _ hx ↦ ⟨S, isOpen_interlacingSimplex η, hx, Subset.rfl, hΦ_inj⟩
    have hΦ_prop : IsProperMap (S.domRestrict Φ) := by
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hΦ_cont.comp_continuous continuous_subtype_val Subtype.prop, fun Q hQ ↦ ?_⟩
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      let R : Set (Fin n → ℝ) := {x ∈ S | Φ x ∈ Q}
      rw [show Subtype.val '' (S.domRestrict Φ ⁻¹' Q) = R by
        ext x; simp [R, Set.domRestrict, and_comm]]
      refine (isCompact_closedSimplex n).of_isClosed_subset ?_ fun x hx ↦
        openSimplex_subset_closedSimplex n (mem_interlacingSimplex_iff.mp hx.1).1
      rw [← closure_subset_iff_isClosed]; intro y hyR
      by_cases hyS : y ∈ S
      · refine ⟨hyS, by_contra fun hyQ ↦ ?_⟩
        obtain ⟨U, hU_mem, hU_open, hyU⟩ := eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp ((hΦ_cont y hyS).eventually
            (hQ.isClosed.isOpen_compl.mem_nhds hyQ)))
        obtain ⟨x, hxU, hxR⟩ := mem_closure_iff.mp hyR U hU_open hyU
        exact hU_mem x hxU hxR.1 hxR.2
      · exfalso
        have hne_nhds : (𝓝[R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hyR
        have h_icc : ∀ i : Fin n, η i.castSucc ≤ y i ∧ y i ≤ η i.succ := fun i ↦
          let hl := ((continuous_apply i).continuousAt (x := y)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := R))
          ⟨ge_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with x hx
              using ((mem_interlacingSimplex_iff.mp hx.1).2 i).1.le),
            le_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with x hx
              using ((mem_interlacingSimplex_iff.mp hx.1).2 i).2.le)⟩
        obtain ⟨j₀, r₀, hyr₀⟩ : ∃ (j₀ : Fin (n + 1)) (r₀ : Fin n), y r₀ = η j₀ := by
          by_contra hno; push Not at hno
          exact hyS (mem_interlacingSimplex_of_strictMono hη0 hη hηn fun i ↦
            ⟨lt_of_le_of_ne (h_icc i).1 (Ne.symm (hno i.castSucc i)),
              lt_of_le_of_ne (h_icc i).2 (hno i.succ i)⟩)
        choose MK hMK using fun r : Fin n ↦ (hK r).isKernelFunction.exists_upperBound_kernelExt
        have htend_j₀ : Filter.Tendsto (fun x ↦ Ssum x j₀) (𝓝[R] y) Filter.atBot := by
          have hc0 : ContinuousAt (fun x : Fin n → ℝ ↦ η j₀ - x r₀) y :=
            continuousAt_const.sub (continuous_apply r₀).continuousAt
          have hsub_tend : Filter.Tendsto (fun x : Fin n → ℝ ↦ η j₀ - x r₀)
              (𝓝[R] y) (𝓝[Set.Icc (-1) 1] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa [hyr₀, sub_self] using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := R)))
              (by filter_upwards [self_mem_nhdsWithin] with x hx
                  rcases eta_sub_mem_Ioo_of_mem_interlacing hη0 hη hηn hx.1 j₀ r₀ with h | h
                  · exact ⟨h.1.le, h.2.le.trans zero_le_one⟩
                  · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1.le, h.2.le⟩)
          have hK_bot : Filter.Tendsto (fun x ↦ K r₀ (η j₀ - x r₀)) (𝓝[R] y) Filter.atBot := by
            rw [← EReal.tendsto_coe_nhds_bot_iff]
            refine ((hK r₀).tendsto_kernelExt_nhds_zero.comp hsub_tend).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact (eta_sub_mem_Ioo_of_mem_interlacing hη0 hη hηn hx.1 j₀ r₀).elim
              kernelExt_of_mem_Ioo_neg kernelExt_of_mem_Ioo_pos
          refine Filter.tendsto_atBot_mono' (𝓝[R] y) ?_
            (tendsto_atBot_add_const_right _ (∑ r ∈ Finset.univ.erase r₀, MK r) hK_bot)
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [show Ssum x j₀ = K r₀ (η j₀ - x r₀) + ∑ r ∈ Finset.univ.erase r₀, K r (η j₀ - x r)
            from (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm]
          refine add_le_add_right (Finset.sum_le_sum fun r _ ↦
            (eta_sub_mem_Ioo_of_mem_interlacing hη0 hη hηn hx.1 j₀ r).elim
              (fun h ↦ EReal.coe_le_coe_iff.mp (kernelExt_of_mem_Ioo_neg h ▸
                hMK r (η j₀ - x r) ⟨h.1.le, h.2.le.trans zero_le_one⟩))
              (fun h ↦ EReal.coe_le_coe_iff.mp (kernelExt_of_mem_Ioo_pos h ▸
                hMK r (η j₀ - x r) ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1.le, h.2.le⟩))) _
        obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (n + 1), ∀ r : Fin n, η j₁ ≠ y r := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.image η ⊆ Finset.univ.image y := fun t ht ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
            obtain ⟨r, hr⟩ := hno j; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_image_of_injective _ hη.injective, Finset.card_fin, Finset.card_fin]
            at hle; omega
        let δ : ℝ := min (1 / 2)
          (Finset.univ.inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ fun r ↦ |η j₁ - y r| / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun r _ ↦
          half_pos (abs_pos.mpr (sub_ne_zero.mpr (hj₁ r))))
        choose B hB using fun r : Fin n ↦
          log_factor_bddBelow_Ico (hL r) (hL1 r) ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
        have hlow_j₁ : ∀ᶠ x in 𝓝[R] y, ∑ r : Fin n, B r ≤ Ssum x j₁ := by
          have hnear : ∀ᶠ x in 𝓝[R] y, ∀ r : Fin n, |x r - y r| < δ := eventually_all.mpr fun r ↦ by
            simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (((continuous_apply r).continuousAt
              (x := y)).tendsto.mono_left (nhdsWithin_le_nhds (s := R)))) δ hδ_pos
          filter_upwards [self_mem_nhdsWithin, hnear] with x hx hxr
          refine Finset.sum_le_sum fun r _ ↦ hB r |η j₁ - x r| ⟨?_, ?_⟩
          · have hinf := Finset.inf'_le (f := fun r : Fin n ↦ |η j₁ - y r| / 2) (Finset.mem_univ r)
            have hδ_le : 2 * δ ≤ |η j₁ - y r| := by
              linarith [min_le_right (1 / 2 : ℝ)
                (Finset.univ.inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ fun r ↦ |η j₁ - y r| / 2)]
            linarith [abs_sub_le (η j₁) (x r) (y r), hxr r]
          · exact (eta_sub_mem_Ioo_of_mem_interlacing hη0 hη hηn hx.1 j₁ r).elim
              (fun h ↦ by rw [abs_of_neg h.2]; linarith [h.1])
              (fun h ↦ by rw [abs_of_pos h.1]; exact h.2)
        obtain ⟨MQ, hMQ⟩ := hQ.isBounded.subset_closedBall 0
        let M : ℝ := max MQ 0
        have htel : ∀ x ∈ R, ∀ j : Fin (n + 1), |Ssum x j - Ssum x 0| ≤ (j.1 : ℝ) * M := by
          intro x hx j; induction j using Fin.inductionOn with
          | zero => simp
          | succ i ih =>
            have hmem : ‖Φ x‖ ≤ MQ := by
              simpa [dist_zero_right] using Metric.mem_closedBall.mp (hMQ hx.2)
            have hbd : |Φ x i| ≤ M :=
              ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (Φ x) i).trans hmem)).trans
                (le_max_left _ _)
            rw [show Ssum x i.succ - Ssum x 0 = Φ x i + (Ssum x i.castSucc - Ssum x 0) by
              dsimp [Φ]; ring]
            rw [show ((i.succ : Fin (n + 1)).1 : ℝ) = (i.castSucc.1 : ℝ) + 1 by simp, add_mul,
              one_mul]
            linarith [(abs_add_le _ _).trans (add_le_add hbd ih)]
        have hj₀_bd : ∀ᶠ x in 𝓝[R] y, (∑ r : Fin n, B r) - (2 * (n : ℝ) * M) ≤ Ssum x j₀ := by
          filter_upwards [self_mem_nhdsWithin, hlow_j₁] with x hx _
          have h1 := abs_le.mp (htel x hx j₁); have h2 := abs_le.mp (htel x hx j₀)
          nlinarith [show (j₁.1 : ℝ) ≤ n from Nat.cast_le.mpr (Nat.lt_succ_iff.mp j₁.2),
            show (j₀.1 : ℝ) ≤ n from Nat.cast_le.mpr (Nat.lt_succ_iff.mp j₀.2),
            show (0 : ℝ) ≤ M from le_max_right _ _]
        obtain ⟨x, _, h_ge, h_lt⟩ := (hlow_j₁.and (hj₀_bd.and (htend_j₀.eventually
          (Filter.eventually_lt_atBot ((∑ r : Fin n, B r) - (2 * (n : ℝ) * M)))))).exists
        linarith
    have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_interlacingSimplex η).isPathConnected hS_ne)
    exact interpolation_of_interlacing_homeomorph hL hη0 hη hηn
      (hΦ_loc.toHomeomorphOfIsProperMap hΦ_prop) (fun y i ↦ rfl) hα

/-- Repaired Theorem 9.2 (`thm:abstint`): for log-concave factors `L_i` on `[0, 1]` with
`L_i(t) → 0` as `t ↓ 0` and `d/dt log (L_i(t) / L_i(1 - t)) ≥ c > 0` a.e. on `(0, 1)`, and
for nodes `0 ≤ η_0 < ... < η_n ≤ 1` satisfying `η_n - η_0 < 1 ∨ ∀ i, 0 < L i 1`, there exist a
unique `C > 0` and unique interlacing `y` with `C * ∏ i, L_i |η_j - y_i| = α_j`. -/
theorem abstract_logConcave_interpolation {n : ℕ} {c : ℝ} (hc : 0 < c)
    {L : Fin n → ℝ → ℝ} (hL : ∀ i, IsLogConcaveFactor (L i))
    (hlim0 : ∀ i, Filter.Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ i, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      c ≤ deriv (fun s ↦ Real.log (L i s / L i (1 - s))) t)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    (hgap_or_pos : η (Fin.last n) - η 0 < 1 ∨ ∀ i, 0 < L i 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1), cy.1 * (∏ i : Fin n, L i |η j - cy.2 i|) = α j := by
  have hPM : ∀ i, SatisfiesPM c (fun s ↦ Real.log (L i |s|)) := fun i ↦
    (satisfiesPM_log_abs_iff_ae_deriv (hL i) (hlim0 i)).mpr (hderiv i)
  rcases hgap_or_pos with hgap | hL1
  · let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
    have hK : ∀ i, IsSingularKernel (K i) := fun i ↦ (hL i).isSingularKernel_log_abs (hlim0 i)
    let J := fieldOfNodes η
    have hJ : IsFieldFunction n J := isFieldFunction_fieldOfNodes hη0 hη hηn hgap
    have hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥ :=
      fun t ⟨_, hnt⟩ ↦ (fieldOfNodes_apply η t).trans (ite_eq_right hnt)
    have hJ_zero : ∀ j : Fin (n + 1), J (η j) = 0 :=
      fun j ↦ (fieldOfNodes_apply η (η j)).trans (ite_eq_left ⟨j, rfl⟩)
    exact interpolation_of_homeomorph hL hlim0 hη0 hη hηn hJ_bot hJ_zero
      (diffFunHomeomorph hc hK hPM hJ) (diffFunHomeomorph_apply hc hK hPM hJ) hα
  · exact abstract_logConcave_interpolation_of_pos_one hc hL hlim0 hPM hL1 hη0 hη hηn hα

/-! ### Remarks 9.4 and 9.3: Bojanov--Lagrange and sign-restricted Lagrange interpolation -/

/-- Remark 9.4 (Bojanov--Lagrange interpolation for real positive exponents `ν_i > 0`):
unique `(C, y)` with `C > 0`, `η_i < y_i < η_{i+1}`, and
`C * ∏ i, |η_j - y_i| ^ ν_i = α_j` for all `j`. -/
theorem bojanov_lagrange_interpolation {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1), cy.1 * (∏ i : Fin n, |η j - cy.2 i| ^ ν i) = α j := by
  let L : Fin n → ℝ → ℝ := fun i t ↦ t ^ ν i
  have hL : ∀ i : Fin n, IsLogConcaveFactor (L i) := fun i ↦ (isLogConcaveFactor_iff (L i)).mpr
    ⟨fun t ht ↦ Real.rpow_nonneg ht.1 _, fun t ht ↦ Real.rpow_pos_of_pos ht.1 _,
      fun x hx y hy a b ha hb hab ↦ by
        dsimp [L]; rw [← Real.rpow_mul hx.1, ← Real.rpow_mul hy.1, mul_comm (ν i) a,
          mul_comm (ν i) b, Real.rpow_mul hx.1, Real.rpow_mul hy.1]
        exact (Real.mul_rpow (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hy.1 _)).symm.trans_le
          (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hy.1 _))
            (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx.1 hy.1 hab) (hν i).le)⟩
  have hlim0 : ∀ i : Fin n, Filter.Tendsto (L i) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    simpa [L, Real.zero_rpow (hν i).ne'] using
      (Real.continuousAt_rpow_const 0 (ν i) (Or.inr (hν i).le)).tendsto.mono_left
        nhdsWithin_le_nhds
  let c : ℝ := if hn : 0 < n then 4 * Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ν else 1
  have hc : 0 < c := by
    dsimp [c]; split_ifs <;>
      [exact mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hν i); exact one_pos]
  have hderiv : ∀ i : Fin n, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      c ≤ deriv (fun s ↦ Real.log (L i s / L i (1 - s))) t := fun i ↦
    Filter.Eventually.of_forall fun t ht ↦ by
      have hev : (fun s ↦ Real.log (L i s / L i (1 - s))) =ᶠ[𝓝 t]
          fun s ↦ ν i * (Real.log s - Real.log (1 - s)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        dsimp [L]; rw [Real.log_div (Real.rpow_pos_of_pos hs.1 _).ne'
          (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne',
          Real.log_rpow hs.1, Real.log_rpow (sub_pos.mpr hs.2)]; ring
      have hd : HasDerivAt (fun s ↦ ν i * (Real.log s - Real.log (1 - s)))
          (ν i * (t⁻¹ + (1 - t)⁻¹)) t := by
        have hd2 := (Real.hasDerivAt_log (sub_pos.mpr ht.2).ne').comp t
          ((hasDerivAt_id t).const_sub (1 : ℝ))
        simpa [sub_neg_eq_add] using ((Real.hasDerivAt_log ht.1.ne').sub hd2).const_mul (ν i)
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      have h4 : 4 ≤ t⁻¹ + (1 - t)⁻¹ := by
        have heq : t⁻¹ + (1 - t)⁻¹ - 4 = (2 * t - 1) ^ 2 / (t * (1 - t)) := by
          field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']; ring
        nlinarith [div_nonneg (sq_nonneg (2 * t - 1)) (mul_pos ht.1 (sub_pos.mpr ht.2)).le]
      have hc_le : c ≤ 4 * ν i := by
        have hn : 0 < n := Fin.pos i; dsimp [c]; split_ifs
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le ν (Finset.mem_univ i)) (by norm_num)
      linarith [hc_le, mul_le_mul_of_nonneg_left h4 (hν i).le]
  simpa [L] using abstract_logConcave_interpolation hc hL hlim0 hderiv hη0 hη hηn
    (Or.inr fun i ↦ by dsimp [L]; simp) hα

/-- Remark 9.4 (Bojanov--Lagrange interpolation for positive integer exponents `ν_i : ℕ`):
unique `(C, y)` with `C > 0`, `η_i < y_i < η_{i+1}`, and
`C * ∏ i, (η_j - y_i) ^ ν_i = (-1) ^ (∑ i with j ≤ i, ν_i) * α_j` for all `j`. -/
theorem bojanov_lagrange_interpolation_nat {n : ℕ} {ν : Fin n → ℕ} (hν : ∀ i, 0 < ν i)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ i : Fin n, (η j - cy.2 i) ^ ν i) =
          (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1), ν i) * α j := by
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_int, hy_eq⟩, hy_uniq⟩ :=
    bojanov_lagrange_interpolation (fun i ↦ Nat.cast_pos.mpr (hν i)) hη0 hη hηn hα
  have hsign : ∀ {y' : Fin n → ℝ}, (∀ i : Fin n, η i.castSucc < y' i ∧ y' i < η i.succ) →
      ∀ j : Fin (n + 1), ∏ i : Fin n, (η j - y' i) ^ ν i =
        (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1), ν i) *
          ∏ i : Fin n, |η j - y' i| ^ (ν i : ℝ) := fun {y'} hy' j ↦ by
    have hterm : ∀ i : Fin n, (η j - y' i) ^ ν i =
        (if j.1 ≤ i.1 then (-1 : ℝ) ^ ν i else 1) * |η j - y' i| ^ (ν i : ℝ) := fun i ↦ by
      rw [Real.rpow_natCast]
      by_cases hij : j.1 ≤ i.1
      · have hlt := (hη.monotone (Fin.le_iff_val_le_val.mpr hij)).trans_lt (hy' i).1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, abs_of_neg (sub_neg.mpr hlt)]
        conv_lhs => rw [show η j - y' i = (-1) * -(η j - y' i) by ring, mul_pow]
      · have hlt := (hy' i).2.trans_le
          (hη.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega) : i.succ ≤ j))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, one_mul, abs_of_pos (sub_pos.mpr hlt)]
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  refine ⟨(C, y), ⟨hC_pos, hy_int, fun j ↦ by rw [hsign hy_int j, mul_left_comm, hy_eq j]⟩,
    fun ⟨C', y'⟩ ⟨hC'_pos, hy'_int, heq'⟩ ↦ hy_uniq (C', y') ⟨hC'_pos, hy'_int, fun j ↦ ?_⟩⟩
  have h_abs := congrArg abs (heq' j)
  rw [abs_mul, abs_of_pos hC'_pos, abs_mul, abs_of_pos (hα j),
    show |(-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1), ν i)| = 1 by simp,
    one_mul] at h_abs
  simpa only [Finset.abs_prod, abs_pow, Real.rpow_natCast] using h_abs

/-- Remark 9.3 (Sign-restricted Lagrange interpolation): unique `(C, y)` with `C > 0`,
`η_i < y_i < η_{i+1}`, `|C * ∏ i, (η_j - y_i)| = α_j`, and
`C * ∏ i, (η_j - y_i) = (-1) ^ (n - j) * α_j` for all `j`. -/
theorem sign_restricted_lagrange_interpolation {n : ℕ}
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      (∀ j : Fin (n + 1), |cy.1 * (∏ i : Fin n, (η j - cy.2 i))| = α j) ∧
      ∀ j : Fin (n + 1),
        cy.1 * (∏ i : Fin n, (η j - cy.2 i)) = (-1 : ℝ) ^ (n - j.1) * α j := by
  have hexp : ∀ j : Fin (n + 1),
      (∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1), (1 : ℕ)) = n - j.1 := fun j ↦ by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype]
    let e : {i : Fin n // j.1 ≤ i.1} ≃ Fin (n - j.1) :=
      { toFun := fun i ↦ ⟨i.1.1 - j.1, by omega⟩, invFun := fun k ↦ ⟨⟨j.1 + k.1, by omega⟩, by simp⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp; omega))
        right_inv := fun _ ↦ Fin.ext (by simp) }
    rw [Fintype.card_congr e, Fintype.card_fin]
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_int, hy_eq⟩, hy_uniq⟩ :=
    bojanov_lagrange_interpolation_nat (ν := fun _ : Fin n ↦ 1) (fun _ ↦ Nat.zero_lt_one)
      hη0 hη hηn hα
  refine ⟨(C, y), ⟨hC_pos, hy_int, fun j ↦ ?_, fun j ↦ by simpa [hexp j] using hy_eq j⟩,
    fun ⟨C', y'⟩ ⟨hC'_pos, hy'_int, _, heq'⟩ ↦ hy_uniq (C', y')
      ⟨hC'_pos, hy'_int, fun j ↦ by simpa [hexp j] using heq' j⟩⟩
  have h := hy_eq j; simp only [pow_one, hexp j] at h
  rw [h, abs_mul, abs_of_pos (hα j), show |(-1 : ℝ) ^ (n - j.1)| = 1 by simp, one_mul]

/-! ### Theorem 9.6 (`thm:abstint2`): Periodic `(PM_0)` interpolation and counterexample -/

/-- Repaired Theorem 9.6 (`thm:abstint2`): for strictly log-concave factors `L_i` on `[0, 1]`
with `L_i(t) → 0` as `t ↓ 0` and `d/dt log (L_i(t) / L_i(1 - t)) ≥ 0` a.e. on `(0, 1)`, and for
nodes `0 ≤ η_0 < ... < η_n ≤ 1` satisfying `η_n - η_0 < 1`, there exist a unique `C > 0` and
unique interlacing `y` with `C * ∏ i, L_i |η_j - y_i| = α_j`. -/
theorem abstract_logConcave_interpolation_periodic {n : ℕ}
    {L : Fin n → ℝ → ℝ} (hL : ∀ i, IsStrictlyLogConcaveFactor (L i))
    (hlim0 : ∀ i, Filter.Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ i, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ deriv (fun s ↦ Real.log (L i s / L i (1 - s))) t)
    {η : Fin (n + 1) → ℝ} (hη0 : 0 ≤ η 0) (hη : StrictMono η) (hηn : η (Fin.last n) ≤ 1)
    (hgap : η (Fin.last n) - η 0 < 1) {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧
      (∀ i : Fin n, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
      ∀ j : Fin (n + 1), cy.1 * (∏ i : Fin n, L i |η j - cy.2 i|) = α j := by
  let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
  have hL_lc : ∀ i, IsLogConcaveFactor (L i) := fun i ↦ (hL i).isLogConcaveFactor
  have hK : ∀ i, IsSingularKernel (K i) := fun i ↦ (hL_lc i).isSingularKernel_log_abs (hlim0 i)
  have hSC : ∀ i, IsStrictConcaveKernel (K i) :=
    fun i ↦ (hL i).isStrictConcaveKernel_log_abs (hlim0 i)
  have hPM0 : ∀ i, SatisfiesPM 0 (K i) :=
    fun i ↦ (satisfiesPM_log_abs_iff_ae_deriv (hL_lc i) (hlim0 i)).mpr (hderiv i)
  let J := fieldOfNodes η
  have hJ : IsFieldFunction n J := isFieldFunction_fieldOfNodes hη0 hη hηn hgap
  have hJ_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ Set.range η, J t = ⊥ :=
    fun t ⟨_, hnt⟩ ↦ (fieldOfNodes_apply η t).trans (ite_eq_right hnt)
  have hJ_zero : ∀ j : Fin (n + 1), J (η j) = 0 :=
    fun j ↦ (fieldOfNodes_apply η (η j)).trans (ite_eq_left ⟨j, rfl⟩)
  have hJ_end : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J := by
    by_cases h0 : 0 < η 0
    · have hbot : ∀ t < η 0, J t = ⊥ := fun t ht ↦ (fieldOfNodes_apply η t).trans
        (ite_eq_right fun ⟨j, hj⟩ ↦ (hη.monotone (Fin.zero_le j)).not_gt (hj ▸ ht))
      exact Or.inl ((satisfiesFieldZeroBot_iff J).mpr ⟨hbot 0 h0,
        (tendsto_const_nhds (x := (⊥ : EReal))).congr'
          (by filter_upwards [Ioo_mem_nhdsGT h0] with t ht; exact (hbot t ht.2).symm)⟩)
    · have hηn_lt : η (Fin.last n) < 1 := by linarith
      have hbot : ∀ t, η (Fin.last n) < t → J t = ⊥ := fun t ht ↦ (fieldOfNodes_apply η t).trans
        (ite_eq_right fun ⟨j, hj⟩ ↦ (hη.monotone (Fin.le_last j)).not_gt (hj ▸ ht))
      exact Or.inr ((satisfiesFieldOneBot_iff J).mpr ⟨hbot 1 hηn_lt,
        (tendsto_const_nhds (x := (⊥ : EReal))).congr'
          (by filter_upwards [Ioo_mem_nhdsLT hηn_lt] with t ht; exact (hbot t ht.1).symm)⟩)
  exact interpolation_of_homeomorph hL_lc hlim0 hη0 hη hηn hJ_bot hJ_zero
    (periodicDiffFunHomeomorph hK hSC hPM0 hJ hJ_end)
    (periodicDiffFunHomeomorph_apply hK hSC hPM0 hJ hJ_end) hα

/-- Erratum counterexample for `arXiv:2112.11029v3`, Theorem 9.6 (`thm:abstint2`):
`L(t) = min (3 * t) 1` on `[0, 1]` (extended by `0`) is a log-concave factor with `L 0 = 0`,
`L(t) → 0` as `t ↓ 0`, and `d/dt log (L(t)/L(1 - t)) ≥ 0` a.e. on `(0, 1)` (though not strictly
log-concave), yet for `n = 1`, `η = ![1/8, 7/8]`, and `α = ![1, 1]`, every `y₀ ∈ (11/24, 13/24)`
with `C = 1` solves the interpolation problem, violating uniqueness. -/
theorem abstint2_counterexample_not_strictly_logConcave :
    ∃ (L : ℝ → ℝ) (η α : Fin 2 → ℝ),
      IsLogConcaveFactor L ∧ L 0 = 0 ∧ Filter.Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      (∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
        0 ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t) ∧
      0 ≤ η 0 ∧ StrictMono η ∧ η (Fin.last 1) ≤ 1 ∧ η (Fin.last 1) - η 0 < 1 ∧
      (∀ j, 0 < α j) ∧
      (∀ y₀ ∈ Set.Ioo (11 / 24 : ℝ) (13 / 24),
        (∀ i : Fin 1, η i.castSucc < (![y₀] : Fin 1 → ℝ) i ∧
          (![y₀] : Fin 1 → ℝ) i < η i.succ) ∧
        ∀ j : Fin 2, (1 : ℝ) * (∏ i : Fin 1, L |η j - ![y₀] i|) = α j) ∧
      ¬ ∃! cy : ℝ × (Fin 1 → ℝ), 0 < cy.1 ∧
        (∀ i : Fin 1, η i.castSucc < cy.2 i ∧ cy.2 i < η i.succ) ∧
        ∀ j : Fin 2, cy.1 * (∏ i : Fin 1, L |η j - cy.2 i|) = α j := by
  let L : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then min (3 * t) 1 else 0
  let η : Fin 2 → ℝ := ![1 / 8, 7 / 8]; let α : Fin 2 → ℝ := ![1, 1]
  have hL_icc : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → L t = min (3 * t) 1 := fun ht ↦ ite_eq_left ht
  have hL_eq_3 : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → 3 * t ≤ 1 → L t = 3 * t :=
    fun ht h ↦ (hL_icc ht).trans (min_eq_left h)
  have hL_eq_1 : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ 3 * t → L t = 1 :=
    fun ht h ↦ (hL_icc ht).trans (min_eq_right h)
  have hL_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L t :=
    fun t ht ↦ (hL_icc ht).symm ▸ le_min (by linarith [ht.1]) zero_le_one
  have hL : IsLogConcaveFactor L := (isLogConcaveFactor_iff L).mpr ⟨hL_nn, fun t ht ↦ by
    rw [hL_icc (Set.Ioo_subset_Icc_self ht)]; exact lt_min (by linarith [ht.1]) zero_lt_one,
    fun x hx y hy a b ha hb hab ↦ by
      have hcomb : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
      have hgm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hL_nn x hx) (hL_nn y hy) hab
      rw [hL_icc hcomb]
      refine le_min ?_ ((mul_le_mul
        (Real.rpow_le_one (hL_nn x hx) ((hL_icc hx).le.trans (min_le_right _ _)) ha.le)
        (Real.rpow_le_one (hL_nn y hy) ((hL_icc hy).le.trans (min_le_right _ _)) hb.le)
        (Real.rpow_nonneg (hL_nn y hy) _) zero_le_one).trans_eq (mul_one 1))
      nlinarith [mul_le_mul_of_nonneg_left ((hL_icc hx).le.trans (min_le_left _ _)) ha.le,
        mul_le_mul_of_nonneg_left ((hL_icc hy).le.trans (min_le_left _ _)) hb.le]⟩
  have hlim0 : Filter.Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ 3 * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ 3 * t) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    exact htend.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with t ht
      exact (hL_eq_3 ⟨ht.1.le, by linarith [ht.2]⟩ (by linarith [ht.2])).symm)
  have hderiv : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t := by
    filter_upwards [(MeasureTheory.ae_iff).mpr (by simp : volume {t : ℝ | ¬ t ≠ 1 / 3} = 0),
      (MeasureTheory.ae_iff).mpr (by simp : volume {t : ℝ | ¬ t ≠ 2 / 3} = 0)] with t ht13 ht23 ht
    rcases lt_or_gt_of_ne ht13 with ht_lt13 | ht_gt13
    · have hev : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t] fun s ↦ Real.log (3 * s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht_lt13] with s hs
        rw [hL_eq_3 ⟨hs.1.le, by linarith [hs.2]⟩ (by linarith [hs.2]),
          hL_eq_1 ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith [hs.2]), div_one]
      have hd := (Real.hasDerivAt_log (by linarith [ht.1] : 3 * t ≠ 0)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      exact mul_nonneg (inv_nonneg.mpr (by linarith [ht.1])) (by norm_num)
    · rcases lt_or_gt_of_ne ht23 with ht_lt23 | ht_gt23
      · have hev : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds ht_gt13 ht_lt23] with s hs
          rw [hL_eq_1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.1]),
            hL_eq_1 ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith [hs.2]),
            div_one, Real.log_one]
        rw [((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv]
      · have hev : (fun s ↦ Real.log (L s / L (1 - s))) =ᶠ[𝓝 t]
            fun s ↦ -Real.log (3 * (1 - s)) := by
          filter_upwards [Ioo_mem_nhds ht_gt23 ht.2] with s hs
          rw [hL_eq_1 ⟨by linarith [hs.1], hs.2.le⟩ (by linarith [hs.1]),
            hL_eq_3 ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith [hs.1]),
            Real.log_div one_ne_zero (by linarith [hs.2]), Real.log_one, zero_sub]
        have hd_log := (Real.hasDerivAt_log (by linarith [ht.2] : 3 * (1 - t) ≠ 0)).comp t
          (by simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (3 : ℝ))
        rw [(hd_log.neg.congr_of_eventuallyEq hev).deriv]
        nlinarith [inv_pos.mpr (show 0 < 3 * (1 - t) by linarith [ht.2])]
  have hsol : ∀ y₀ ∈ Set.Ioo (11 / 24 : ℝ) (13 / 24),
      (∀ i : Fin 1, η i.castSucc < (![y₀] : Fin 1 → ℝ) i ∧ (![y₀] : Fin 1 → ℝ) i < η i.succ) ∧
      ∀ j : Fin 2, (1 : ℝ) * (∏ i : Fin 1, L |η j - ![y₀] i|) = α j := fun y₀ hy₀ ↦
    ⟨fun i ↦ by fin_cases i; dsimp [η]; exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
      Fin.forall_fin_two.mpr ⟨by
        simp only [Fin.prod_univ_one, η, α, one_mul, Matrix.cons_val_zero]
        rw [abs_of_neg (by linarith [hy₀.1])]
        exact hL_eq_1 ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩ (by linarith [hy₀.1]), by
        simp only [Fin.prod_univ_one, η, α, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_pos (by linarith [hy₀.2])]
        exact hL_eq_1 ⟨by linarith [hy₀.2], by linarith [hy₀.1]⟩ (by linarith [hy₀.2])⟩⟩
  refine ⟨L, η, α, hL, by dsimp [L]; simp, hlim0, hderiv, by norm_num [η],
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [η], by norm_num [η],
    by norm_num [η], Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, hsol, ?_⟩
  rintro ⟨_, _, huniq⟩
  have h1 := huniq (1, ![23 / 48]) ⟨one_pos, hsol _ (by norm_num)⟩
  have h2 := huniq (1, ![25 / 48]) ⟨one_pos, hsol _ (by norm_num)⟩
  exact absurd (congrFun (congrArg Prod.snd (h1.trans h2.symm)) 0) (by norm_num)

end Papers.arxiv_2112_11029
