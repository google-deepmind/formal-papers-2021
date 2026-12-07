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

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2112_11029.InterpolationLagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Moving Node Hermite--Fejér Interpolation

Subsection 9.3 of Farkas, Nagy, and Révész, *A homeomorphism theorem for sums of translates*
(`arXiv:2112.11029v3`) under standard Lean axioms: `logField`, `hermiteFejer_of_homeomorph`,
`abstract_hermiteFejer_interpolation` (Theorem 9.9, `thm:abstrMP`), Remark 9.10 (`rem:abstMP`),
`mycielski_paszkowski_interpolation` (Theorem 9.8, `thm:eredetiMP`),
`weighted_mycielski_paszkowski_interpolation` / `_nat` (Theorem 9.11, `thm:weightedMP`), and
counterexamples.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory

/-! ### Simplex, extended node, and factor helpers -/

private lemma extNode_castSucc_eq {n : ℕ} (y : Fin n → ℝ) {j : Fin (n + 1)} (hj : j.1 ≠ 0) :
    extNode y j.castSucc = y ⟨j.1 - 1, by have h := j.2; omega⟩ := by
  rw [show j.castSucc = (⟨j.1 - 1, by have h := j.2; omega⟩ : Fin n).castSucc.succ from
    Fin.ext (by simp; omega), extNode_succ_castSucc]

private lemma extNode_succ_eq {n : ℕ} (y : Fin n → ℝ) {j : Fin (n + 1)} (hj : j.1 < n) :
    extNode y j.succ = y ⟨j.1, hj⟩ := by
  rw [show j.succ = (⟨j.1, hj⟩ : Fin n).castSucc.succ from Fin.ext rfl, extNode_succ_castSucc]

private lemma relIntIcc_gt_node {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {z : ℝ} (hz : z ∈ relIntIcc (nodeInterval y j)) (hj : 0 < j.1) :
    y ⟨j.1 - 1, by have := j.2; omega⟩ < z := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz
  exact (extNode_castSucc_eq y hj.ne' ▸ hz.2.1)
    (extNode_castSucc_eq y hj.ne' ▸ ((mem_openSimplex_iff.mp hy).1 _).1)

private lemma relIntIcc_lt_node {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {z : ℝ} (hz : z ∈ relIntIcc (nodeInterval y j)) (hj : j.1 < n) :
    z < y ⟨j.1, hj⟩ := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz
  exact (extNode_succ_eq y hj ▸ hz.2.2) (extNode_succ_eq y hj ▸ ((mem_openSimplex_iff.mp hy).1 _).2)

private lemma abs_sub_mem_Icc {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin n) : |t - y k| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1, ((mem_openSimplex_iff.mp hy).1 k).2],
    by linarith [ht.2, ((mem_openSimplex_iff.mp hy).1 k).1]⟩⟩

private lemma sub_mem_Ioo_union {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : ∀ k, t ≠ y k) (k : Fin n) :
    t - y k ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := (lt_or_gt_of_ne (hne k)).elim
  (fun h ↦ Or.inl ⟨by linarith [ht.1, ((mem_openSimplex_iff.mp hy).1 k).2], sub_neg.mpr h⟩)
  (fun h ↦ Or.inr ⟨sub_pos.mpr h, by linarith [ht.2, ((mem_openSimplex_iff.mp hy).1 k).1]⟩)

private lemma prod_sub_pow_eq_sign {n : ℕ} {ν : Fin n → ℕ} {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) {z : Fin (n + 1) → ℝ}
    (hz : ∀ j, z j ∈ relIntIcc (nodeInterval y j)) (j : Fin (n + 1)) :
    ∏ k : Fin n, (z j - y k) ^ ν k = (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter
      (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * ∏ k : Fin n, |z j - y k| ^ (ν k : ℝ) := by
  have hy_sm := (mem_openSimplex_iff.mp hy).2
  have hterm : ∀ k : Fin n, (z j - y k) ^ ν k =
      (if j.1 ≤ k.1 then (-1 : ℝ) ^ ν k else 1) * |z j - y k| ^ (ν k : ℝ) := fun k ↦ by
    rw [Real.rpow_natCast]; by_cases hjk : j.1 ≤ k.1
    · have hlt := (relIntIcc_lt_node hy (hz j) (lt_of_le_of_lt hjk k.2)).trans_le
        (hy_sm.monotone (Fin.mk_le_mk.mpr hjk : ⟨j.1, lt_of_le_of_lt hjk k.2⟩ ≤ k))
      conv_lhs => rw [show z j - y k = (-1) * -(z j - y k) by ring, mul_pow]
      rw [ite_eq_left hjk, abs_of_neg (sub_neg.mpr hlt)]
    · have hk := k.2; have hj := j.2
      have hlt := (hy_sm.monotone (Fin.mk_le_mk.mpr (by omega : k.1 ≤ j.1 - 1) :
        k ≤ ⟨j.1 - 1, by omega⟩)).trans_lt (relIntIcc_gt_node hy (hz j) (by omega))
      rw [ite_eq_right hjk, one_mul, abs_of_pos (sub_pos.mpr hlt)]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_pow_eq_pow_sum]

private lemma pow_rpow_isLogConcaveFactor {ν : ℝ} (hν : 0 < ν) :
    IsLogConcaveFactor (fun t : ℝ ↦ t ^ ν) ∧ Tendsto (fun t : ℝ ↦ t ^ ν) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 4 * ν ≤ deriv (fun s ↦ Real.log ((s ^ ν) / ((1 - s) ^ ν))) t := by
  refine ⟨(isLogConcaveFactor_iff _).mpr ⟨fun _ ht ↦ Real.rpow_nonneg ht.1 _,
      fun _ ht ↦ Real.rpow_pos_of_pos ht.1 _, fun x hx y hy a b ha hb hab ↦ by
        rw [← Real.rpow_mul hx.1, ← Real.rpow_mul hy.1, mul_comm ν a, mul_comm ν b,
          Real.rpow_mul hx.1, Real.rpow_mul hy.1]
        exact (Real.mul_rpow (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hy.1 _)).symm.trans_le
          (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hy.1 _))
            (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx.1 hy.1 hab) hν.le)⟩,
    by simpa [Real.zero_rpow hν.ne'] using
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).tendsto.mono_left nhdsWithin_le_nhds,
    fun t ht ↦ ?_⟩
  have hev : (fun s ↦ Real.log ((s ^ ν) / ((1 - s) ^ ν))) =ᶠ[𝓝 t]
      fun s ↦ ν * (Real.log s - Real.log (1 - s)) :=
    Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
      dsimp only; rw [Real.log_div (Real.rpow_pos_of_pos hs.1 _).ne' (Real.rpow_pos_of_pos
        (sub_pos.mpr hs.2) _).ne', Real.log_rpow hs.1, Real.log_rpow (sub_pos.mpr hs.2)]; ring
  rw [((((Real.hasDerivAt_log ht.1.ne').sub ((Real.hasDerivAt_log (sub_pos.mpr ht.2).ne').comp t
    ((hasDerivAt_id t).const_sub (1 : ℝ)))).const_mul ν).congr_of_eventuallyEq hev).deriv]
  have heq : t⁻¹ + (1 - t)⁻¹ - 4 = (2 * t - 1) ^ 2 / (t * (1 - t)) := by
    field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']; ring
  nlinarith [hν, show ν * (t⁻¹ - -(1 - t)⁻¹) = ν * (t⁻¹ + (1 - t)⁻¹) by ring,
    div_nonneg (sq_nonneg (2 * t - 1)) (mul_pos ht.1 (sub_pos.mpr ht.2)).le]

/-! ### Log-weight field `logField w` and homeomorphism extraction bridge -/

/-- Extended-real external field `J(t) = log (w t)` (`⊥` when `w t = 0`) for `w : ℝ → ℝ`. -/
noncomputable def logField (w : ℝ → ℝ) (t : ℝ) : EReal :=
  if w t = 0 then ⊥ else (Real.log (w t) : EReal)

/-- Unapplied unfolding equation for `logField`. -/
theorem logField_def :
    logField = fun w t ↦ if w t = 0 then ⊥ else (Real.log (w t) : EReal) := by rfl

/-- Evaluation formula for `logField`. -/
@[simp, grind =] theorem logField_apply (w : ℝ → ℝ) (t : ℝ) :
    logField w t = if w t = 0 then ⊥ else (Real.log (w t) : EReal) := by rfl

/-- If `w ≥ 0` is upper semicontinuous on `[0, 1]` and nonzero at `n + 1` points of `(0, 1)`,
then `logField w` is an external `n`-field function (`IsFieldFunction n`). -/
theorem isFieldFunction_logField {n : ℕ} {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Icc 0 1))
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1) :
    IsFieldFunction n (logField w) := by
  obtain ⟨M, hM⟩ := hw_usc.bddAbove_of_isCompact isCompact_Icc
  refine (isFieldFunction_iff n (logField w)).mpr ⟨⟨Real.log (max M 1), fun t ht ↦ ?_⟩, Or.inl ?_⟩
  · rw [logField_apply]; split_ifs with h; · exact bot_le
    · exact EReal.coe_le_coe_iff.mpr (Real.log_le_log (lt_of_le_of_ne (hw_nn t ht) (Ne.symm h))
        ((hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)))
  · obtain ⟨S, hS, hc⟩ := hw_supp; exact ⟨S, fun t ht ↦ ⟨(hS t ht).1, by
      rw [logField_apply, ite_eq_right (hS t ht).2]; exact EReal.coe_ne_bot _⟩, hc⟩

/-- If `w ≥ 0` is upper semicontinuous on `[0, 1]`, then `logField w` is upper semicontinuous on
`[0, 1]`. -/
theorem upperSemicontinuousOn_logField {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Icc 0 1)) :
    UpperSemicontinuousOn (logField w) (Icc 0 1) := by
  intro t ht b hb; by_cases htop : b = ⊤
  · subst htop; filter_upwards [self_mem_nhdsWithin] with s _
    rw [logField_apply]; split_ifs <;> [exact bot_lt_top; exact EReal.coe_lt_top _]
  · set β : ℝ := b.toReal
    have hβ : (β : EReal) = b := EReal.coe_toReal htop (ne_of_gt (bot_le.trans_lt hb))
    have hw_lt : w t < Real.exp β := by
      rw [logField_apply] at hb; split_ifs at hb with h; · rw [h]; exact Real.exp_pos β
      · exact (Real.log_lt_iff_lt_exp (lt_of_le_of_ne (hw_nn t ht) (Ne.symm h))).mp
          (EReal.coe_lt_coe_iff.mp (hβ.symm ▸ hb))
    filter_upwards [hw_usc t ht (Real.exp β) hw_lt, self_mem_nhdsWithin] with s hs hs01
    rw [logField_apply, ← hβ]; split_ifs with h0; · exact EReal.bot_lt_coe β
    · exact EReal.coe_lt_coe_iff.mpr ((Real.log_lt_iff_lt_exp
        (lt_of_le_of_ne (hw_nn s hs01) (Ne.symm h0))).mpr hs)

private lemma sumTranslates_logField_eq {n : ℕ} {K F : Fin n → ℝ → ℝ}
    (hFK : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, 0 < F i s ∧ K i s = Real.log (F i s))
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hw0 : w t ≠ 0) (hne : ∀ k, t ≠ y k) :
    sumTranslates K (logField w) y t = ((Real.log (w t * ∏ k, F k (t - y k)) : ℝ) : EReal) := by
  have hFp : ∀ k, 0 < F k (t - y k) := fun k ↦ (hFK k _ (sub_mem_Ioo_union hy ht hne k)).1
  rw [sumTranslates_apply, logField_apply, ite_eq_right hw0,
    pureSumTranslates_eq_coe_of_sub_mem_Ioo (fun k ↦ (sub_mem_Ioo_union hy ht hne k).elim
      (fun h ↦ ⟨h.1, h.2.trans zero_lt_one⟩) (fun h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1,
      h.2⟩)) hne, ← EReal.coe_add, Real.log_mul (lt_of_le_of_ne (hw_nn t ht) (Ne.symm hw0)).ne'
      (Finset.prod_pos fun k _ ↦ hFp k).ne', Real.log_prod fun k _ ↦ (hFp k).ne']
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ (hFK k _ (sub_mem_Ioo_union hy ht hne k)).2

private lemma intervalMaxEReal_logField_eq {n : ℕ} {K F : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i))
    (hFK : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, 0 < F i s ∧ K i s = Real.log (F i s))
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) {C : ℝ} (hC : 0 < C)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)} {z : ℝ}
    (hz_mem : z ∈ nodeInterval y j) (hzw : w z ≠ 0) (hz_ne : ∀ k, z ≠ y k)
    (hmax : IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, F k (t - y k)) (nodeInterval y j) z) :
    intervalMaxEReal K (logField w) y j =
      ((Real.log (w z * ∏ k : Fin n, F k (z - y k)) : ℝ) : EReal) := by
  have hyc := openSimplex_subset_closedSimplex n hy; rw [intervalMaxEReal_apply]
  refine le_antisymm (sSup_le ?_) ((sumTranslates_logField_eq hFK hw_nn hy
    (nodeInterval_subset_Icc hyc j hz_mem) hzw hz_ne) ▸ le_sSup ⟨z, hz_mem, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩; have ht01 := nodeInterval_subset_Icc hyc j ht
  by_cases hwt0 : w t = 0
  · rw [sumTranslates_apply, logField_apply, ite_eq_left hwt0, EReal.bot_add]; exact bot_le
  · by_cases hex : ∃ k : Fin n, t = y k
    · obtain ⟨k, rfl⟩ := hex; rw [sumTranslates_apply, pureSumTranslates_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, (hK k).kernelExt_zero,
        EReal.bot_add, EReal.add_bot]; exact bot_le
    · push Not at hex; rw [sumTranslates_logField_eq hFK hw_nn hy ht01 hwt0 hex,
        EReal.coe_le_coe_iff]
      have hm : C * w t * ∏ k, F k (t - y k) ≤ C * w z * ∏ k, F k (z - y k) := hmax ht
      rw [mul_assoc C (w t), mul_assoc C (w z)] at hm
      exact Real.log_le_log (mul_pos (lt_of_le_of_ne (hw_nn t ht01) (Ne.symm hwt0))
        (Finset.prod_pos fun k _ ↦ (hFK k _ (sub_mem_Ioo_union hy ht01 hex k)).1))
        (le_of_mul_le_mul_left hm hC)

/-- General extraction of a weighted moving-node Hermite--Fejér interpolant from a homeomorphism
`regularitySet K (logField w) ≃ₜ (Fin n → ℝ)` acting as `diffFun K (logField w)`. -/
theorem hermiteFejer_of_homeomorph {n : ℕ} {K F : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hF0 : ∀ i, F i 0 = 0)
    (hFK : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, 0 < F i s ∧ K i s = Real.log (F i s))
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Icc 0 1)) (hJ : IsFieldFunction n (logField w))
    (e : regularitySet K (logField w) ≃ₜ (Fin n → ℝ))
    (he_apply : ∀ x, e x = diffFun K (logField w) x.1) {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        (∀ j, cy.1 * w (z j) * ∏ k : Fin n, F k (z j - cy.2 k) = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ cy.1 * w t * ∏ k : Fin n, F k (t - cy.2 k))
          (nodeInterval cy.2 j) (z j)) := by
  let d : Fin n → ℝ := fun i ↦ Real.log (α i.succ / α i.castSucc); let x := e.symm d
  obtain ⟨hx_os, hx_nb⟩ := mem_regularitySet_iff.mp x.2
  have hx_cs := openSimplex_subset_closedSimplex n hx_os
  choose z hz_mem using fun j ↦ zLimitSet_nonempty hK hJ hx_cs (hx_nb j)
  have hz_rel : ∀ j, z j ∈ relIntIcc (nodeInterval x.1 j) := fun j ↦ by
    obtain ⟨_, hδ, _, _, _, _, hs⟩ := zqWindow_spec hK hJ hx_cs (hx_nb j)
    exact (hs x.1 hx_cs (by simp [hδ.le])).1 (zLimitSet_subset_zqWindow _ _ _ _ (hz_mem j))
  have hz_maxER : ∀ j, sumTranslates K (logField w) x.1 (z j) =
      intervalMaxEReal K (logField w) x.1 j := fun j ↦
    sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet hK hJ
      (upperSemicontinuousOn_logField hw_nn hw_usc) hx_cs (hx_nb j) (hz_mem j)
  have hz01 : ∀ j, z j ∈ Icc (0 : ℝ) 1 :=
    fun j ↦ nodeInterval_subset_Icc hx_cs j (relIntIcc_subset _ (hz_rel j))
  have hzw0 : ∀ j, w (z j) ≠ 0 := fun j hw0 ↦ hx_nb j <| by
    rw [← hz_maxER j, sumTranslates_apply, logField_apply, ite_eq_left hw0, EReal.bot_add]
  have hz_ne : ∀ j k, z j ≠ x.1 k :=
    fun j k heq ↦ not_mem_relIntIcc_nodeInterval_node hx_os j k (heq ▸ hz_rel j)
  let G₁ : ℝ → ℝ := fun t ↦ w t * ∏ k : Fin n, F k (t - x.1 k)
  have hG₁_pos : ∀ j, 0 < G₁ (z j) := fun j ↦ mul_pos (lt_of_le_of_ne (hw_nn _ (hz01 j))
    (Ne.symm (hzw0 j))) (Finset.prod_pos fun k _ ↦
      (hFK k _ (sub_mem_Ioo_union hx_os (hz01 j) (hz_ne j) k)).1)
  have hm_eq_log : ∀ j, intervalMax K (logField w) x.1 j = Real.log (G₁ (z j)) := fun j ↦
    EReal.coe_eq_coe_iff.mp ((coe_intervalMax (hx_nb j) (intervalMaxEReal_ne_top
      (fun i ↦ (hK i).isKernelFunction) hJ hx_cs j)).trans ((hz_maxER j).symm.trans
      (sumTranslates_logField_eq hFK hw_nn hx_os (hz01 j) (hzw0 j) (hz_ne j))))
  have hratio : ∀ j : Fin (n + 1), G₁ (z j) / G₁ (z 0) = α j / α 0 := fun j ↦ by
    induction j using Fin.inductionOn with
    | zero => rw [div_self (hG₁_pos 0).ne', div_self (hα 0).ne']
    | succ i ih =>
      have hdi := (diffFun_apply K (logField w) x.1 i).symm.trans
        (congrFun ((he_apply x).symm.trans (e.apply_symm_apply d)) i)
      rw [hm_eq_log i.succ, hm_eq_log i.castSucc,
        ← Real.log_div (hG₁_pos i.succ).ne' (hG₁_pos i.castSucc).ne'] at hdi
      have hstep := Real.log_injOn_pos (div_pos (hG₁_pos i.succ) (hG₁_pos i.castSucc))
        (div_pos (hα i.succ) (hα i.castSucc)) hdi
      rw [show G₁ (z i.succ) / G₁ (z 0) = (G₁ (z i.succ) / G₁ (z i.castSucc)) *
        (G₁ (z i.castSucc) / G₁ (z 0)) by
          field_simp [(hG₁_pos i.castSucc).ne', (hG₁_pos 0).ne'], hstep, ih]
      field_simp [(hα i.castSucc).ne', (hα 0).ne']
  let C : ℝ := α 0 / G₁ (z 0); have hC_pos : 0 < C := div_pos (hα 0) (hG₁_pos 0)
  refine ⟨(C, x.1), ⟨hC_pos, hx_os, z, hz_rel, fun j₁ j₂ hj ↦ by
      have hj2 := j₂.2; exact ((relIntIcc_lt_node hx_os (hz_rel j₁) (by omega)).trans_le
        ((mem_openSimplex_iff.mp hx_os).2.monotone (Fin.mk_le_mk.mpr (by omega)))).trans
        (relIntIcc_gt_node hx_os (hz_rel j₂) (by omega)),
    fun j ↦ by dsimp only; rw [mul_assoc C, show C * G₁ (z j) = α 0 * (G₁ (z j) / G₁ (z 0)) by
      dsimp [C]; ring, hratio j]; field_simp [(hα 0).ne'],
    fun j t ht ↦ by
      change C * w t * ∏ k, F k (t - x.1 k) ≤ C * w (z j) * ∏ k, F k (z j - x.1 k)
      rw [mul_assoc C (w t), mul_assoc C (w (z j))]; refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
      have ht01 := nodeInterval_subset_Icc hx_cs j ht; by_cases hwt0 : w t = 0
      · rw [hwt0, zero_mul]; exact (hG₁_pos j).le
      · by_cases hex : ∃ k : Fin n, t = x.1 k
        · obtain ⟨k, htk⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [htk, sub_self, hF0 k]), mul_zero]
          exact (hG₁_pos j).le
        · push Not at hex
          exact (Real.log_le_log_iff (mul_pos (lt_of_le_of_ne (hw_nn t ht01) (Ne.symm hwt0))
            (Finset.prod_pos fun k _ ↦ (hFK k _ (sub_mem_Ioo_union hx_os ht01 hex k)).1))
            (hG₁_pos j)).mp (EReal.coe_le_coe_iff.mp <| by
              rw [← sumTranslates_logField_eq hFK hw_nn hx_os ht01 hwt0 hex,
                ← sumTranslates_logField_eq hFK hw_nn hx_os (hz01 j) (hzw0 j) (hz_ne j),
                hz_maxER j, intervalMaxEReal_apply]; exact le_sSup ⟨t, ht, rfl⟩)⟩, ?_⟩
  rintro ⟨C', y'⟩ ⟨hC'_pos, hy'_os, z', hz'_rel, _, heq', hmax'⟩
  have hm'_eq : ∀ j, intervalMaxEReal K (logField w) y' j = ((Real.log (α j / C') : ℝ) : EReal) :=
    fun j ↦ by
      have hz'w0 : w (z' j) ≠ 0 := fun h0 ↦ by
        have h := heq' j; dsimp only at h; rw [h0, mul_zero, zero_mul] at h; linarith [hα j]
      rw [← show w (z' j) * ∏ k : Fin n, F k (z' j - y' k) = α j / C' from
        eq_div_of_mul_eq hC'_pos.ne' (by simpa only [mul_assoc, mul_comm C'] using heq' j)]
      exact intervalMaxEReal_logField_eq hK hFK hw_nn hC'_pos hy'_os
        (relIntIcc_subset _ (hz'_rel j)) hz'w0
        (fun k heq ↦ not_mem_relIntIcc_nodeInterval_node hy'_os j k (heq ▸ hz'_rel j)) (hmax' j)
  have hy'_reg : y' ∈ regularitySet K (logField w) :=
    (mem_regularitySet_iff).mpr ⟨hy'_os, fun j ↦ by rw [hm'_eq j]; exact EReal.coe_ne_bot _⟩
  have hy_eq : y' = x.1 := congrArg Subtype.val (e.injective (a₁ := ⟨y', hy'_reg⟩) (a₂ := x) (by
    rw [he_apply ⟨y', hy'_reg⟩, show e x = d from e.apply_symm_apply d]; ext i
    rw [diffFun_apply, intervalMax_apply, intervalMax_apply, hm'_eq i.succ, hm'_eq i.castSucc,
      EReal.toReal_coe, EReal.toReal_coe, ← Real.log_div (div_pos (hα i.succ) hC'_pos).ne'
        (div_pos (hα i.castSucc) hC'_pos).ne', div_div_div_cancel_right₀ hC'_pos.ne']))
  subst hy_eq; have h1 := hm'_eq 0
  rw [← coe_intervalMax (hx_nb 0) (intervalMaxEReal_ne_top (fun i ↦ (hK i).isKernelFunction)
    hJ hx_cs 0), EReal.coe_eq_coe_iff, hm_eq_log 0,
    show G₁ (z 0) = α 0 / C by dsimp [C]; field_simp [(hG₁_pos 0).ne', (hα 0).ne']] at h1
  exact Prod.ext (inv_injective (mul_left_cancel₀ (hα 0).ne' (by
    simpa [div_eq_mul_inv] using Real.log_injOn_pos (div_pos (hα 0) hC'_pos)
      (div_pos (hα 0) hC_pos) h1.symm))) rfl

/-! ### Theorem 9.9 (`thm:abstrMP`): Abstract moving-node Hermite--Fejér interpolation -/

/-- Repaired Theorem 9.9 (`thm:abstrMP`): for log-concave factors `L_i` on `[0, 1]` with
`L_i 0 = 0`, `Tendsto (L i) (𝓝[>] 0) (𝓝 0)`, and `d/dt log (L_i(t)/L_i(1 - t)) ≥ c > 0`
a.e. on `(0, 1)`, an upper semicontinuous weight `w ≥ 0` on `[0, 1]` with `n + 1` nonzero values
in `(0, 1)`, and `α_j > 0`, there exist unique `C > 0` and `y ∈ openSimplex n` with interlaced
maximizers `z_j` satisfying `C * w(z_j) * ∏ k, L_k |z_j - y_k| = α_j`. -/
theorem abstract_hermiteFejer_interpolation {n : ℕ} {c : ℝ} (hc : 0 < c)
    {L : Fin n → ℝ → ℝ} (hL : ∀ i, IsLogConcaveFactor (L i)) (hL0 : ∀ i, L i 0 = 0)
    (hlim0 : ∀ i, Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ i, ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      c ≤ deriv (fun s ↦ Real.log (L i s / L i (1 - s))) t)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Icc 0 1))
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        (∀ j, cy.1 * w (z j) * ∏ k : Fin n, L k |z j - cy.2 k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ cy.1 * w t * ∏ k : Fin n, L k |t - cy.2 k|)
          (nodeInterval cy.2 j) (z j)) := by
  let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
  have hK : ∀ i, IsSingularKernel (K i) := fun i ↦ (hL i).isSingularKernel_log_abs (hlim0 i)
  have hPM : ∀ i, SatisfiesPM c (K i) :=
    fun i ↦ (satisfiesPM_log_abs_iff_ae_deriv (hL i) (hlim0 i)).mpr (hderiv i)
  have hJ := isFieldFunction_logField hw_nn hw_usc hw_supp
  exact hermiteFejer_of_homeomorph hK (fun i ↦ by rw [abs_zero, hL0 i])
    (fun i s hs ↦ ⟨(hL i).pos_Ioo ⟨abs_pos.mpr (hs.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')),
      abs_lt.mpr (hs.elim (fun h ↦ ⟨h.1, h.2.trans zero_lt_one⟩)
        (fun h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩))⟩, rfl⟩)
    hw_nn hw_usc hJ (diffFunHomeomorph hc hK hPM hJ) (diffFunHomeomorph_apply hc hK hPM hJ) hα

/-! ### Remark 9.10 (`rem:abstMP`): Derivative, monotonicity, uniqueness, and boundary criteria -/

/-- Remark 9.10(1) (`rem:abstMP`): an interior maximizer
`z ∈ relIntIcc (nodeInterval y j) ∩ (0, 1)` where `G` is differentiable satisfies
`deriv G z = 0`. -/
theorem isMaxOn_nodeInterval_deriv_eq_zero {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {G : ℝ → ℝ} {z : ℝ} (hz_rel : z ∈ relIntIcc (nodeInterval y j))
    (hz01 : z ∈ Ioo (0 : ℝ) 1) (hmax : IsMaxOn G (nodeInterval y j) z)
    (hdiff : DifferentiableAt ℝ G z) : deriv G z = 0 := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz_rel
  have hyc := openSimplex_subset_closedSimplex n hy
  have hloc : IsLocalMax G z := Eventually.mono (Ioo_mem_nhds
    ((eq_or_lt_of_le (extNode_mem_Icc hyc j.castSucc).1).elim (fun h ↦ h ▸ hz01.1) hz_rel.2.1)
    ((eq_or_lt_of_le (extNode_mem_Icc hyc j.succ).2).elim (fun h ↦ h ▸ hz01.2) hz_rel.2.2))
    fun _ ht ↦ hmax (mem_nodeInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)
  simpa using congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1)
    (hloc.hasFDerivAt_eq_zero hdiff.hasDerivAt.hasFDerivAt)

/-- Remark 9.10(1) (`rem:abstMP`, left derivative): at a positive maximizer `z > 0` in
`relIntIcc (nodeInterval y j)`, left-differentiability gives `0 ≤ derivWithin G (Iic z) z`. -/
theorem isMaxOn_nodeInterval_leftDeriv_nonneg {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {G : ℝ → ℝ} {z : ℝ} (hz_rel : z ∈ relIntIcc (nodeInterval y j))
    (hz_pos : 0 < z) (hmax : IsMaxOn G (nodeInterval y j) z)
    (hdiff : DifferentiableWithinAt ℝ G (Iic z) z) : 0 ≤ derivWithin G (Iic z) z := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz_rel
  have ha := (eq_or_lt_of_le (extNode_mem_Icc (openSimplex_subset_closedSimplex n hy)
    j.castSucc).1).elim (fun h ↦ h ▸ hz_pos) hz_rel.2.1
  refine ge_of_tendsto (by simpa [show Iic z \ {z} = Iio z by ext t; simp [lt_iff_le_and_ne]]
    using hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt) (Eventually.mono
    (Ioo_mem_nhdsLT ha) fun t ht ↦ ?_)
  rw [slope_def_field]; exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (mem_nodeInterval_iff.mpr
    ⟨ht.1.le, ht.2.le.trans (mem_nodeInterval_iff.mp hz_rel.1).2⟩))) (sub_nonpos.mpr ht.2.le)

/-- Remark 9.10(1) (`rem:abstMP`, right derivative): at a maximizer `z < 1` in
`relIntIcc (nodeInterval y j)`, right-differentiability gives `derivWithin G (Ici z) z ≤ 0`. -/
theorem isMaxOn_nodeInterval_rightDeriv_nonpos {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {G : ℝ → ℝ} {z : ℝ} (hz_rel : z ∈ relIntIcc (nodeInterval y j))
    (hz_lt : z < 1) (hmax : IsMaxOn G (nodeInterval y j) z)
    (hdiff : DifferentiableWithinAt ℝ G (Ici z) z) : derivWithin G (Ici z) z ≤ 0 := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz_rel
  have hb := (eq_or_lt_of_le (extNode_mem_Icc (openSimplex_subset_closedSimplex n hy)
    j.succ).2).elim (fun h ↦ h ▸ hz_lt) hz_rel.2.2
  refine le_of_tendsto (by simpa [show Ici z \ {z} = Ioi z by ext t; simp [lt_iff_le_and_ne]]
    using hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt) (Eventually.mono
    (Ioo_mem_nhdsGT hb) fun t ht ↦ ?_)
  rw [slope_def_field]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax
    (mem_nodeInterval_iff.mpr ⟨(mem_nodeInterval_iff.mp hz_rel.1).1.trans ht.1.le, ht.2.le⟩)))
    (sub_nonneg.mpr ht.1.le)

private lemma abs_sub_le_endpoints {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n) (k : Fin n) :
    (∀ t ∈ nodeInterval y 0, |t - y k| = y k - t ∧ |t - y k| ≤ |0 - y k|) ∧
      (∀ t ∈ nodeInterval y (Fin.last n), |t - y k| = t - y k ∧ |t - y k| ≤ |1 - y k|) := by
  have hy_Ioo := (mem_openSimplex_iff.mp hy).1 k; have hy_sm := (mem_openSimplex_iff.mp hy).2
  have hyc := openSimplex_subset_closedSimplex n hy; refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hty : t ≤ y k := (extNode_succ_eq y (j := 0) k.pos ▸ (mem_nodeInterval_iff.mp ht).2).trans
      (hy_sm.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))
    rw [zero_sub, abs_neg, abs_of_pos hy_Ioo.1, abs_of_nonpos (sub_nonpos.mpr hty), neg_sub]
    exact ⟨rfl, by linarith [(nodeInterval_subset_Icc hyc 0 ht).1]⟩
  · have hkn := Fin.pos k
    have hyt : y k ≤ t := (hy_sm.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.2))).trans
      (extNode_castSucc_eq y (j := Fin.last n) (by dsimp; omega) ▸ (mem_nodeInterval_iff.mp ht).1)
    rw [abs_of_pos (sub_pos.mpr hy_Ioo.2), abs_of_nonneg (sub_nonneg.mpr hyt)]
    exact ⟨rfl, by linarith [(nodeInterval_subset_Icc hyc (Fin.last n) ht).2]⟩

/-- Remark 9.10(2) (`rem:abstMP`, weak monotonicity): when `w = 1` on `[0, 1]` and each `L_i` is
monotone on `[0, 1]`, `0` and `1` maximize `G` on `nodeInterval y 0` and
`nodeInterval y (Fin.last n)`. -/
theorem isMaxOn_zero_last_of_monotoneOn {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {L : Fin n → ℝ → ℝ}
    (hL_nn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L i t) (hL_mono : ∀ i, MonotoneOn (L i) (Icc 0 1))
    {w : ℝ → ℝ} (hw1 : ∀ t ∈ Icc (0 : ℝ) 1, w t = 1) {y : Fin n → ℝ} (hy : y ∈ openSimplex n) :
    IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|) (nodeInterval y 0) 0 ∧
      IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|) (nodeInterval y (Fin.last n)) 1 := by
  have hyc := openSimplex_subset_closedSimplex n hy
  have hstep : ∀ {j : Fin (n + 1)} {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1),
      (∀ k t, t ∈ nodeInterval y j → |t - y k| ≤ |e - y k|) →
      IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|) (nodeInterval y j) e :=
    fun {j} {e} he hle t ht ↦ by
      have ht01 := nodeInterval_subset_Icc hyc j ht
      change C * w t * ∏ k, L k |t - y k| ≤ C * w e * ∏ k, L k |e - y k|
      simp only [hw1 t ht01, hw1 e he, mul_one]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun k _ ↦ hL_nn k _ (abs_sub_mem_Icc hy ht01 k)) fun k _ ↦ hL_mono k
        (abs_sub_mem_Icc hy ht01 k) (abs_sub_mem_Icc hy he k) (hle k t ht)) hC
  exact ⟨hstep ⟨le_rfl, zero_le_one⟩ fun k t ht ↦ ((abs_sub_le_endpoints hy k).1 t ht).2,
    hstep ⟨zero_le_one, le_rfl⟩ fun k t ht ↦ ((abs_sub_le_endpoints hy k).2 t ht).2⟩

/-- Remark 9.10(2) (`rem:abstMP`, strict endpoint forcing): for `0 < n`, `w = 1` on `[0, 1]`,
monotone log-concave `L_i` with at least one strictly monotone `L_i`, boundary maximizers must be
`0` and `1`. -/
theorem eq_zero_last_of_strictMonoOn {n : ℕ} {C : ℝ} (hC : 0 < C) {L : Fin n → ℝ → ℝ}
    (hL : ∀ i, IsLogConcaveFactor (L i)) (hL_mono : ∀ i, MonotoneOn (L i) (Icc 0 1))
    (hL_strict : ∃ i : Fin n, StrictMonoOn (L i) (Icc 0 1))
    {w : ℝ → ℝ} (hw1 : ∀ t ∈ Icc (0 : ℝ) 1, w t = 1)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {z : Fin (n + 1) → ℝ} (hz0 : z 0 ∈ nodeInterval y 0)
    (hmax0 : IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|) (nodeInterval y 0) (z 0))
    (hzn : z (Fin.last n) ∈ nodeInterval y (Fin.last n))
    (hmaxn : IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|)
      (nodeInterval y (Fin.last n)) (z (Fin.last n))) : z 0 = 0 ∧ z (Fin.last n) = 1 := by
  obtain ⟨k₀, hk₀⟩ := hL_strict; have hyc := openSimplex_subset_closedSimplex n hy
  have hy_Ioo := (mem_openSimplex_iff.mp hy).1
  have hkill : ∀ {j : Fin (n + 1)} {zj e : ℝ}, zj ∈ nodeInterval y j →
      e ∈ nodeInterval y j → e ∈ Icc (0 : ℝ) 1 →
      IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|) (nodeInterval y j) zj →
      (zj ≠ e → (∀ k, |zj - y k| < |e - y k|) ∧ ∀ k, 0 < L k |e - y k|) → zj = e :=
    fun {j} {zj} {e} hzm hem he01 hmax hlt ↦ by_contra fun hne ↦ by
      obtain ⟨hcmp, hpos⟩ := hlt hne; have hz01 := nodeInterval_subset_Icc hyc j hzm
      have hprod : (∏ k : Fin n, L k |zj - y k|) < ∏ k : Fin n, L k |e - y k| := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (s := Finset.univ.erase k₀)
          (fun k _ ↦ (hL k).nonneg_Icc (abs_sub_mem_Icc hy hz01 k)) fun k _ ↦
          hL_mono k (abs_sub_mem_Icc hy hz01 k) (abs_sub_mem_Icc hy he01 k) (hcmp k).le)
          ((hL k₀).nonneg_Icc (abs_sub_mem_Icc hy hz01 k₀))).trans_lt (mul_lt_mul_of_pos_right
            (hk₀ (abs_sub_mem_Icc hy hz01 k₀) (abs_sub_mem_Icc hy he01 k₀) (hcmp k₀))
            (Finset.prod_pos fun k _ ↦ hpos k))
      have hm := hmax hem; change C * w e * _ ≤ C * w zj * _ at hm
      simp only [hw1 e he01, hw1 zj hz01, mul_one] at hm; linarith [mul_lt_mul_of_pos_left hprod hC]
  refine ⟨hkill hz0 (mem_nodeInterval_iff.mpr ⟨by rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl,
    extNode_zero], by simpa [extNode_zero] using
      (strictMono_extNode hy (Fin.castSucc_lt_succ (i := 0))).le⟩) ⟨le_rfl, zero_le_one⟩ hmax0
    fun hne ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩,
    hkill hzn (mem_nodeInterval_iff.mpr ⟨(extNode_mem_Icc hyc (Fin.last n).castSucc).2,
      by rw [Fin.succ_last, extNode_last]⟩) ⟨zero_le_one, le_rfl⟩ hmaxn
    fun hne ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have hz0_pos := lt_of_le_of_ne (nodeInterval_subset_Icc hyc 0 hz0).1 hne.symm
    rw [((abs_sub_le_endpoints hy k).1 _ hz0).1, zero_sub, abs_neg, abs_of_pos (hy_Ioo k).1]
    linarith
  · rw [zero_sub, abs_neg, abs_of_pos (hy_Ioo k).1]; exact (hL k).pos_Ioo (hy_Ioo k)
  · have hzn_lt := lt_of_le_of_ne (nodeInterval_subset_Icc hyc (Fin.last n) hzn).2 hne
    rw [((abs_sub_le_endpoints hy k).2 _ hzn).1, abs_of_pos (sub_pos.mpr (hy_Ioo k).2)]; linarith
  · rw [abs_of_pos (sub_pos.mpr (hy_Ioo k).2)]
    exact (hL k).pos_Ioo ⟨sub_pos.mpr (hy_Ioo k).2, by linarith [(hy_Ioo k).1]⟩

/-- Remark 9.10(4) (`rem:abstMP`): if `w` is log-concave on `[0, 1]` and either `w` is strictly
log-concave on `{t ∈ [0, 1] | w t ≠ 0}` or some `L_i` is strictly log-concave, then each interval
maximizer `z_j` in Theorem 9.9 is unique. -/
theorem unique_isMaxOn_nodeInterval_of_logConcave {n : ℕ} {C : ℝ} (hC : 0 < C)
    {L : Fin n → ℝ → ℝ} (hL : ∀ i, IsLogConcaveFactor (L i))
    (hL0 : ∀ i, L i 0 = 0) (hlim0 : ∀ i, Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (hw_usc : UpperSemicontinuousOn w (Icc 0 1))
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    (hw_lc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ,
      0 < a → 0 < b → a + b = 1 → (w x) ^ a * (w y) ^ b ≤ w (a * x + b * y))
    (hstrict : StrictConcaveOn ℝ {t ∈ Icc (0 : ℝ) 1 | w t ≠ 0} (fun t ↦ Real.log (w t)) ∨
      ∃ i : Fin n, IsStrictlyLogConcaveFactor (L i))
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) (j : Fin (n + 1)) {z₀ : ℝ}
    (hz₀_mem : z₀ ∈ nodeInterval y j)
    (hmax₀ : IsMaxOn (fun t ↦ C * w t * ∏ k : Fin n, L k |t - y k|) (nodeInterval y j) z₀)
    (hpos₀ : 0 < C * w z₀ * ∏ k : Fin n, L k |z₀ - y k|) :
    ∃! t : ℝ, t ∈ nodeInterval y j ∧
      IsMaxOn (fun s ↦ C * w s * ∏ k : Fin n, L k |s - y k|) (nodeInterval y j) t := by
  let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
  have hK : ∀ i, IsSingularKernel (K i) := fun i ↦ (hL i).isSingularKernel_log_abs (hlim0 i)
  have hFK : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, 0 < L i |s| ∧ K i s = Real.log (L i |s|) :=
    fun i s hs ↦ ⟨(hL i).pos_Ioo ⟨abs_pos.mpr (hs.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')),
      abs_lt.mpr (hs.elim (fun h ↦ ⟨h.1, h.2.trans zero_lt_one⟩)
        (fun h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩))⟩, rfl⟩
  have hyc := openSimplex_subset_closedSimplex n hy
  have hdom_conv : Convex ℝ {t ∈ Icc (0 : ℝ) 1 | w t ≠ 0} := fun u hu v hv a b ha hb hab ↦ by
    refine ⟨convex_Icc 0 1 hu.1 hv.1 ha hb hab, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | hapos; · simp [show b = 1 by linarith, hv.2]
    rcases eq_or_lt_of_le hb with rfl | hbpos; · simp [show a = 1 by linarith, hu.2]
    exact (mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (hw_nn u hu.1) (Ne.symm hu.2)) a)
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (hw_nn v hv.1) (Ne.symm hv.2)) b) |>.trans_le
      (hw_lc u hu.1 v hv.1 a b hapos hbpos hab)).ne'
  have hD_eq : {t ∈ nodeInterval y j | logField w t ≠ ⊥} =
      nodeInterval y j ∩ {t ∈ Icc (0 : ℝ) 1 | w t ≠ 0} := by
    ext t; simp only [mem_ofPred_eq, mem_inter_iff, logField_apply]
    exact ⟨fun ⟨ht, hnt⟩ ↦ ⟨ht, nodeInterval_subset_Icc hyc j ht, fun h ↦ hnt (ite_eq_left h)⟩,
      fun ⟨ht, _, hw0⟩ ↦ ⟨ht, by rw [ite_eq_right hw0]; exact EReal.coe_ne_bot _⟩⟩
  have hD_conv : Convex ℝ {t ∈ nodeInterval y j | logField w t ≠ ⊥} := hD_eq ▸
    (by rw [nodeInterval_def]; exact convex_Icc _ _ : Convex ℝ (nodeInterval y j)).inter hdom_conv
  have hJ_conc : ConcaveOn ℝ {t ∈ Icc (0 : ℝ) 1 | w t ≠ 0} (fun t ↦ (logField w t).toReal) :=
    ⟨hdom_conv, fun u hu v hv a b ha hb hab ↦ by
      have hc := hdom_conv hu hv ha hb hab; simp only [smul_eq_mul] at hc ⊢
      rw [logField_apply, logField_apply, logField_apply, ite_eq_right hu.2, ite_eq_right hv.2,
        ite_eq_right hc.2, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
      rcases eq_or_lt_of_le ha with rfl | hapos; · simp [show b = 1 by linarith]
      rcases eq_or_lt_of_le hb with rfl | hbpos; · simp [show a = 1 by linarith]
      have hwu := lt_of_le_of_ne (hw_nn u hu.1) (Ne.symm hu.2)
      have hwv := lt_of_le_of_ne (hw_nn v hv.1) (Ne.symm hv.2)
      have hle := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hwu a)
        (Real.rpow_pos_of_pos hwv b)) (hw_lc u hu.1 v hv.1 a b hapos hbpos hab)
      rwa [Real.log_mul (Real.rpow_pos_of_pos hwu a).ne' (Real.rpow_pos_of_pos hwv b).ne',
        Real.log_rpow hwu, Real.log_rpow hwv] at hle⟩
  have hne : ∀ {t : ℝ}, 0 < C * w t * ∏ k : Fin n, L k |t - y k| → w t ≠ 0 ∧ ∀ k, t ≠ y k :=
    fun hGt ↦ ⟨fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hGt; linarith, fun k heq ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [heq, sub_self, abs_zero, hL0 k]),
        mul_zero] at hGt; linarith⟩
  have hm_eq := intervalMaxEReal_logField_eq hK hFK hw_nn hC hy hz₀_mem (hne hpos₀).1 (hne hpos₀).2
    hmax₀
  obtain ⟨z₁, _, _, hz₁_uniq, _⟩ := zLimitSet_eq_singleton_of_concave_strictConcave hK
    (isFieldFunction_logField hw_nn hw_usc hw_supp) (upperSemicontinuousOn_logField hw_nn hw_usc)
    hy (by rw [hm_eq]; exact EReal.coe_ne_bot _) hD_conv
    (hJ_conc.subset (hD_eq ▸ inter_subset_right) hD_conv) (hstrict.elim
      (fun hw_sc ↦ Or.inr ((hw_sc.subset (hD_eq ▸ inter_subset_right) hD_conv).congr fun t ht ↦ by
        rw [logField_apply, ite_eq_right (by rw [hD_eq] at ht; exact ht.2.2), EReal.toReal_coe]))
      fun ⟨r, hr⟩ ↦ Or.inl ⟨r, hr.isStrictConcaveKernel_log_abs (hlim0 r)⟩)
  have hz₀_eq := hz₁_uniq z₀ hz₀_mem ((sumTranslates_logField_eq hFK hw_nn hy
    (nodeInterval_subset_Icc hyc j hz₀_mem) (hne hpos₀).1 (hne hpos₀).2).trans hm_eq.symm)
  refine ⟨z₀, ⟨hz₀_mem, hmax₀⟩, fun t ⟨ht_mem, hmax_t⟩ ↦ ?_⟩
  have hGt_eq : C * w t * ∏ k, L k |t - y k| = C * w z₀ * ∏ k, L k |z₀ - y k| :=
    le_antisymm (hmax₀ ht_mem) (hmax_t hz₀_mem)
  have hpos_t : 0 < C * w t * ∏ k : Fin n, L k |t - y k| := hGt_eq.symm ▸ hpos₀
  exact (hz₁_uniq t ht_mem ((sumTranslates_logField_eq hFK hw_nn hy
    (nodeInterval_subset_Icc hyc j ht_mem) (hne hpos_t).1 (hne hpos_t).2).trans (by
      rw [hm_eq, congrArg Real.log (mul_left_cancel₀ hC.ne'
        (by simpa only [mul_assoc] using hGt_eq))]))) |>.trans hz₀_eq.symm

/-- Remark 9.10(5) (`rem:abstMP`): if `w 0 = 0` then `0 < z 0`, and if `w 1 = 0` then
`z (Fin.last n) < 1`. -/
theorem pos_zero_last_of_weight_zero {n : ℕ} {C : ℝ} {L : Fin n → ℝ → ℝ} {w : ℝ → ℝ}
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {z : Fin (n + 1) → ℝ}
    (hz : ∀ j, z j ∈ nodeInterval y j) {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j)
    (heq : ∀ j, C * w (z j) * ∏ k : Fin n, L k |z j - y k| = α j) :
    (w 0 = 0 → 0 < z 0) ∧ (w 1 = 0 → z (Fin.last n) < 1) := by
  have hyc := openSimplex_subset_closedSimplex n hy
  refine ⟨fun hw0 ↦ lt_of_le_of_ne (nodeInterval_subset_Icc hyc 0 (hz 0)).1 fun h0 ↦ ?_,
    fun hw1 ↦ lt_of_le_of_ne (nodeInterval_subset_Icc hyc (Fin.last n) (hz _)).2 fun h1 ↦ ?_⟩
  · have h := heq 0; rw [← h0, hw0, mul_zero, zero_mul] at h; linarith [hα 0]
  · have h := heq (Fin.last n); rw [h1, hw1, mul_zero, zero_mul] at h; linarith [hα (Fin.last n)]

/-! ### Counterexample to unrepaired Theorem 9.9 (`thm:abstrMP`) -/

/-- Erratum counterexample for `arXiv:2112.11029v3`, Theorem 9.9 (`thm:abstrMP`):
`L(t) = if t ≤ 0 then 0 else exp t` satisfies log-concavity, `L 0 = 0`, and
`d/dt log (L(t)/L(1 - t)) = 2 > 0` on `(0, 1)`, yet for `w = indicator {1/4, 3/4} 1` and
`α = ![1, 100]` no solution exists because `L` is not right-continuous at `0`. -/
theorem abstrMP_counterexample_discontinuous_at_zero :
    ∃ (L : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) (α : Fin 2 → ℝ),
      IsLogConcaveFactor L ∧ L 0 = 0 ∧ 0 < c ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c ≤ deriv (fun s ↦ Real.log (L s / L (1 - s))) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧ UpperSemicontinuousOn w (Icc 0 1) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      (∀ j, 0 < α j) ∧ ¬ ∃ (C : ℝ) (y : Fin 1 → ℝ) (z : Fin 2 → ℝ), 0 < C ∧ y ∈ openSimplex 1 ∧
        (∀ j, z j ∈ relIntIcc (nodeInterval y j)) ∧
        (∀ j, C * w (z j) * ∏ k : Fin 1, L |z j - y k| = α j) := by
  let L : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else Real.exp t
  let w : ℝ → ℝ := indicator {1 / 4, 3 / 4} (fun _ ↦ (1 : ℝ)); let α : Fin 2 → ℝ := ![1, 100]
  have hL_pos : ∀ {t : ℝ}, 0 < t → L t = Real.exp t := fun ht ↦ ite_eq_right (not_le.mpr ht)
  refine ⟨L, 2, w, α, (isLogConcaveFactor_iff L).mpr ⟨fun t _ ↦ by
        dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos t).le],
      fun t ht ↦ by rw [hL_pos ht.1]; exact Real.exp_pos t, fun x _ y _ a b ha hb hab ↦ by
        by_cases hx0 : x ≤ 0
        · rw [show L x = 0 from ite_eq_left hx0, Real.zero_rpow ha.ne', zero_mul]; dsimp [L]
          split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
        · by_cases hy0 : y ≤ 0
          · rw [show L y = 0 from ite_eq_left hy0, Real.zero_rpow hb.ne', mul_zero]; dsimp [L]
            split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
          · rw [hL_pos (lt_of_not_ge hx0), hL_pos (lt_of_not_ge hy0), hL_pos (by nlinarith),
              ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)⟩,
    by dsimp [L]; simp, by norm_num, fun t ht ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      rw [(hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        dsimp only; rw [hL_pos hs.1, hL_pos (sub_pos.mpr hs.2), ← Real.exp_sub,
          Real.log_exp]; ring)).deriv],
    fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t,
    ((finite_singleton (3 / 4 : ℝ)).insert (1 / 4 : ℝ)).isClosed.upperSemicontinuousOn_indicator
      zero_le_one,
    ⟨{1 / 4, 3 / 4}, fun t ht ↦ (Finset.mem_insert.mp ht).elim (fun h ↦ by subst h; norm_num [w])
      (fun h ↦ by rw [Finset.mem_singleton.mp h]; norm_num [w]), by norm_num⟩,
    Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  rintro ⟨C, y, z, hC, hy, hz, heq⟩
  have hz0_lt : z 0 < y 0 := relIntIcc_lt_node hy (hz 0) zero_lt_one
  have hz1_gt : y 0 < z 1 := relIntIcc_gt_node hy (hz 1) zero_lt_one
  have hw_mem : ∀ j : Fin 2, z j = 1 / 4 ∨ z j = 3 / 4 := fun j ↦ by
    simpa [mem_insert_iff, mem_singleton_iff] using by_contra fun hnot ↦ by
      have h0 := heq j; change C * w (z j) * _ = _ at h0
      rw [show w (z j) = 0 from indicator_of_notMem (by simpa using hnot) _,
        mul_zero, zero_mul] at h0; fin_cases j <;> norm_num [α] at h0
  have hz0_eq : z 0 = 1 / 4 := (hw_mem 0).elim id fun _ ↦ by
    exfalso; rcases hw_mem 1 with _ | _ <;> linarith
  have hz1_eq : z 1 = 3 / 4 := (hw_mem 1).elim (fun _ ↦ by exfalso; linarith) id
  have he0 := heq 0; have he1 := heq 1
  simp only [Fin.prod_univ_one, hz0_eq, hz1_eq, α, Matrix.cons_val_zero, Matrix.cons_val_one, w,
    indicator_of_mem (by simp : (1 / 4 : ℝ) ∈ ({1 / 4, 3 / 4} : Set ℝ)),
    indicator_of_mem (by simp : (3 / 4 : ℝ) ∈ ({1 / 4, 3 / 4} : Set ℝ)), mul_one] at he0 he1
  rw [abs_of_neg (by linarith), neg_sub, hL_pos (by linarith)] at he0
  rw [abs_of_pos (by linarith), hL_pos (by linarith)] at he1
  have hdiv : Real.exp (1 - 2 * y 0) = 100 := by
    rw [show (100 : ℝ) = (C * Real.exp (3 / 4 - y 0)) / (C * Real.exp (y 0 - 1 / 4)) by
      rw [he0, he1]; norm_num, mul_div_mul_left _ _ hC.ne', ← Real.exp_sub]; congr 1; ring
  linarith [Real.exp_lt_exp.mpr (by linarith : 1 - 2 * y 0 < 1), Real.exp_one_lt_three]

/-! ### Theorem 9.11 (`thm:weightedMP`) and Theorem 9.8 (`thm:eredetiMP`) -/

private lemma exists_finset_Ioo_ne_zero_of_continuousOn {n : ℕ} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1) :
    ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ T.card = n + 1 := by
  obtain ⟨S, hS, hS_card⟩ := hw_supp
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by rw [hS_card]; exact Nat.succ_pos n)
  obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hw_cont t₀ (hS t₀ ht₀).1).eventually_ne (hS t₀ ht₀).2))
  obtain ⟨T, hT_sub, hT_card⟩ := (Ioo_infinite (show max (0 : ℝ) (t₀ - δ) < min 1 (t₀ + δ) from
    max_lt (lt_min zero_lt_one (by linarith [(hS t₀ ht₀).1.1]))
      (lt_min (by linarith [(hS t₀ ht₀).1.2]) (by linarith)))).exists_subset_card_eq (n + 1)
  refine ⟨T, fun t ht ↦ ?_, hT_card⟩; have htab := hT_sub ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans_lt htab.1,
    htab.2.trans_le (min_le_left 1 _)⟩
  exact ⟨ht01, hball (by rw [Real.dist_eq, abs_lt]; exact
    ⟨by linarith [(le_max_right 0 (t₀ - δ)).trans_lt htab.1],
      by linarith [htab.2.trans_le (min_le_right 1 (t₀ + δ))]⟩) (Ioo_subset_Icc_self ht01)⟩

private lemma differentiableAt_abs_sub_rpow {y ν t : ℝ} (hne : t ≠ y) :
    DifferentiableAt ℝ (fun s : ℝ ↦ |s - y| ^ ν) t :=
  (lt_or_gt_of_ne hne).elim
    (fun h ↦ (((hasDerivAt_id t).const_sub y).rpow_const (p := ν)
      (Or.inl (sub_pos.mpr h).ne')).differentiableAt.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds h) fun s hs ↦ by
        dsimp only [id_eq]; rw [abs_of_neg (sub_neg.mpr hs), neg_sub]))
    (fun h ↦ (((hasDerivAt_id t).sub_const y).rpow_const (p := ν)
      (Or.inl (sub_pos.mpr h).ne')).differentiableAt.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds h) fun s hs ↦ by
        dsimp only [id_eq]; rw [abs_of_pos (sub_pos.mpr hs)]))

/-- Repaired Theorem 9.11 (`thm:weightedMP`, real exponents): for differentiable `w ≥ 0` on
`[0, 1]` with `n + 1` nonzero values in `[0, 1]`, `ν_i > 0`, and `α_j > 0`, there exist unique
`C > 0` and `y ∈ openSimplex n` admitting interlaced maximizers `z_j` satisfying the interpolation,
`IsMaxOn`, and one-sided derivative conditions. -/
theorem weighted_mycielski_paszkowski_interpolation {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ w (Icc 0 1) t)
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        (∀ j, w (z j) * (cy.1 * ∏ k : Fin n, |z j - cy.2 k| ^ ν k) = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ w t * (cy.1 * ∏ k : Fin n, |t - cy.2 k| ^ ν k))
          (nodeInterval cy.2 j) (z j)) ∧
        (∀ j, 0 < z j → 0 ≤ derivWithin (fun t ↦ w t * (cy.1 * ∏ k : Fin n, |t - cy.2 k| ^ ν k))
          (Iic (z j)) (z j)) ∧
        (∀ j, z j < 1 → derivWithin (fun t ↦ w t * (cy.1 * ∏ k : Fin n, |t - cy.2 k| ^ ν k))
          (Ici (z j)) (z j) ≤ 0) := by
  let L : Fin n → ℝ → ℝ := fun i t ↦ t ^ ν i
  let c : ℝ := if hn : 0 < n then 4 * Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ν else 1
  have hc : 0 < c := by
    dsimp [c]; split_ifs <;>
      [exact mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hν i); exact one_pos]
  have hw_cont : ContinuousOn w (Icc 0 1) := fun t ht ↦ (hw_diff t ht).continuousWithinAt
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, heq_G, hmax_G⟩, huniq⟩ :=
    abstract_hermiteFejer_interpolation hc (fun i ↦ (pow_rpow_isLogConcaveFactor (hν i)).1)
      (fun i ↦ Real.zero_rpow (hν i).ne') (fun i ↦ (pow_rpow_isLogConcaveFactor (hν i)).2.1)
      (fun i ↦ Eventually.of_forall fun t ht ↦ (show c ≤ 4 * ν i by
        have hn : 0 < n := Fin.pos i; dsimp [c]; split_ifs
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le ν (Finset.mem_univ i))
          (by norm_num)).trans ((pow_rpow_isLogConcaveFactor (hν i)).2.2 t ht))
      hw_nn hw_cont.upperSemicontinuousOn
      (exists_finset_Ioo_ne_zero_of_continuousOn hw_cont hw_supp) hα
  dsimp only at hC_pos hy_os hz_rel hz_sm heq_G hmax_G
  have hmul : ∀ t : ℝ, w t * (C * ∏ k : Fin n, |t - y k| ^ ν k) =
      C * w t * ∏ k : Fin n, L k |t - y k| := fun t ↦ by dsimp [L]; ring
  have hz01 : ∀ j, z j ∈ Icc (0 : ℝ) 1 := fun j ↦
    nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy_os) j
      (relIntIcc_subset _ (hz_rel j))
  have hdiff_Icc : ∀ j, DifferentiableWithinAt ℝ
      (fun t ↦ w t * (C * ∏ k : Fin n, |t - y k| ^ ν k)) (Icc 0 1) (z j) := fun j ↦
    (hw_diff (z j) (hz01 j)).mul ((DifferentiableAt.fun_finsetProd fun k _ ↦
      differentiableAt_abs_sub_rpow (y := y k) (t := z j) fun heq : z j = y k ↦
        not_mem_relIntIcc_nodeInterval_node hy_os j k (heq ▸ hz_rel j)).const_mul
      C).differentiableWithinAt
  refine ⟨(C, y), ⟨hC_pos, hy_os, z, hz_rel, hz_sm, fun j ↦ by simpa only [hmul] using heq_G j,
      fun j t ht ↦ by simpa only [hmul] using hmax_G j ht,
      fun j hz_pos ↦ isMaxOn_nodeInterval_leftDeriv_nonneg hy_os (hz_rel j) hz_pos
        (fun t ht ↦ by simpa only [hmul] using hmax_G j ht) ((hdiff_Icc j).mono_of_mem_nhdsWithin
          (eventually_nhdsWithin_iff.mpr (Eventually.mono (Ioi_mem_nhds hz_pos)
            fun t ht hle ↦ ⟨ht.le, hle.trans (hz01 j).2⟩))),
      fun j hz_lt ↦ isMaxOn_nodeInterval_rightDeriv_nonpos hy_os (hz_rel j) hz_lt
        (fun t ht ↦ by simpa only [hmul] using hmax_G j ht) ((hdiff_Icc j).mono_of_mem_nhdsWithin
          (eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds hz_lt)
            fun t ht hge ↦ ⟨(hz01 j).1.trans hge, ht.le⟩)))⟩, ?_⟩
  rintro ⟨C', y'⟩ ⟨hC'_pos, hy'_os, z', hz'_rel, hz'_sm, heq', hmax', _, _⟩
  exact huniq (C', y') ⟨hC'_pos, hy'_os, z', hz'_rel, hz'_sm,
    fun j ↦ by simpa only [L, mul_left_comm, mul_assoc] using heq' j,
    fun j t ht ↦ by simpa only [L, mul_left_comm, mul_assoc] using hmax' j ht⟩

/-- Repaired Theorem 9.11 (`thm:weightedMP`, integer exponents): when `ν_k : ℕ` (`0 < ν_k`),
`w(z_j) * (C * ∏ k, (z_j - y_k)^ν_k) = (-1)^(∑_{k ≥ j} ν_k) * α_j` (in 0-based `Fin n`,
`j.1 ≤ k.1`). -/
theorem weighted_mycielski_paszkowski_interpolation_nat {n : ℕ} {ν : Fin n → ℕ}
    (hν : ∀ i, 0 < ν i) {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ w (Icc 0 1) t)
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        (∀ j, w (z j) * (cy.1 * ∏ k : Fin n, (z j - cy.2 k) ^ ν k) =
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * α j) ∧
        (∀ j, IsMaxOn (fun t ↦ w t * (cy.1 * ∏ k : Fin n, |t - cy.2 k| ^ (ν k : ℝ)))
          (nodeInterval cy.2 j) (z j)) ∧
        (∀ j, 0 < z j → 0 ≤ derivWithin
          (fun t ↦ w t * (cy.1 * ∏ k : Fin n, |t - cy.2 k| ^ (ν k : ℝ))) (Iic (z j)) (z j)) ∧
        (∀ j, z j < 1 → derivWithin
          (fun t ↦ w t * (cy.1 * ∏ k : Fin n, |t - cy.2 k| ^ (ν k : ℝ)))
          (Ici (z j)) (z j) ≤ 0) := by
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, heq_r, hmax_r, hld, hrd⟩, huniq⟩ :=
    weighted_mycielski_paszkowski_interpolation (fun i ↦ Nat.cast_pos.mpr (hν i))
      hw_nn hw_diff hw_supp hα
  dsimp only at hC_pos hy_os hz_rel hz_sm heq_r hmax_r hld hrd
  refine ⟨(C, y), ⟨hC_pos, hy_os, z, hz_rel, hz_sm, fun j ↦ ?_, hmax_r, hld, hrd⟩, ?_⟩
  · rw [prod_sub_pow_eq_sign hy_os hz_rel j]; linear_combination
      (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * heq_r j
  · rintro ⟨C', y'⟩ ⟨hC'_pos, hy'_os, z', hz'_rel, hz'_sm, heq', hmax', hld', hrd'⟩
    refine huniq (C', y') ⟨hC'_pos, hy'_os, z', hz'_rel, hz'_sm, fun j ↦ ?_, hmax', hld', hrd'⟩
    have h_abs := congrArg abs (heq' j)
    rw [abs_mul, abs_of_nonneg (hw_nn _ (nodeInterval_subset_Icc
        (openSimplex_subset_closedSimplex n hy'_os) j (relIntIcc_subset _ (hz'_rel j)))),
      abs_mul, abs_of_pos hC'_pos, abs_mul,
      show |(-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k)| = 1 by simp,
      one_mul, abs_of_pos (hα j)] at h_abs
    simpa only [Finset.abs_prod, abs_pow, Real.rpow_natCast] using h_abs

private lemma prod_X_sub_C_dvd_of_roots {n : ℕ} {p : Polynomial ℝ} {y : Fin n → ℝ}
    (hy : Function.Injective y) (hroots : ∀ k : Fin n, p.eval (y k) = 0) :
    (∏ k : Fin n, (Polynomial.X - Polynomial.C (y k))) ∣ p := by
  suffices ∀ s : Finset (Fin n), (∏ k ∈ s, (Polynomial.X - Polynomial.C (y k))) ∣ p from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]; obtain ⟨q, hq⟩ := ih
    have hp := hroots a; rw [hq, Polynomial.eval_mul, Polynomial.eval_prod] at hp
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hp).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun k hk he ↦ has (hy (sub_eq_zero.mp (by simpa using he)).symm
        ▸ hk)))
    exact ⟨r, by rw [hq, hr]; ring⟩

private lemma poly_deriv_eq_zero_of_isLocalMax_abs {p : Polynomial ℝ} {r : ℝ}
    (hne : p.eval r ≠ 0) (hloc : IsLocalMax (fun t ↦ |p.eval t|) r) :
    p.derivative.eval r = 0 := by
  have hp_c : Continuous fun u : ℝ ↦ p.eval u :=
    continuous_iff_continuousAt.mpr fun u ↦ (p.hasDerivAt u).continuousAt
  rcases lt_or_gt_of_ne hne with hn | hp
  · have h : IsLocalMax (fun t ↦ -p.eval t) r :=
      Eventually.mono (hloc.and (hp_c.continuousAt.eventually (Iio_mem_nhds hn))) fun s ⟨hs, hns⟩ ↦
        by change |p.eval s| ≤ |p.eval r| at hs; rwa [abs_of_neg hns, abs_of_neg hn] at hs
    simpa using congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1)
      (h.hasFDerivAt_eq_zero (p.hasDerivAt r).neg.hasFDerivAt)
  · have h : IsLocalMax (fun t ↦ p.eval t) r :=
      Eventually.mono (hloc.and (hp_c.continuousAt.eventually (Ioi_mem_nhds hp))) fun s ⟨hs, hps⟩ ↦
        by change |p.eval s| ≤ |p.eval r| at hs; rwa [abs_of_pos hps, abs_of_pos hp] at hs
    simpa using congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1)
      (h.hasFDerivAt_eq_zero (p.hasDerivAt r).hasFDerivAt)

/-- Mycielski--Paszkowski moving-node polynomial interpolation (Theorem 9.8, `thm:eredetiMP`):
for `0 < n` and positive target values `α_0, ..., α_n > 0`, there exist a unique polynomial `p`
of degree `n` and unique nodes `0 = z_0 < z_1 < ... < z_n = 1` with `p(z_j) = (-1)^(n - j) α_j`
and `p'(z_j) = 0` for `1 ≤ j < n`. -/
theorem mycielski_paszkowski_interpolation {n : ℕ} (hn : 0 < n) {α : Fin (n + 1) → ℝ}
    (hα : ∀ j, 0 < α j) :
    ∃! pz : Polynomial ℝ × (Fin (n + 1) → ℝ),
      pz.1.natDegree = n ∧ pz.2 0 = 0 ∧ pz.2 (Fin.last n) = 1 ∧ StrictMono pz.2 ∧
        (∀ j, pz.1.eval (pz.2 j) = (-1 : ℝ) ^ (n - j.1) * α j) ∧
        (∀ j : Fin (n + 1), 1 ≤ j.1 → j.1 < n → pz.1.derivative.eval (pz.2 j) = 0) := by
  have hL_st : IsStrictlyLogConcaveFactor (id : ℝ → ℝ) := (isStrictlyLogConcaveFactor_iff id).mpr
    ⟨by simpa [Real.rpow_one] using (pow_rpow_isLogConcaveFactor zero_lt_one).1,
      strictConcaveOn_log_Ioi.subset (fun _ ht ↦ ht.1) (convex_Ioo 0 1)⟩
  obtain ⟨S, hS_sub, hS_card⟩ := (Ioo_infinite (zero_lt_one (α := ℝ))).exists_subset_card_eq (n + 1)
  have hS_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ≠ 0) ∧ S.card = n + 1 :=
    ⟨S, fun t ht ↦ ⟨Ioo_subset_Icc_self (hS_sub ht), one_ne_zero⟩, hS_card⟩
  have hexp : ∀ j : Fin (n + 1),
      (∑ _ ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), (1 : ℕ)) = n - j.1 := fun j ↦ by
    let e : {k : Fin n // j.1 ≤ k.1} ≃ Fin (n - j.1) :=
      { toFun := fun k ↦ ⟨k.1.1 - j.1, by omega⟩, invFun := fun m ↦ ⟨⟨j.1 + m.1, by omega⟩, by simp⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp; omega)),
        right_inv := fun _ ↦ Fin.ext (by simp) }
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype, Fintype.card_congr e,
      Fintype.card_fin]
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, heq_G, hmax_G, _, _⟩, hcy_uniq⟩ :=
    weighted_mycielski_paszkowski_interpolation_nat (ν := fun _ : Fin n ↦ 1) (fun _ ↦ one_pos)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ (differentiableAt_const _).differentiableWithinAt)
      hS_supp hα
  dsimp only at hC_pos hy_os hz_rel hz_sm heq_G hmax_G
  let p : Polynomial ℝ := Polynomial.C C * ∏ k : Fin n, (Polynomial.X - Polynomial.C (y k))
  have hp_eval : ∀ t, p.eval t = C * ∏ k, (t - y k) := fun t ↦ by simp [p, Polynomial.eval_prod]
  have hdeg : ∀ u : Fin n → ℝ, (∏ k : Fin n, (Polynomial.X - Polynomial.C (u k))).natDegree = n :=
    fun u ↦ by rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
      Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_fin]
  have hmax_id : ∀ j, IsMaxOn (fun t ↦ C * 1 * ∏ k, id |t - y k|) (nodeInterval y j) (z j) :=
    fun j t ht ↦ by simpa [Real.rpow_one, mul_assoc] using hmax_G j ht
  have hbd := eq_zero_last_of_strictMonoOn hC_pos (fun _ ↦ hL_st.isLogConcaveFactor)
    (fun _ _ _ _ _ h ↦ h) ⟨⟨0, hn⟩, fun _ _ _ _ h ↦ h⟩ (fun _ _ ↦ rfl) hy_os
    (relIntIcc_subset _ (hz_rel 0)) (hmax_id 0) (relIntIcc_subset _ (hz_rel (Fin.last n)))
    (hmax_id (Fin.last n))
  have hp_sign : ∀ j, p.eval (z j) = (-1 : ℝ) ^ (n - j.1) * α j :=
    fun j ↦ by simpa [hp_eval, hexp, one_mul] using heq_G j
  refine ⟨(p, z), ⟨by rw [Polynomial.natDegree_C_mul hC_pos.ne', hdeg y], hbd.1, hbd.2, hz_sm,
    hp_sign, fun j hj1 hjn ↦ poly_deriv_eq_zero_of_isLocalMax_abs
      (by rw [hp_sign j]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hα j).ne')
      (Eventually.mono (Ioo_mem_nhds (relIntIcc_gt_node hy_os (hz_rel j) hj1)
        (relIntIcc_lt_node hy_os (hz_rel j) hjn)) fun t ht ↦
        (show (fun t ↦ C * 1 * ∏ k, id |t - y k|) = fun t ↦ |p.eval t| from funext fun s ↦ by
          simp [hp_eval, abs_mul, abs_of_pos hC_pos, Finset.abs_prod]) ▸ hmax_id j
          (mem_nodeInterval_iff.mpr ⟨(extNode_castSucc_eq y (Nat.ne_of_gt hj1) ▸ ht.1).le,
            (extNode_succ_eq y hjn ▸ ht.2).le⟩))⟩, ?_⟩
  rintro ⟨p', z'⟩ ⟨hp'_deg, hz'0, hz'n, hz'_sm, hp'_sign, hp'_deriv⟩
  dsimp only at hp'_deg hz'0 hz'n hz'_sm hp'_sign hp'_deriv
  have hp'_c : Continuous fun u : ℝ ↦ p'.eval u :=
    continuous_iff_continuousAt.mpr fun u ↦ (p'.hasDerivAt u).continuousAt
  have hroot_ex : ∀ i : Fin n, ∃ y₀ ∈ Ioo (z' i.castSucc) (z' i.succ), p'.eval y₀ = 0 := fun i ↦ by
    have hopp : (-1 : ℝ) ^ (n - i.1) = -((-1 : ℝ) ^ (n - (i.1 + 1))) := by
      rw [show n - i.1 = (n - (i.1 + 1)) + 1 by omega, pow_succ]; ring
    have hsq : ((-1 : ℝ) ^ (n - (i.1 + 1))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpn : p'.eval (z' i.castSucc) * p'.eval (z' i.succ) < 0 := by
      rw [hp'_sign i.castSucc, hp'_sign i.succ, Fin.val_castSucc, Fin.val_succ, hopp]
      nlinarith [hsq, mul_pos (hα i.castSucc) (hα i.succ)]
    rcases mul_neg_iff.mp hpn with ⟨_, hn'⟩ | ⟨hn', hp⟩
    · exact intermediate_value_Ioo' (hz'_sm Fin.castSucc_lt_succ).le hp'_c.continuousOn
        ⟨hn', by nlinarith [hsq, mul_pos (hα i.castSucc) (hα i.succ)]⟩
    · exact intermediate_value_Ioo (hz'_sm Fin.castSucc_lt_succ).le hp'_c.continuousOn ⟨hn', hp⟩
  choose y' hy'_Ioo hy'_root using hroot_ex
  have hy'_os : y' ∈ openSimplex n := (mem_openSimplex_iff).mpr ⟨fun i ↦
    ⟨(hz'0 ▸ hz'_sm.monotone (Fin.zero_le i.castSucc)).trans_lt (hy'_Ioo i).1,
      (hy'_Ioo i).2.trans_le ((hz'_sm.monotone (Fin.le_last i.succ)).trans_eq hz'n)⟩,
    fun i j hij ↦ (hy'_Ioo i).2.trans_le
      ((hz'_sm.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy'_Ioo j).1.le)⟩
  have hz'_rel : ∀ j : Fin (n + 1), z' j ∈ relIntIcc (nodeInterval y' j) := fun j ↦ by
    have hj := j.2; by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      rw [relIntIcc_nodeInterval_of_val_eq_zero hy'_os hn rfl, hz'0]
      exact ⟨le_rfl, hz'0 ▸ (hy'_Ioo ⟨0, hn⟩).1⟩
    · by_cases hjn : j.1 = n
      · have hj_eq : j = Fin.last n := Fin.ext hjn; subst hj_eq
        rw [relIntIcc_nodeInterval_of_val_eq_n hy'_os hn rfl]
        have hlt := (hy'_Ioo ⟨n - 1, by omega⟩).2
        rw [show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from
          Fin.ext (by simp; omega)] at hlt
        exact ⟨hlt, hz'n.le⟩
      · rw [relIntIcc_nodeInterval_of_pos_of_lt hy'_os (Nat.pos_of_ne_zero hj0) (by omega)]
        have hlt := (hy'_Ioo ⟨j.1 - 1, by omega⟩).2
        rw [show (⟨j.1 - 1, by omega⟩ : Fin n).succ = j from Fin.ext (by simp; omega)] at hlt
        exact ⟨hlt, (hy'_Ioo ⟨j.1, by omega⟩).1⟩
  obtain ⟨R, hR⟩ := prod_X_sub_C_dvd_of_roots (mem_openSimplex_iff.mp hy'_os).2.injective hy'_root
  have hp'_ne : p' ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hp'_deg ▸ hn)
  obtain ⟨C', hC'_eq⟩ := Polynomial.natDegree_eq_zero.mp (show R.natDegree = 0 by
    have hd := Polynomial.natDegree_mul
      (p := ∏ k : Fin n, (Polynomial.X - Polynomial.C (y' k))) (q := R)
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
      (fun h0 ↦ hp'_ne (by rw [hR, h0, mul_zero]))
    rw [← hR, hp'_deg, hdeg y'] at hd; omega)
  have hp'_fact : p' = Polynomial.C C' * ∏ k : Fin n, (Polynomial.X - Polynomial.C (y' k)) := by
    rw [hR, ← hC'_eq, mul_comm]
  have hp'_eval : ∀ t, p'.eval t = C' * ∏ k, (t - y' k) :=
    fun t ↦ by simp [hp'_fact, Polynomial.eval_prod]
  have hln : C' * ∏ k, (1 - y' k) = α (Fin.last n) := by
    simpa [hz'n, hp'_eval] using hp'_sign (Fin.last n)
  have hC'_pos : 0 < C' := pos_of_mul_pos_left (hln.symm ▸ hα (Fin.last n))
    (Finset.prod_pos fun k _ ↦ sub_pos.mpr ((mem_openSimplex_iff.mp hy'_os).1 k).2).le
  have hderiv_roots : ∀ r, p'.derivative.eval r = 0 →
      ∃ j : Fin (n + 1), 1 ≤ j.1 ∧ j.1 < n ∧ r = z' j := fun r hr ↦ by
    let g : Fin (n - 1) → ℝ := fun k ↦ z' ⟨k.1 + 1, by omega⟩
    have hp'd_ne : p'.derivative ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun q : Polynomial ℝ ↦ q.coeff (n - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hn, ← hp'_deg,
        Polynomial.coeff_natDegree] at h
      exact absurd (mul_eq_zero.mp h) (not_or.mpr
        ⟨Polynomial.leadingCoeff_ne_zero.mpr hp'_ne, by positivity⟩)
    by_contra hnot
    have hc := (Finset.card_le_card (show insert r (Finset.univ.image g) ⊆
      p'.derivative.roots.toFinset from fun t ht ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp'd_ne, Polynomial.IsRoot]
        rcases Finset.mem_insert.mp ht with rfl | hm; · exact hr
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm; have hk := k.2
          exact hp'_deriv _ (Nat.le_add_left 1 _) (by dsimp; omega))).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p'.derivative))
    rw [Finset.card_insert_of_notMem (fun hm ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm; have hk := k.2
        exact hnot ⟨⟨k.1 + 1, by omega⟩, Nat.le_add_left 1 _, by dsimp; omega, rfl⟩),
      Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext
        (by have he := Fin.mk.inj (hz'_sm.injective hab); omega)), Finset.card_fin] at hc
    have hd := Polynomial.natDegree_derivative_le p'; omega
  have habs_eq : ∀ s : ℝ, (1 : ℝ) * (C' * ∏ k : Fin n, |s - y' k| ^ ((1 : ℕ) : ℝ)) =
      |p'.eval s| := fun s ↦ by simp [hp'_eval, abs_mul, abs_of_pos hC'_pos, Finset.abs_prod]
  have hmax' : ∀ j, IsMaxOn (fun t ↦ (1 : ℝ) * (C' * ∏ k : Fin n, |t - y' k| ^ ((1 : ℕ) : ℝ)))
      (nodeInterval y' j) (z' j) := fun j ↦ by
    obtain ⟨m, hm_mem, hm_max⟩ := (by rw [nodeInterval_def]; exact isCompact_Icc :
      IsCompact (nodeInterval y' j)).exists_isMaxOn ⟨z' j, relIntIcc_subset _ (hz'_rel j)⟩
      (continuous_abs.comp hp'_c).continuousOn
    have hm_eq : m = z' j := by
      have hm_ne0 : p'.eval m ≠ 0 := fun h0 ↦ by
        have hle : |p'.eval (z' j)| ≤ |p'.eval m| := hm_max (relIntIcc_subset _ (hz'_rel j))
        rw [h0, abs_zero, hp'_sign j, abs_mul, show |(-1 : ℝ) ^ (n - j.1)| = 1 by simp,
          one_mul, abs_of_pos (hα j)] at hle; linarith [hα j]
      have hm_iff := mem_nodeInterval_iff.mp hm_mem; have hj := j.2
      rcases eq_or_lt_of_le hm_iff.1 with rfl | ham
      · by_cases hj0 : j.1 = 0
        · rw [show j = 0 from Fin.ext hj0, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
            extNode_zero, hz'0]
        · exact absurd (extNode_castSucc_eq y' (j := j) hj0 ▸ hy'_root ⟨j.1 - 1, by omega⟩) hm_ne0
      · rcases eq_or_lt_of_le hm_iff.2 with rfl | hmb
        · by_cases hjn : j.1 = n
          · rw [show j = Fin.last n from Fin.ext hjn, Fin.succ_last, extNode_last, hz'n]
          · exact absurd (extNode_succ_eq y' (j := j) (by omega) ▸ hy'_root ⟨j.1, by omega⟩) hm_ne0
        · obtain ⟨k, _, _, rfl⟩ := hderiv_roots m (poly_deriv_eq_zero_of_isLocalMax_abs hm_ne0
            (Eventually.mono (Ioo_mem_nhds ham hmb) fun _ ht ↦
              hm_max (mem_nodeInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)))
          by_contra hne; exact (disjoint_relIntIcc_nodeInterval (i := k) (j := j) hy'_os
            fun heq ↦ hne (congrArg z' heq)).le_bot ⟨hz'_rel k, by
              rw [relIntIcc_nodeInterval_eq hy'_os j]; exact ⟨hm_mem, fun _ ↦ ham, fun _ ↦ hmb⟩⟩
    intro t ht; change (1 : ℝ) * (C' * ∏ k, |t - y' k| ^ ((1 : ℕ) : ℝ)) ≤
      (1 : ℝ) * (C' * ∏ k, |z' j - y' k| ^ ((1 : ℕ) : ℝ))
    rw [habs_eq, habs_eq, ← hm_eq]; exact hm_max ht
  have hdiff' : ∀ j, DifferentiableAt ℝ (fun t ↦ (1 : ℝ) * (C' * ∏ k : Fin n,
      |t - y' k| ^ ((1 : ℕ) : ℝ))) (z' j) := fun j ↦ ((DifferentiableAt.fun_finsetProd fun k _ ↦
        differentiableAt_abs_sub_rpow (y := y' k) (t := z' j) fun heq : z' j = y' k ↦
          not_mem_relIntIcc_nodeInterval_node hy'_os j k (heq ▸ hz'_rel j)).const_mul
        C').const_mul 1
  have hcy_eq := hcy_uniq (C', y') ⟨hC'_pos, hy'_os, z', hz'_rel, hz'_sm,
    fun j ↦ by simpa [hp'_eval, hexp, one_mul] using hp'_sign j, hmax',
    fun j hj ↦ isMaxOn_nodeInterval_leftDeriv_nonneg hy'_os (hz'_rel j) hj (hmax' j)
      (hdiff' j).differentiableWithinAt,
    fun j hj ↦ isMaxOn_nodeInterval_rightDeriv_nonpos hy'_os (hz'_rel j) hj (hmax' j)
      (hdiff' j).differentiableWithinAt⟩
  have hC_eq : C' = C := congrArg Prod.fst hcy_eq; have hy_eq : y' = y := congrArg Prod.snd hcy_eq
  refine Prod.ext (by dsimp [p] at hp'_fact ⊢; rw [hp'_fact, hC_eq, hy_eq]) (funext fun j ↦ ?_)
  have hpos_id : 0 < C * 1 * ∏ k : Fin n, id |z j - y k| := by
    have h_abs := congrArg abs (heq_G j)
    simp only [pow_one, abs_mul, one_mul, abs_of_pos hC_pos, Finset.abs_prod,
      show |(-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), (1 : ℕ))| = 1 by
        simp, abs_of_pos (hα j)] at h_abs
    simpa [mul_one, one_mul] using h_abs.symm ▸ hα j
  have huniq := unique_isMaxOn_nodeInterval_of_logConcave hC_pos
    (fun _ ↦ hL_st.isLogConcaveFactor) (fun _ ↦ rfl)
    (fun _ ↦ (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    (fun _ _ ↦ zero_le_one) continuousOn_const.upperSemicontinuousOn ⟨S, fun t ht ↦ ⟨hS_sub ht,
      one_ne_zero⟩, hS_card⟩ (fun _ _ _ _ _ _ _ _ _ ↦ by norm_num)
    (Or.inr ⟨⟨0, hn⟩, hL_st⟩) hy_os j (relIntIcc_subset _ (hz_rel j)) (hmax_id j) hpos_id
  exact huniq.unique ⟨by simpa only [hy_eq] using relIntIcc_subset _ (hz'_rel j), fun t ht ↦ by
    simpa [one_mul, Real.rpow_one, hC_eq, hy_eq] using hmax' j (hy_eq ▸ ht)⟩
    ⟨relIntIcc_subset _ (hz_rel j), hmax_id j⟩

/-- Erratum counterexample for `arXiv:2112.11029v3`, Theorem 9.11 (`thm:weightedMP`, uniqueness):
without `IsMaxOn`, the one-sided derivative conditions allow a spurious `(C', y') = (1, ![1/2])`
with a strict local maximum `z'_0 = 1/4` that fails `IsMaxOn` on `[0, 1/2]`, so uniqueness fails. -/
theorem weightedMP_local_extrema_not_unique :
    ∃ (w : ℝ → ℝ) (α : Fin 2 → ℝ) (C' : ℝ) (y' : Fin 1 → ℝ) (z' : Fin 2 → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ w (Icc 0 1) t) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      (∀ j, 0 < α j) ∧ 0 < C' ∧ y' ∈ openSimplex 1 ∧
      (∀ j, z' j ∈ relIntIcc (nodeInterval y' j)) ∧ StrictMono z' ∧
      (∀ j, w (z' j) * (C' * ∏ k : Fin 1, |z' j - y' k| ^ (1 : ℝ)) = α j) ∧
      (∀ j, 0 < z' j → 0 ≤ derivWithin (fun t ↦ w t * (C' * ∏ k : Fin 1, |t - y' k| ^ (1 : ℝ)))
        (Iic (z' j)) (z' j)) ∧
      (∀ j, z' j < 1 → derivWithin (fun t ↦ w t * (C' * ∏ k : Fin 1, |t - y' k| ^ (1 : ℝ)))
        (Ici (z' j)) (z' j) ≤ 0) ∧
      ¬ IsMaxOn (fun t ↦ w t * (C' * ∏ k : Fin 1, |t - y' k| ^ (1 : ℝ)))
          (nodeInterval y' 0) (z' 0) ∧
      ¬ ∃! cy : ℝ × (Fin 1 → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex 1 ∧ ∃ z : Fin 2 → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        (∀ j, w (z j) * (cy.1 * ∏ k : Fin 1, |z j - cy.2 k| ^ (1 : ℝ)) = α j) ∧
        (∀ j, 0 < z j → 0 ≤ derivWithin
          (fun t ↦ w t * (cy.1 * ∏ k : Fin 1, |t - cy.2 k| ^ (1 : ℝ))) (Iic (z j)) (z j)) ∧
        (∀ j, z j < 1 → derivWithin
          (fun t ↦ w t * (cy.1 * ∏ k : Fin 1, |t - cy.2 k| ^ (1 : ℝ))) (Ici (z j)) (z j) ≤ 0) := by
  let w : ℝ → ℝ := fun t ↦ 4 + 16 * (t - 1 / 4) + 60 * (t - 1 / 4) ^ 2
  let α : Fin 2 → ℝ := ![1, 199 / 8]; let y' : Fin 1 → ℝ := ![1 / 2]
  let z' : Fin 2 → ℝ := ![1 / 4, 1]
  have hw_pos : ∀ t, 0 < w t := fun t ↦ by dsimp [w]; nlinarith [sq_nonneg (t - 1 / 4 + 2 / 15)]
  have hw_diff : Differentiable ℝ w := fun t ↦ ((differentiableAt_const _).add
    ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))).add
    ((differentiableAt_const _).mul ((differentiableAt_id.sub_const _).pow 2))
  have hy' : y' ∈ openSimplex 1 := (mem_openSimplex_iff).mpr
    ⟨fun i ↦ by fin_cases i; norm_num [y'], fun i j hij ↦ by omega⟩
  have hG_left : (fun t : ℝ ↦ w t * (1 * |t - 1 / 2| ^ (1 : ℝ))) =ᶠ[𝓝 (1 / 4 : ℝ)]
      fun t : ℝ ↦ 1 - (t - 1 / 4) ^ 2 - 60 * (t - 1 / 4) ^ 3 :=
    Eventually.mono (Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)) fun t ht ↦ by
      dsimp only; rw [Real.rpow_one, one_mul, abs_of_neg (sub_neg.mpr ht), neg_sub]; dsimp [w]; ring
  have hd_cubic : HasDerivAt (fun t : ℝ ↦ 1 - (t - 1 / 4) ^ 2 - 60 * (t - 1 / 4) ^ 3) 0 (1 / 4) :=
    (((hasDerivAt_const (1 / 4 : ℝ) 1).sub (((hasDerivAt_id' (1 / 4 : ℝ)).sub_const _).pow 2)).sub
      ((((hasDerivAt_id' (1 / 4 : ℝ)).sub_const _).pow 3).const_mul 60)).congr_deriv (by norm_num)
  have hS : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2 :=
    ⟨{0, 1}, fun t ht ↦ (Finset.mem_insert.mp ht).elim
      (fun h ↦ by subst h; exact ⟨by norm_num, (hw_pos _).ne'⟩)
      (fun h ↦ by rw [Finset.mem_singleton.mp h]; exact ⟨by norm_num, (hw_pos _).ne'⟩), by norm_num⟩
  have hα : ∀ j, 0 < α j := Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩
  have hz'_rel : ∀ j, z' j ∈ relIntIcc (nodeInterval y' j) := fun j ↦ by
    fin_cases j <;> [rw [relIntIcc_nodeInterval_of_val_eq_zero hy' zero_lt_one rfl];
      rw [relIntIcc_nodeInterval_of_val_eq_n hy' zero_lt_one rfl]] <;> norm_num [z', y']
  have hz'_sm : StrictMono z' :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [z']
  have heq' : ∀ j, w (z' j) * (1 * ∏ k : Fin 1, |z' j - y' k| ^ (1 : ℝ)) = α j :=
    Fin.forall_fin_two.mpr ⟨by norm_num [w, y', z', α], by norm_num [w, y', z', α]⟩
  have hld : ∀ j, 0 < z' j → 0 ≤ derivWithin
      (fun t ↦ w t * (1 * ∏ k : Fin 1, |t - y' k| ^ (1 : ℝ))) (Iic (z' j)) (z' j) := fun j _ ↦ by
    fin_cases j
    · simp only [z', Matrix.cons_val_zero, Fin.prod_univ_one, y']
      change 0 ≤ derivWithin (fun t ↦ w t * (1 * |t - 1 / 2| ^ (1 : ℝ))) (Iic (1 / 4)) (1 / 4)
      rw [((hd_cubic.congr_of_eventuallyEq hG_left).hasDerivWithinAt
        (s := Iic (1 / 4 : ℝ))).derivWithin (uniqueDiffWithinAt_Iic _)]
    · simp only [z', Fin.prod_univ_one, y']
      have hw1 : HasDerivAt w 106 1 := (((hasDerivAt_const (1 : ℝ) 4).add
        (((hasDerivAt_id' (1 : ℝ)).sub_const (1 / 4 : ℝ)).const_mul 16)).add
        ((((hasDerivAt_id' (1 : ℝ)).sub_const (1 / 4 : ℝ)).pow 2).const_mul 60)).congr_deriv
        (by norm_num)
      change 0 ≤ derivWithin (fun t ↦ w t * (1 * |t - 1 / 2| ^ (1 : ℝ))) (Iic 1) 1
      rw [((hw1.mul ((hasDerivAt_id 1).sub_const (1 / 2 : ℝ))).hasDerivWithinAt
        (s := Iic 1)).congr_of_eventuallyEq (nhdsWithin_le_nhds (Eventually.mono
          (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)) fun t ht ↦ by
            dsimp only [Pi.mul_apply, id_eq]
            rw [Real.rpow_one, one_mul, abs_of_pos (sub_pos.mpr ht)]))
        (by norm_num [w]) |>.derivWithin (uniqueDiffWithinAt_Iic _)]; norm_num
  have hrd : ∀ j, z' j < 1 → derivWithin
      (fun t ↦ w t * (1 * ∏ k : Fin 1, |t - y' k| ^ (1 : ℝ))) (Ici (z' j)) (z' j) ≤ 0 :=
    fun j hj ↦ by
      fin_cases j
      · simp only [z', Matrix.cons_val_zero, Fin.prod_univ_one, y']
        change derivWithin (fun t ↦ w t * (1 * |t - 1 / 2| ^ (1 : ℝ))) (Ici (1 / 4)) (1 / 4) ≤ 0
        rw [((hd_cubic.congr_of_eventuallyEq hG_left).hasDerivWithinAt
          (s := Ici (1 / 4 : ℝ))).derivWithin (uniqueDiffWithinAt_Ici _)]
      · exfalso; dsimp [z'] at hj; linarith
  refine ⟨w, α, 1, y', z', fun t _ ↦ (hw_pos t).le, fun t _ ↦ (hw_diff t).differentiableWithinAt,
    hS, hα, one_pos, hy', hz'_rel, hz'_sm, heq', hld, hrd, fun hmax ↦ ?_, fun ⟨cy, _, huniq⟩ ↦ ?_⟩
  · have hle := hmax (mem_nodeInterval_iff.mpr
      ⟨by rw [show (0 : Fin 2).castSucc = 0 from rfl, extNode_zero],
        by rw [extNode_succ_eq y' (j := 0) zero_lt_one]; norm_num [y']⟩)
    norm_num [w, y', z'] at hle
  · obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, heq, hmax, hld₀, hrd₀⟩, _⟩ :=
      weighted_mycielski_paszkowski_interpolation (ν := fun _ : Fin 1 ↦ 1) (fun _ ↦ one_pos)
        (fun t _ ↦ (hw_pos t).le) (fun t _ ↦ (hw_diff t).differentiableWithinAt) hS hα
    have hcy_eq := (huniq (1, y') ⟨one_pos, hy', z', hz'_rel, hz'_sm, heq', hld, hrd⟩).trans
      (huniq (C, y) ⟨hC_pos, hy_os, z, hz_rel, hz_sm, heq, hld₀, hrd₀⟩).symm
    have hC1 : C = 1 := (congrArg Prod.fst hcy_eq).symm
    have hy1 : y = y' := (congrArg Prod.snd hcy_eq).symm
    have hle := hmax 0 (mem_nodeInterval_iff.mpr
      ⟨by rw [show (0 : Fin 2).castSucc = 0 from rfl, extNode_zero],
        by rw [extNode_succ_eq y (j := 0) zero_lt_one, hy1]; norm_num [y']⟩)
    have heq0 := heq 0; dsimp only at hle heq0; rw [hC1, hy1] at hle heq0
    rw [heq0] at hle; norm_num [w, y', α] at hle

/-- Erratum counterexample for `arXiv:2112.11029v3`, Theorem 9.11 (`thm:weightedMP`, sign index
typo): for `n = 1`, `w = 1`, `ν = ![1]`, and `α = ![1, 1]`, `(C, y, z) = (2, ![1/2], ![0, 1])` has
`w(z_1) * C * (z_1 - y_0) = +1`, whereas `∑_{k=1}^1 ν_k = 1` gives `(-1)^1 * α_1 = -1`. -/
theorem weightedMP_sign_typo_counterexample :
    ∃ (w : ℝ → ℝ) (ν : Fin 1 → ℕ) (α : Fin 2 → ℝ) (C : ℝ) (y : Fin 1 → ℝ) (z : Fin 2 → ℝ),
      (∀ i, 0 < ν i) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      0 < C ∧ y ∈ openSimplex 1 ∧ (∀ j, z j ∈ relIntIcc (nodeInterval y j)) ∧
      (∀ j, w (z j) * (C * ∏ k : Fin 1, (z j - y k) ^ ν k) =
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ j.1 ≤ k.1), ν k) * α j) ∧
      w (z 1) * (C * ∏ k : Fin 1, (z 1 - y k) ^ ν k) ≠
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (1 : ℕ) ≤ k.1 + 1), ν k) * α 1 := by
  have hy : (![1 / 2] : Fin 1 → ℝ) ∈ openSimplex 1 := (mem_openSimplex_iff).mpr
    ⟨fun i ↦ by fin_cases i; norm_num, fun i j hij ↦ by omega⟩
  refine ⟨fun _ ↦ 1, ![1], ![1, 1], 2, ![1 / 2], ![0, 1], fun i ↦ by fin_cases i; norm_num,
    fun _ _ ↦ zero_le_one, by norm_num, hy, fun j ↦ ?_, fun j ↦ ?_, by norm_num⟩
  · fin_cases j <;> [rw [relIntIcc_nodeInterval_of_val_eq_zero hy zero_lt_one rfl];
      rw [relIntIcc_nodeInterval_of_val_eq_n hy zero_lt_one rfl]] <;> norm_num
  · fin_cases j <;> norm_num

end Papers.arxiv_2112_11029
