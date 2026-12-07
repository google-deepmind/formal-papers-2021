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

public import Papers.arxiv_2112_11029.InterpolationHermiteFejer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Moving Node Hermite--Fejér Interpolation in the Trigonometric Case

This module formalizes Subsection 9.4 of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész,
*A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`) under standard Lean axioms,
building on `InterpolationHermiteFejer.lean` and `Periodic.lean`.

## Main declarations

* `Papers.arxiv_2112_11029.abstract_trig_hermiteFejer_interpolation`,
  `Papers.arxiv_2112_11029.abstract_periodic_even_hermiteFejer_interpolation`: repaired abstract
  trigonometric/periodic moving-node Hermite--Fejér interpolation theorem (Subsection 9.4).
* `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_discontinuous_at_zero`,
  `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_not_symmetric_or_PM0`,
  `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_not_strictly_logConcave`,
  `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_nonzero_weight_at_endpoints`:
  counterexamples showing necessity of right-continuity at `0`, symmetry/`(PM_0)`, strict
  log-concavity, and `w 0 = w 1 = 0`.
* `Papers.arxiv_2112_11029.trig_weighted_hermiteFejer_interpolation`,
  `Papers.arxiv_2112_11029.trig_weighted_hermiteFejer_interpolation_nat`,
  `Papers.arxiv_2112_11029.trig_prod_sin_pow_periodic_of_even`: repaired weighted trigonometric
  Hermite--Fejér corollary (parts (a) and (b)) and periodicity for even total exponent.
* `Papers.arxiv_2112_11029.trigWeightedMP_local_extrema_not_unique`,
  `Papers.arxiv_2112_11029.trigWeightedMP_sign_typo_counterexample`: counterexamples for
  uniqueness without `IsMaxOn` and the alternating-sign index typo in Subsection 9.4.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, Subsection 9.4
  (*Moving node Hermite--Fej\'er interpolation in the trigonometric case*).

## Formalization Notes

* Subsection 9.4, Theorem (`homeo-arxiv-revision-final.tex:1839-1851`): writes `j = 0, 1, ..., n`
  for `L_j(0) = L_j(1) = 0` (`j = 1, ..., n`), omits symmetry/`(PM_0)`, right-continuity of `L_j` at
  `0`, strict log-concavity on `(0, 1)`, and `w(0) = w(1) = 0` (the proof at line 1853 also slips by
  writing `log ∘ L_j` instead of `t ↦ log (L_j |t|)`).
* Subsection 9.4, Corollary (`homeo-arxiv-revision-final.tex:1859-1880`): part (a) omits global
  interval maximality `IsMaxOn` needed for uniqueness, and part (b) (line 1876) writes
  `∑_{k=j}^n ν_k` instead of `∑_{k=j+1}^n ν_k` (in 0-based `Fin n`, `j.1 ≤ k.1`).
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory

/-! ### Private helpers for endpoints, weights, and trigonometric factors -/

private lemma extNode_castSucc_eq' {n : ℕ} (y : Fin n → ℝ) {j : Fin (n + 1)} (hj : j.1 ≠ 0) :
    extNode y j.castSucc = y ⟨j.1 - 1, by have := j.2; omega⟩ := by
  rw [show j.castSucc = (⟨j.1 - 1, by have := j.2; omega⟩ : Fin n).castSucc.succ from
    Fin.ext (by simp; omega), extNode_succ_castSucc]

private lemma extNode_succ_eq' {n : ℕ} (y : Fin n → ℝ) {j : Fin (n + 1)} (hj : j.1 < n) :
    extNode y j.succ = y ⟨j.1, hj⟩ := by
  rw [show j.succ = (⟨j.1, hj⟩ : Fin n).castSucc.succ from Fin.ext rfl, extNode_succ_castSucc]

private lemma relIntIcc_gt_node' {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {z : ℝ} (hz : z ∈ relIntIcc (nodeInterval y j)) (hj : 0 < j.1) :
    y ⟨j.1 - 1, by have := j.2; omega⟩ < z := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz
  exact (extNode_castSucc_eq' y hj.ne' ▸ hz.2.1)
    (extNode_castSucc_eq' y hj.ne' ▸ ((mem_openSimplex_iff.mp hy).1 _).1)

private lemma relIntIcc_lt_node' {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {z : ℝ} (hz : z ∈ relIntIcc (nodeInterval y j)) (hj : j.1 < n) :
    z < y ⟨j.1, hj⟩ := by
  rw [relIntIcc_nodeInterval_eq hy j] at hz
  exact (extNode_succ_eq' y hj ▸ hz.2.2)
    (extNode_succ_eq' y hj ▸ ((mem_openSimplex_iff.mp hy).1 _).2)

private lemma exists_finset_Ioo_ne_zero_of_cont {n : ℕ} {w : ℝ → ℝ}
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

private lemma satisfiesFieldZeroBot_logField {w : ℝ → ℝ}
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (hw0 : w 0 = 0)
    (hw_lim0 : Tendsto w (𝓝[>] 0) (𝓝 0)) : SatisfiesFieldZeroBot (logField w) := by
  refine (satisfiesFieldZeroBot_iff _).mpr ⟨by simp [logField_apply, hw0], ?_⟩
  refine EReal.tendsto_nhds_bot_iff_real.mpr fun R ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hw_lim0.eventually (Iio_mem_nhds (Real.exp_pos R))]
    with t ht hlt
  rw [logField_apply]; split_ifs with hwt0; · exact EReal.bot_lt_coe R
  exact EReal.coe_lt_coe_iff.mpr ((Real.log_lt_iff_lt_exp
    (lt_of_le_of_ne (hw_nn t (Ioo_subset_Icc_self ht)) (Ne.symm hwt0))).mpr hlt)

private lemma satisfiesFieldOneBot_logField {w : ℝ → ℝ}
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (hw1 : w 1 = 0)
    (hw_lim1 : Tendsto w (𝓝[<] 1) (𝓝 0)) : SatisfiesFieldOneBot (logField w) := by
  refine (satisfiesFieldOneBot_iff _).mpr ⟨by simp [logField_apply, hw1], ?_⟩
  refine EReal.tendsto_nhds_bot_iff_real.mpr fun R ↦ ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hw_lim1.eventually (Iio_mem_nhds (Real.exp_pos R))]
    with t ht hlt
  rw [logField_apply]; split_ifs with hwt0; · exact EReal.bot_lt_coe R
  exact EReal.coe_lt_coe_iff.mpr ((Real.log_lt_iff_lt_exp
    (lt_of_le_of_ne (hw_nn t (Ioo_subset_Icc_self ht)) (Ne.symm hwt0))).mpr hlt)

/-! ### Abstract trigonometric/periodic Hermite--Fejér theorem and counterexamples -/

/-- Repaired Theorem of Subsection 9.4: for strictly log-concave factors `L_i` on `[0, 1]` with
`L_i 0 = 0`, `Tendsto (L i) (𝓝[>] 0) (𝓝 0)`, and `0 ≤ d/dt log (L_i(t)/L_i(1 - t))` a.e. on
`(0, 1)`, an upper semicontinuous weight `w ≥ 0` on `[0, 1]` with `n + 1` nonzero values in
`(0, 1)`, `w 0 = 0`, `Tendsto w (𝓝[>] 0) (𝓝 0)`, `w 1 = 0`, and `Tendsto w (𝓝[<] 1) (𝓝 0)`, and
`α_j > 0`, there exist unique `C > 0` and `y ∈ openSimplex n` admitting interlaced maximizers
`0 < z_0 < y_1 < z_1 < ... < y_n < z_n < 1` satisfying `C * w(z_j) * ∏ k, L_k |z_j - y_k| = α_j`
and `IsMaxOn` on `[y_j, y_{j+1}]`. -/
theorem abstract_trig_hermiteFejer_interpolation {n : ℕ} {L : Fin n → ℝ → ℝ}
    (hL : ∀ i, IsStrictlyLogConcaveFactor (L i)) (hL0 : ∀ i, L i 0 = 0)
    (hlim0 : ∀ i, Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ i, ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      0 ≤ deriv (fun s ↦ Real.log (L i s / L i (1 - s))) t)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Icc 0 1))
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) ∨ Tendsto w (𝓝[<] 1) (𝓝 0))
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last n) < 1 ∧
        (∀ i : Fin n, z i.castSucc < cy.2 i ∧ cy.2 i < z i.succ) ∧
        (∀ j, cy.1 * w (z j) * ∏ k : Fin n, L k |z j - cy.2 k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ cy.1 * w t * ∏ k : Fin n, L k |t - cy.2 k|)
          (nodeInterval cy.2 j) (z j)) := by
  let K : Fin n → ℝ → ℝ := fun i s ↦ Real.log (L i |s|)
  have hK : ∀ i, IsSingularKernel (K i) :=
    fun i ↦ (hL i).isLogConcaveFactor.isSingularKernel_log_abs (hlim0 i)
  have hSC : ∀ i, IsStrictConcaveKernel (K i) :=
    fun i ↦ (hL i).isStrictConcaveKernel_log_abs (hlim0 i)
  have hPM0 : ∀ i, SatisfiesPM 0 (K i) :=
    fun i ↦ (satisfiesPM_log_abs_iff_ae_deriv (hL i).isLogConcaveFactor (hlim0 i)).mpr (hderiv i)
  have hJ := isFieldFunction_logField hw_nn hw_usc hw_supp
  have hJbd : SatisfiesFieldZeroBot (logField w) ∨ SatisfiesFieldOneBot (logField w) :=
    hw_lim.imp (satisfiesFieldZeroBot_logField hw_nn hw0) (satisfiesFieldOneBot_logField hw_nn hw1)
  have hFK : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, 0 < L i |s| ∧ K i s = Real.log (L i |s|) :=
    fun i s hs ↦ ⟨(hL i).isLogConcaveFactor.pos_Ioo ⟨abs_pos.mpr (hs.elim (fun h ↦ h.2.ne)
      (fun h ↦ h.1.ne')), abs_lt.mpr (hs.elim (fun h ↦ ⟨h.1, h.2.trans zero_lt_one⟩)
        (fun h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩))⟩, rfl⟩
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, heq, hmax⟩, huniq⟩ := hermiteFejer_of_homeomorph
    hK (fun i ↦ by rw [abs_zero, hL0 i]) hFK hw_nn hw_usc hJ
    (periodicDiffFunHomeomorph hK hSC hPM0 hJ hJbd)
    (periodicDiffFunHomeomorph_apply hK hSC hPM0 hJ hJbd) hα
  dsimp only at hC_pos hy_os hz_rel hz_sm heq hmax
  have hbd := pos_zero_last_of_weight_zero hy_os (fun j ↦ relIntIcc_subset _ (hz_rel j)) hα heq
  refine ⟨(C, y), ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hbd.1 hw0, hbd.2 hw1,
      fun i ↦ ⟨relIntIcc_lt_node' hy_os (hz_rel i.castSucc) i.2,
        relIntIcc_gt_node' hy_os (hz_rel i.succ) (Nat.succ_pos i.1)⟩, heq, hmax⟩,
    fun ⟨C', y'⟩ ⟨hC', hy', z', hz', hsm', _, _, _, heq', hmax'⟩ ↦
      huniq (C', y') ⟨hC', hy', z', hz', hsm', heq', hmax'⟩⟩

/-- Specialization of `abstract_trig_hermiteFejer_interpolation` when each `L_i` is `1`-periodic
and even (`L i (1 - t) = L i t`), so the `(PM_0)` derivative hypothesis holds identically. -/
theorem abstract_periodic_even_hermiteFejer_interpolation {n : ℕ} {L : Fin n → ℝ → ℝ}
    (hL : ∀ i, IsStrictlyLogConcaveFactor (L i)) (hL0 : ∀ i, L i 0 = 0)
    (hlim0 : ∀ i, Tendsto (L i) (𝓝[>] 0) (𝓝 0))
    (hper : ∀ i t, L i (t + 1) = L i t) (heven : ∀ i t, L i (-t) = L i t)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Icc 0 1))
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) ∨ Tendsto w (𝓝[<] 1) (𝓝 0))
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last n) < 1 ∧
        (∀ i : Fin n, z i.castSucc < cy.2 i ∧ cy.2 i < z i.succ) ∧
        (∀ j, cy.1 * w (z j) * ∏ k : Fin n, L k |z j - cy.2 k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ cy.1 * w t * ∏ k : Fin n, L k |t - cy.2 k|)
          (nodeInterval cy.2 j) (z j)) := by
  refine abstract_trig_hermiteFejer_interpolation hL hL0 hlim0 (fun i ↦ ?_)
    hw_nn hw_usc hw_supp hw0 hw1 hw_lim hα
  refine Eventually.of_forall fun t ht ↦ ?_
  have hev : (fun s ↦ Real.log (L i s / L i (1 - s))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hsym : L i (1 - s) = L i s := by
      calc L i (1 - s) = L i (-(s - 1)) := by rw [neg_sub]
        _ = L i (s - 1) := heven i _
        _ = L i (s - 1 + 1) := (hper i _).symm
        _ = L i s := by ring_nf
    rw [hsym, div_self ((hL i).isLogConcaveFactor.pos_Ioo hs).ne', Real.log_one]
  rw [((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv]

private lemma indicator_pair_weight_spec {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hab : a ≠ b) :
    let w : ℝ → ℝ := indicator {a, b} (fun _ ↦ (1 : ℝ))
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧ UpperSemicontinuousOn w (Icc 0 1) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      w 0 = 0 ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧ w 1 = 0 ∧ Tendsto w (𝓝[<] 1) (𝓝 0) := by
  intro w
  have hw0 : w 0 = 0 := indicator_of_notMem (by
    rintro (h | h) <;> [exact ha.1.ne h; exact hb.1.ne h]) _
  have hw1 : w 1 = 0 := indicator_of_notMem (by
    rintro (h | h) <;> [exact ha.2.ne' h; exact hb.2.ne' h]) _
  refine ⟨fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t,
    ((finite_singleton b).insert a).isClosed.upperSemicontinuousOn_indicator zero_le_one,
    ⟨{a, b}, fun t ht ↦ (Finset.mem_insert.mp ht).elim
      (fun h ↦ by subst h; exact ⟨ha, by simp [w]⟩)
      (fun h ↦ by rw [Finset.mem_singleton.mp h]; exact ⟨hb, by simp [w]⟩), Finset.card_pair hab⟩,
    hw0, (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha.1 hb.1)] with t ht
      symm; exact indicator_of_notMem (by
        simp [ne_of_lt (ht.2.trans_le (min_le_left _ _)),
          ne_of_lt (ht.2.trans_le (min_le_right _ _))]) _),
    hw1, (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
      filter_upwards [Ioo_mem_nhdsLT (max_lt ha.2 hb.2)] with t ht
      symm; exact indicator_of_notMem (by
        simp [ne_of_gt ((le_max_left a b).trans_lt ht.1),
          ne_of_gt ((le_max_right a b).trans_lt ht.1)]) _)⟩

/-- Counterexample for Subsection 9.4 Theorem (`homeo-arxiv-revision-final.tex:1840`):
right-continuity of `L` at `0` (`Tendsto L (𝓝[>] 0) (𝓝 0)`) cannot be omitted even when `L` is
`1`-periodic, even, vanishes at `0` and `1`, and is strictly log-concave on `[0, 1]`. -/
theorem trigAbstrMP_counterexample_discontinuous_at_zero :
    ∃ (L w : ℝ → ℝ) (α : Fin 2 → ℝ),
      (∀ t, L (t + 1) = L t) ∧ (∀ t, L (-t) = L t) ∧ L 0 = 0 ∧ L 1 = 0 ∧
      IsStrictlyLogConcaveFactor L ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧ UpperSemicontinuousOn w (Icc 0 1) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      w 0 = 0 ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧ w 1 = 0 ∧ Tendsto w (𝓝[<] 1) (𝓝 0) ∧
      (∀ j, 0 < α j) ∧ ¬ ∃ (C : ℝ) (y : Fin 1 → ℝ) (z : Fin 2 → ℝ), 0 < C ∧ y ∈ openSimplex 1 ∧
        (∀ j, z j ∈ relIntIcc (nodeInterval y j)) ∧
        (∀ j, C * w (z j) * ∏ k : Fin 1, L |z j - y k| = α j) := by
  let L : ℝ → ℝ := fun t ↦ if Int.fract t = 0 then 0 else Real.exp (Int.fract t * (1 - Int.fract t))
  let w : ℝ → ℝ := indicator {1 / 4, 3 / 4} (fun _ ↦ (1 : ℝ)); let α : Fin 2 → ℝ := ![1, 100]
  have hL_Ioo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → L t = Real.exp (t * (1 - t)) := fun ht ↦ by
    dsimp [L]; rw [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, ite_eq_right ht.1.ne']
  have hL0 : L 0 = 0 := by dsimp [L]; simp
  have hL1 : L 1 = 0 := by dsimp [L]; simp
  have hstrict : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
    refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ x * (1 - x)).continuousOn.congr
        fun t ht ↦ by rw [hL_Ioo ht, Real.log_exp]) ?_)
    rw [interior_Ioo]; intro x hx y hy hxy
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun s ↦ Real.log (L s)) t = 1 - 2 * t := fun t ht ↦ by
      have h' : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t :=
        ((hasDerivAt_id t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      exact (h'.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        dsimp only; rw [hL_Ioo hs, Real.log_exp])).deriv
    rw [hd x hx, hd y hy]; linarith
  have hL_lc : IsLogConcaveFactor L := by
    refine isLogConcaveFactor_of_concaveOn_log (fun t _ ↦ by
        dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun t ht ↦ by rw [hL_Ioo ht]; exact Real.exp_pos _) hstrict.concaveOn
      (fun y hy a _ ha _ _ ↦ by
        rw [hL0, Real.zero_rpow ha.ne', zero_mul]
        dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun x hx _ b _ hb _ ↦ by
        rw [hL1, Real.zero_rpow hb.ne', mul_zero]
        dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      (fun a _ ha _ _ ↦ by
        rw [hL0, Real.zero_rpow ha.ne', zero_mul]
        dsimp [L]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
  obtain ⟨hw_nn, hw_usc, hw_supp, hw0, hw_lim0, hw1, hw_lim1⟩ :=
    indicator_pair_weight_spec (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨L, w, α, fun t ↦ by dsimp [L]; rw [Int.fract_add_one], fun t ↦ by
      dsimp [L]
      by_cases h0 : Int.fract t = 0
      · simp only [Int.fract_neg_eq_zero.mpr h0, h0, ↓reduceIte]
      · have hne : 1 - Int.fract t ≠ 0 := sub_ne_zero.mpr (Int.fract_lt_one t).ne'
        simp only [Int.fract_neg h0, h0, hne, ↓reduceIte]; congr 1; ring,
    hL0, hL1, (isStrictlyLogConcaveFactor_iff L).mpr ⟨hL_lc, hstrict⟩,
    hw_nn, hw_usc, hw_supp, hw0, hw_lim0, hw1, hw_lim1,
    Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  rintro ⟨C, y, z, hC, hy, hz, heq⟩
  have hz0_lt : z 0 < y 0 := relIntIcc_lt_node' hy (hz 0) zero_lt_one
  have hz1_gt : y 0 < z 1 := relIntIcc_gt_node' hy (hz 1) zero_lt_one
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
  have hy01 := (mem_openSimplex_iff.mp hy).1 0
  have h1 : 1 ≤ L |1 / 4 - y 0| := by
    rw [hL_Ioo ⟨abs_pos.mpr (by linarith), abs_lt.mpr ⟨by linarith, by linarith⟩⟩]
    exact Real.one_le_exp (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr
      ⟨by linarith, by linarith⟩)))
  have h2 : L |3 / 4 - y 0| ≤ Real.exp 1 := by
    rw [hL_Ioo ⟨abs_pos.mpr (by linarith), abs_lt.mpr ⟨by linarith, by linarith⟩⟩]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|3 / 4 - y 0| - 1 / 2)])
  have hle1 : C ≤ 1 := by nlinarith
  have hle2 : 100 ≤ C * Real.exp 1 := by nlinarith
  nlinarith [Real.exp_one_lt_three]

/-- Counterexample for Subsection 9.4 Theorem (`homeo-arxiv-revision-final.tex:1840`):
periodic strictly log-concave factors without evenness or `(PM_0)` fail uniqueness. For
`c = 3 * log (35/11)` and `L(t) = fract t * (1 - fract t) * exp (-c * fract t)`, both `y = ![1/2]`
and `y' = ![1/3]` solve `G(1/4) = G(3/4) = 1`. -/
theorem trigAbstrMP_counterexample_not_symmetric_or_PM0 :
    ∃ (L w : ℝ → ℝ) (α : Fin 2 → ℝ),
      (∀ t, L (t + 1) = L t) ∧ Continuous L ∧ L 0 = 0 ∧ L 1 = 0 ∧
      Tendsto L (𝓝[>] 0) (𝓝 0) ∧ IsStrictlyLogConcaveFactor L ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧ UpperSemicontinuousOn w (Icc 0 1) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      w 0 = 0 ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧ w 1 = 0 ∧ Tendsto w (𝓝[<] 1) (𝓝 0) ∧
      (∀ j, 0 < α j) ∧ ¬ ∃! cy : ℝ × (Fin 1 → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex 1 ∧
        ∃ z : Fin 2 → ℝ, (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last 1) < 1 ∧
        (∀ i : Fin 1, z i.castSucc < cy.2 i ∧ cy.2 i < z i.succ) ∧
        (∀ j, cy.1 * w (z j) * ∏ k : Fin 1, L |z j - cy.2 k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ cy.1 * w t * ∏ k : Fin 1, L |t - cy.2 k|)
          (nodeInterval cy.2 j) (z j)) := by
  let c : ℝ := 3 * Real.log (35 / 11)
  let L : ℝ → ℝ := fun t ↦ Int.fract t * (1 - Int.fract t) * Real.exp (-c * Int.fract t)
  let w : ℝ → ℝ := indicator {1 / 4, 3 / 4} (fun _ ↦ (1 : ℝ)); let α : Fin 2 → ℝ := ![1, 1]
  have hL_Ico : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → L t = t * (1 - t) * Real.exp (-c * t) := fun ht ↦ by
    dsimp [L]; rw [Int.fract_eq_self.mpr ht]
  have hL_cont : Continuous L := by
    let g : ℝ → ℝ := fun x ↦ x * (1 - x) * Real.exp (-c * x)
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by simp [g]
    exact continuous_iff_continuousAt.mpr fun t ↦ by
      by_cases ht : Int.fract t = 0
      · refine ContinuousAt.tendsto (continuousAt_iff_continuous_left'_right'.mpr ?_)
        have hf0 : L t = 0 := by dsimp [L]; rw [ht]; simp
        let k : ℤ := ⌊t⌋
        have hk : (k : ℝ) = t := (sub_eq_zero.mp ht).symm
        have hl : Tendsto L (𝓝[<] t) (𝓝 0) := by
          have : Tendsto (fun s ↦ g (s - ((k : ℝ) - 1))) (𝓝[<] t) (𝓝 (g 1)) :=
            ((by fun_prop : Continuous fun s : ℝ ↦ g (s - ((k : ℝ) - 1))).continuousAt
              (x := t)).tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
              (congrArg 𝓝 (congrArg g (by rw [hk]; ring)))
          refine (hg1 ▸ this).congr' (by
            filter_upwards [Ioo_mem_nhdsLT (by linarith : t - 1 < t)] with s hs
            have hfl : ⌊s⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1, hk],
              by push_cast; linarith [hs.2, hk]⟩
            dsimp [L, g]; rw [Int.fract, hfl]; push_cast; ring_nf)
        have hr : Tendsto L (𝓝[>] t) (𝓝 0) := by
          have : Tendsto (fun s ↦ g (s - (k : ℝ))) (𝓝[>] t) (𝓝 (g 0)) :=
            ((by fun_prop : Continuous fun s : ℝ ↦ g (s - (k : ℝ))).continuousAt
              (x := t)).tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
              (congrArg 𝓝 (congrArg g (by rw [hk, sub_self])))
          refine (hg0 ▸ this).congr' (by
            filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + 1)] with s hs
            have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hs.1, hk],
              by linarith [hs.2, hk]⟩
            dsimp [L, g]; rw [Int.fract, hfl])
        refine ⟨?_, ?_⟩
        · dsimp [ContinuousWithinAt]; rw [hf0]; exact hl
        · dsimp [ContinuousWithinAt]; rw [hf0]; exact hr
      · have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm ht)
        have hlt1 : Int.fract t < 1 := Int.fract_lt_one t
        have hct : ContinuousAt (fun s : ℝ ↦ g (s - (⌊t⌋ : ℝ))) t :=
          (by fun_prop : Continuous fun s : ℝ ↦ g (s - (⌊t⌋ : ℝ))).continuousAt
        exact hct.congr (Eventually.mono (Ioo_mem_nhds
          (by linarith [hpos, show Int.fract t = t - ⌊t⌋ from rfl] : (⌊t⌋ : ℝ) < t)
          (by linarith [hlt1, show Int.fract t = t - ⌊t⌋ from rfl] : t < (⌊t⌋ : ℝ) + 1))
          fun s hs ↦ by
            have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
            dsimp [L, g]; rw [Int.fract, hfl])
  have hlog : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      Real.log (L t) = Real.log t + Real.log (1 - t) - c * t := fun ht ↦ by
    rw [hL_Ico (Ioo_subset_Ico_self ht),
      Real.log_mul (mul_pos ht.1 (sub_pos.mpr ht.2)).ne' (Real.exp_pos _).ne',
      Real.log_mul ht.1.ne' (sub_pos.mpr ht.2).ne', Real.log_exp]; ring
  have hstrict : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
    have h1 := strictConcaveOn_log_Ioi.subset (fun (_ : ℝ) (ht : _ ∈ Ioo 0 1) ↦ ht.1)
      (convex_Ioo 0 1)
    have h2 : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t : ℝ ↦ Real.log (1 - t)) := by
      refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      have hlt := strictConcaveOn_log_Ioi.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
        (fun h ↦ hxy (by linarith)) ha hb hab
      simp only [smul_eq_mul] at hlt ⊢
      simpa only [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by
        linear_combination hab] using hlt
    exact ((h1.add h2).add_concaveOn ⟨convex_Ioo 0 1, fun x _ y _ a b _ _ _ ↦ by
      simp only [smul_eq_mul]; linarith⟩).congr fun t ht ↦ (hlog ht).symm
  have hL0 : L 0 = 0 := by dsimp [L]; simp
  have hL1 : L 1 = 0 := by dsimp [L]; simp
  have hL_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L t := fun t _ ↦
    mul_nonneg (mul_nonneg (Int.fract_nonneg t) (sub_nonneg.mpr (Int.fract_lt_one t).le))
      (Real.exp_pos _).le
  have hL_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < L t := fun t ht ↦ by
    rw [hL_Ico (Ioo_subset_Ico_self ht)]
    exact mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (Real.exp_pos _)
  have hL_lc : IsLogConcaveFactor L := by
    refine isLogConcaveFactor_of_concaveOn_log hL_nn hL_pos hstrict.concaveOn ?_ ?_ ?_
    · intro y hy a _ ha _ _
      rw [hL0, Real.zero_rpow ha.ne', zero_mul]
      exact hL_nn _ ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    · intro x hx _ b _ hb _
      rw [hL1, Real.zero_rpow hb.ne', mul_zero]
      exact hL_nn _ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · intro a _ ha _ _
      rw [hL0, Real.zero_rpow ha.ne', zero_mul]
      exact hL_nn _ ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hw_nn, hw_usc, hw_supp, hw0, hw_lim0, hw1, hw_lim1⟩ :=
    indicator_pair_weight_spec (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hL_tend : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    simpa [hL0] using (hL_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨L, w, α, fun t ↦ by dsimp [L]; rw [Int.fract_add_one], hL_cont, hL0, hL1, hL_tend,
    (isStrictlyLogConcaveFactor_iff L).mpr ⟨hL_lc, hstrict⟩,
    hw_nn, hw_usc, hw_supp, hw0, hw_lim0, hw1, hw_lim1,
    Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  have hL_112 : L (1 / 12) = (11 / 144) * Real.exp (-c / 12) := by
    rw [hL_Ico (by norm_num)]; ring_nf
  have hL_512 : L (5 / 12) = (11 / 144) * Real.exp (-c / 12) := by
    rw [hL_Ico (by norm_num)]
    have he : Real.exp (-c * (5 / 12)) = Real.exp (-c / 3) * Real.exp (-c / 12) := by
      rw [← Real.exp_add]; ring_nf
    have hce : Real.exp (-c / 3) = 11 / 35 := by
      dsimp [c]; rw [show -(3 * Real.log (35 / 11)) / 3 = Real.log ((35 / 11)⁻¹) by
        rw [Real.log_inv]; ring, Real.exp_log (by norm_num)]; norm_num
    rw [he, hce]; ring
  have hL_14 : L (1 / 4) > 0 := hL_pos _ (by norm_num)
  have hL_112_pos : L (1 / 12) > 0 := hL_pos _ (by norm_num)
  have hsolve : ∀ {y₀ : ℝ} {C : ℝ}, y₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4) → 0 < C →
      C * L |1 / 4 - y₀| = 1 → C * L |3 / 4 - y₀| = 1 →
      0 < C ∧ (![y₀] : Fin 1 → ℝ) ∈ openSimplex 1 ∧ ∃ z : Fin 2 → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval ![y₀] j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last 1) < 1 ∧
        (∀ i : Fin 1, z i.castSucc < ![y₀] i ∧ ![y₀] i < z i.succ) ∧
        (∀ j, C * w (z j) * ∏ k : Fin 1, L |z j - ![y₀] k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ C * w t * ∏ k : Fin 1, L |t - ![y₀] k|)
          (nodeInterval ![y₀] j) (z j)) := by
    intro y₀ C hy₀ hC hG0 hG1
    have hy : (![y₀] : Fin 1 → ℝ) ∈ openSimplex 1 := (mem_openSimplex_iff).mpr
      ⟨fun i ↦ by
          fin_cases i; dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
        fun _ _ hij ↦ by omega⟩
    let z : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    have hw14 : w (1 / 4) = 1 := indicator_of_mem (by simp) _
    have hw34 : w (3 / 4) = 1 := indicator_of_mem (by simp) _
    have hmax : ∀ j : Fin 2, IsMaxOn (fun t ↦ C * w t * ∏ k : Fin 1, L |t - ![y₀] k|)
        (nodeInterval ![y₀] j) (z j) := fun j t ht ↦ by
      have heq_j : C * w (z j) * ∏ k : Fin 1, L |z j - ![y₀] k| = 1 := by
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, z, Matrix.cons_val_zero, Fin.prod_univ_one,
            hw14, mul_one, hG0]
        · simp only [Fin.mk_one, Fin.isValue, z, Matrix.cons_val_one, Matrix.cons_val_zero,
            Fin.prod_univ_one, hw34, mul_one, hG1]
      change C * w t * ∏ k : Fin 1, L |t - ![y₀] k| ≤ C * w (z j) * ∏ k : Fin 1, L |z j - ![y₀] k|
      rw [heq_j]; fin_cases j
      · have hty : t ≤ y₀ := by
          have h := (mem_nodeInterval_iff.mp ht).2
          change t ≤ extNode ![y₀] (0 : Fin 2).succ at h
          rw [extNode_succ_eq' ![y₀] (j := 0) zero_lt_one] at h; exact h
        by_cases h14 : t = 1 / 4
        · subst h14
          simp only [Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_one, hw14, mul_one,
            hG0, le_rfl]
        · have hwt : w t = 0 := indicator_of_notMem (by
            simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h); · exact h14 h
            · linarith [hy₀.2]) _
          simp [hwt]
      · have hty : y₀ ≤ t := by
          have h := (mem_nodeInterval_iff.mp ht).1
          change extNode ![y₀] (Fin.last 1).castSucc ≤ t at h
          rw [extNode_castSucc_eq' ![y₀] (j := Fin.last 1) (by decide)] at h; exact h
        by_cases h34 : t = 3 / 4
        · subst h34
          simp only [Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_one, hw34, mul_one,
            hG1, le_rfl]
        · have hwt : w t = 0 := indicator_of_notMem (by
            simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h); · linarith [hy₀.1]
            · exact h34 h) _
          simp [hwt]
    refine ⟨hC, hy, z, fun j ↦ ?_,
        Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [z],
        by norm_num [z], by norm_num [z],
        fun i ↦ by
          fin_cases i
          simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
            z, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
        fun j ↦ ?_, hmax⟩
    · fin_cases j
      · rw [relIntIcc_nodeInterval_of_val_eq_zero hy zero_lt_one rfl]
        exact ⟨by norm_num [z], by norm_num [z]; linarith [hy₀.1]⟩
      · rw [relIntIcc_nodeInterval_of_val_eq_n hy zero_lt_one rfl]
        exact ⟨by norm_num [z]; linarith [hy₀.2], by norm_num [z]⟩
    · fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, z, α, Matrix.cons_val_zero, Fin.prod_univ_one,
          hw14, mul_one, hG0]
      · simp only [Fin.mk_one, Fin.isValue, z, α, Matrix.cons_val_one, Matrix.cons_val_zero,
          Fin.prod_univ_one, hw34, mul_one, hG1]
  rintro ⟨_, _, huniq⟩
  have hsol1 := huniq ((L (1 / 4))⁻¹, ![1 / 2]) (hsolve ⟨by norm_num, by norm_num⟩
    (inv_pos.mpr hL_14) (by rw [show |1 / 4 - (1 / 2 : ℝ)| = 1 / 4 by norm_num,
      inv_mul_cancel₀ hL_14.ne']) (by rw [show |3 / 4 - (1 / 2 : ℝ)| = 1 / 4 by norm_num,
      inv_mul_cancel₀ hL_14.ne']))
  have hsol2 := huniq ((L (1 / 12))⁻¹, ![1 / 3]) (hsolve ⟨by norm_num, by norm_num⟩
    (inv_pos.mpr hL_112_pos) (by rw [show |1 / 4 - (1 / 3 : ℝ)| = 1 / 12 by norm_num,
      inv_mul_cancel₀ hL_112_pos.ne']) (by
        rw [show |3 / 4 - (1 / 3 : ℝ)| = 5 / 12 by norm_num, hL_512, ← hL_112,
          inv_mul_cancel₀ hL_112_pos.ne']))
  exact absurd (congrFun (congrArg Prod.snd (hsol1.trans hsol2.symm)) 0) (by norm_num)

/-- Counterexample for Subsection 9.4 Theorem (`homeo-arxiv-revision-final.tex:1840`):
without strict log-concavity on `(0, 1)`, even a `1`-periodic, even, continuous, log-concave
factor `L` satisfying `L 0 = L 1 = 0` and `(PM_0)` admits infinitely many solutions: for
`L(t) = min (3 * fract t) (min 1 (3 * (1 - fract t)))`, `w = indicator {1/10, 9/10} 1`, and
`α = ![1, 1]`, every `y₀ ∈ (13/30, 17/30)` with `C = 1` solves the problem. -/
theorem trigAbstrMP_counterexample_not_strictly_logConcave :
    ∃ (L w : ℝ → ℝ) (α : Fin 2 → ℝ),
      (∀ t, L (t + 1) = L t) ∧ (∀ t, L (-t) = L t) ∧ L 0 = 0 ∧ L 1 = 0 ∧
      Tendsto L (𝓝[>] 0) (𝓝 0) ∧ IsLogConcaveFactor L ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧ UpperSemicontinuousOn w (Icc 0 1) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      w 0 = 0 ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧ w 1 = 0 ∧ Tendsto w (𝓝[<] 1) (𝓝 0) ∧
      (∀ j, 0 < α j) ∧ ¬ ∃! cy : ℝ × (Fin 1 → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex 1 ∧
        ∃ z : Fin 2 → ℝ, (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last 1) < 1 ∧
        (∀ i : Fin 1, z i.castSucc < cy.2 i ∧ cy.2 i < z i.succ) ∧
        (∀ j, cy.1 * w (z j) * ∏ k : Fin 1, L |z j - cy.2 k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ cy.1 * w t * ∏ k : Fin 1, L |t - cy.2 k|)
          (nodeInterval cy.2 j) (z j)) := by
  let L : ℝ → ℝ := fun t ↦ min (3 * Int.fract t) (min 1 (3 * (1 - Int.fract t)))
  let w : ℝ → ℝ := indicator {1 / 10, 9 / 10} (fun _ ↦ (1 : ℝ)); let α : Fin 2 → ℝ := ![1, 1]
  have hL_Ico : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → L t = min (3 * t) (min 1 (3 * (1 - t))) :=
    fun ht ↦ by dsimp [L]; rw [Int.fract_eq_self.mpr ht]
  have hL_Icc : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → L t = min (3 * t) (min 1 (3 * (1 - t))) :=
    fun ht ↦ (eq_or_lt_of_le ht.2).elim (fun h ↦ by subst h; dsimp [L]; norm_num)
      (fun h ↦ hL_Ico ⟨ht.1, h⟩)
  have hL_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L t := fun t ht ↦ by
    rw [hL_Icc ht]; exact le_min (by linarith [ht.1]) (le_min zero_le_one (by linarith [ht.2]))
  have hL_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < L t := fun t ht ↦ by
    rw [hL_Icc (Ioo_subset_Icc_self ht)]
    exact lt_min (by linarith [ht.1]) (lt_min zero_lt_one (by linarith [ht.2]))
  have hL_lc : IsLogConcaveFactor L := (isLogConcaveFactor_iff L).mpr ⟨hL_nn, hL_pos,
    fun x hx y hy a b ha hb hab ↦ by
      have hc : a * x + b * y ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
      have hgm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hL_nn x hx) (hL_nn y hy) hab
      refine hgm.trans (by
        rw [hL_Icc hc]
        refine le_min ?_ (le_min ?_ ?_)
        · nlinarith [mul_le_mul_of_nonneg_left ((hL_Icc hx).le.trans (min_le_left _ _)) ha.le,
            mul_le_mul_of_nonneg_left ((hL_Icc hy).le.trans (min_le_left _ _)) hb.le]
        · nlinarith [mul_le_mul_of_nonneg_left ((hL_Icc hx).le.trans
            ((min_le_right _ _).trans (min_le_left _ _))) ha.le,
            mul_le_mul_of_nonneg_left ((hL_Icc hy).le.trans
            ((min_le_right _ _).trans (min_le_left _ _))) hb.le]
        · nlinarith [mul_le_mul_of_nonneg_left ((hL_Icc hx).le.trans
            ((min_le_right _ _).trans (min_le_right _ _))) ha.le,
            mul_le_mul_of_nonneg_left ((hL_Icc hy).le.trans
            ((min_le_right _ _).trans (min_le_right _ _))) hb.le])⟩
  have hlim0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have htend : Tendsto (fun t : ℝ ↦ 3 * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ 3 * t) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    exact htend.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with t ht
      rw [hL_Ico ⟨ht.1.le, by linarith [ht.2]⟩,
        min_eq_left (le_min (by linarith [ht.2]) (by linarith [ht.2]))])
  obtain ⟨hw_nn, hw_usc, hw_supp, hw0, hw_lim0, hw1, hw_lim1⟩ :=
    indicator_pair_weight_spec (a := 1 / 10) (b := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨L, w, α, fun t ↦ by dsimp [L]; rw [Int.fract_add_one], fun t ↦ by
      dsimp [L]
      by_cases h0 : Int.fract t = 0
      · simp only [Int.fract_neg_eq_zero.mpr h0, h0]
      · rw [Int.fract_neg h0, sub_sub_cancel]; ac_rfl,
    by dsimp [L]; simp, by dsimp [L]; simp, hlim0, hL_lc,
    hw_nn, hw_usc, hw_supp, hw0, hw_lim0, hw1, hw_lim1,
    Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  have hsolve : ∀ {y₀ : ℝ}, y₀ ∈ Ioo (13 / 30 : ℝ) (17 / 30) →
      (0 : ℝ) < 1 ∧ (![y₀] : Fin 1 → ℝ) ∈ openSimplex 1 ∧ ∃ z : Fin 2 → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval ![y₀] j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last 1) < 1 ∧
        (∀ i : Fin 1, z i.castSucc < ![y₀] i ∧ ![y₀] i < z i.succ) ∧
        (∀ j, (1 : ℝ) * w (z j) * ∏ k : Fin 1, L |z j - ![y₀] k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ (1 : ℝ) * w t * ∏ k : Fin 1, L |t - ![y₀] k|)
          (nodeInterval ![y₀] j) (z j)) := by
    intro y₀ hy₀
    have hy : (![y₀] : Fin 1 → ℝ) ∈ openSimplex 1 := (mem_openSimplex_iff).mpr
      ⟨fun i ↦ by
          fin_cases i; dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
        fun _ _ hij ↦ by omega⟩
    let z : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    have hL0 : L |1 / 10 - y₀| = 1 := by
      rw [abs_of_neg (by linarith [hy₀.1]), neg_sub,
        hL_Icc ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩]
      exact (min_eq_right (min_le_of_left_le (by linarith [hy₀.1]))).trans
        (min_eq_left (by linarith [hy₀.2]))
    have hL1 : L |9 / 10 - y₀| = 1 := by
      rw [abs_of_pos (by linarith [hy₀.2]), hL_Icc ⟨by linarith [hy₀.2], by linarith [hy₀.1]⟩]
      exact (min_eq_right (min_le_of_left_le (by linarith [hy₀.2]))).trans
        (min_eq_left (by linarith [hy₀.1]))
    have hw110 : w (1 / 10) = 1 := indicator_of_mem (by simp) _
    have hw910 : w (9 / 10) = 1 := indicator_of_mem (by simp) _
    have hmax : ∀ j : Fin 2, IsMaxOn (fun t ↦ (1 : ℝ) * w t * ∏ k : Fin 1, L |t - ![y₀] k|)
        (nodeInterval ![y₀] j) (z j) := fun j t ht ↦ by
      have heq_j : (1 : ℝ) * w (z j) * ∏ k : Fin 1, L |z j - ![y₀] k| = 1 := by
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, z, Matrix.cons_val_zero, Fin.prod_univ_one,
            hw110, hL0, mul_one]
        · simp only [Fin.mk_one, Fin.isValue, z, Matrix.cons_val_one, Matrix.cons_val_zero,
            Fin.prod_univ_one, hw910, hL1, mul_one]
      change (1 : ℝ) * w t * ∏ k : Fin 1, L |t - ![y₀] k| ≤
        (1 : ℝ) * w (z j) * ∏ k : Fin 1, L |z j - ![y₀] k|
      rw [heq_j]; fin_cases j
      · have hty : t ≤ y₀ := by
          have h := (mem_nodeInterval_iff.mp ht).2
          change t ≤ extNode ![y₀] (0 : Fin 2).succ at h
          rw [extNode_succ_eq' ![y₀] (j := 0) zero_lt_one] at h; exact h
        by_cases h110 : t = 1 / 10
        · subst h110
          simp only [Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_one, hw110, hL0, mul_one,
            le_rfl]
        · have hwt : w t = 0 := indicator_of_notMem (by
            simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h); · exact h110 h
            · linarith [hy₀.2]) _
          simp [hwt]
      · have hty : y₀ ≤ t := by
          have h := (mem_nodeInterval_iff.mp ht).1
          change extNode ![y₀] (Fin.last 1).castSucc ≤ t at h
          rw [extNode_castSucc_eq' ![y₀] (j := Fin.last 1) (by decide)] at h; exact h
        by_cases h910 : t = 9 / 10
        · subst h910
          simp only [Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_one, hw910, hL1, mul_one,
            le_rfl]
        · have hwt : w t = 0 := indicator_of_notMem (by
            simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h); · linarith [hy₀.1]
            · exact h910 h) _
          simp [hwt]
    refine ⟨one_pos, hy, z, fun j ↦ ?_,
        Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [z],
        by norm_num [z], by norm_num [z],
        fun i ↦ by
          fin_cases i
          simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
            z, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
        fun j ↦ ?_, hmax⟩
    · fin_cases j
      · rw [relIntIcc_nodeInterval_of_val_eq_zero hy zero_lt_one rfl]
        exact ⟨by norm_num [z], by norm_num [z]; linarith [hy₀.1]⟩
      · rw [relIntIcc_nodeInterval_of_val_eq_n hy zero_lt_one rfl]
        exact ⟨by norm_num [z]; linarith [hy₀.2], by norm_num [z]⟩
    · fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, z, α, Matrix.cons_val_zero, Fin.prod_univ_one,
          hw110, hL0, mul_one]
      · simp only [Fin.mk_one, Fin.isValue, z, α, Matrix.cons_val_one, Matrix.cons_val_zero,
          Fin.prod_univ_one, hw910, hL1, mul_one]
  rintro ⟨_, _, huniq⟩
  have h1 := huniq (1, ![7 / 15]) (hsolve ⟨by norm_num, by norm_num⟩)
  have h2 := huniq (1, ![8 / 15]) (hsolve ⟨by norm_num, by norm_num⟩)
  exact absurd (congrFun (congrArg Prod.snd (h1.trans h2.symm)) 0) (by norm_num)

private lemma abs_sin_pi_rpow_spec {ν : ℝ} (hν : 0 < ν) :
    let L : ℝ → ℝ := fun t ↦ |Real.sin (Real.pi * t)| ^ ν
    (∀ t, L (t + 1) = L t) ∧ (∀ t, L (-t) = L t) ∧ L 0 = 0 ∧ L 1 = 0 ∧
      Tendsto L (𝓝[>] 0) (𝓝 0) ∧ IsStrictlyLogConcaveFactor L := by
  intro L
  have hsin_pos : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 0 < Real.sin (Real.pi * t) := fun ht ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hL_Ioo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → L t = Real.sin (Real.pi * t) ^ ν := fun ht ↦ by
    dsimp [L]; rw [abs_of_pos (hsin_pos ht)]
  have hL0 : L 0 = 0 := by dsimp [L]; simp [Real.zero_rpow hν.ne']
  have hL1 : L 1 = 0 := by dsimp [L]; simp [Real.zero_rpow hν.ne']
  have hper : ∀ t, L (t + 1) = L t := fun t ↦ by
    dsimp [L]; rw [mul_add, mul_one, Real.sin_add_pi, abs_neg]
  have heven : ∀ t, L (-t) = L t := fun t ↦ by
    dsimp [L]; rw [mul_neg, Real.sin_neg, abs_neg]
  have hlim0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt L 0 := by
      have h1 : Continuous fun t : ℝ ↦ |Real.sin (Real.pi * t)| :=
        continuous_abs.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      exact ((h1.rpow_const fun _ ↦ Or.inr hν.le).continuousAt)
    simpa [hL0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_eq : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      Real.log (L t) = ν * Real.log (Real.sin (Real.pi * t)) := fun ht ↦ by
    rw [hL_Ioo ht, Real.log_rpow (hsin_pos ht)]
  have hlog_deriv : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ Real.log (L s))
        (ν * (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) t := fun {t} ht ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
        (Real.cos (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sin (Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul Real.pi)
    have hl : HasDerivAt (fun s ↦ ν * Real.log (Real.sin (Real.pi * s)))
        (ν * (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) t := by
      simpa [mul_comm, mul_div_assoc] using (hs.log (hsin_pos ht).ne').const_mul ν
    exact hl.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hlog_eq hs)
  have hcot_anti : StrictAntiOn (fun s ↦ Real.cos (Real.pi * s) / Real.sin (Real.pi * s))
      (Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
    · refine ContinuousOn.div ?_ ?_ fun t ht ↦ (hsin_pos ht).ne'
      · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Ioo]; intro t ht
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
          (-Real.sin (Real.pi * t) * Real.pi) t :=
        (Real.hasDerivAt_cos (Real.pi * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul Real.pi)
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
          (Real.cos (Real.pi * t) * Real.pi) t :=
        (Real.hasDerivAt_sin (Real.pi * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul Real.pi)
      rw [(hc.fun_div hs (hsin_pos ht).ne').deriv]
      have hnum : (-Real.sin (Real.pi * t) * Real.pi) * Real.sin (Real.pi * t) -
          Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi) = -Real.pi := by
        calc (-Real.sin (Real.pi * t) * Real.pi) * Real.sin (Real.pi * t) -
              Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)
            = -Real.pi * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by ring
          _ = -Real.pi := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hnum]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (sq_pos_of_pos (hsin_pos ht))
  have hstrict : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ Real.log (L t)) := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
      (fun t ht ↦ (hlog_deriv ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioo]; intro x hx y hy hxy
    rw [(hlog_deriv hx).deriv, (hlog_deriv hy).deriv]
    have hlt := hcot_anti hx hy hxy
    have : Real.pi * Real.cos (Real.pi * y) / Real.sin (Real.pi * y) <
        Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
      simpa [mul_div_assoc] using mul_lt_mul_of_pos_left hlt Real.pi_pos
    exact mul_lt_mul_of_pos_left this hν
  have hL_lc : IsLogConcaveFactor L := by
    refine isLogConcaveFactor_of_concaveOn_log
      (fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun t ht ↦ by rw [hL_Ioo ht]; exact Real.rpow_pos_of_pos (hsin_pos ht) _)
      hstrict.concaveOn
      (fun _ _ a _ ha _ _ ↦ by
        rw [hL0, Real.zero_rpow ha.ne', zero_mul]; exact Real.rpow_nonneg (abs_nonneg _) _)
      (fun _ _ _ b _ hb _ ↦ by
        rw [hL1, Real.zero_rpow hb.ne', mul_zero]; exact Real.rpow_nonneg (abs_nonneg _) _)
      (fun a _ ha _ _ ↦ by
        rw [hL0, Real.zero_rpow ha.ne', zero_mul]; exact Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨hper, heven, hL0, hL1, hlim0, (isStrictlyLogConcaveFactor_iff L).mpr ⟨hL_lc, hstrict⟩⟩

/-- Counterexample for Subsection 9.4 Theorem (`homeo-arxiv-revision-final.tex:1840`):
the endpoint conditions `w 0 = 0` and `w 1 = 0` cannot be omitted even when `w` is upper
semicontinuous with `Tendsto w (𝓝[>] 0) (𝓝 0)` and `Tendsto w (𝓝[<] 1) (𝓝 0)` and
`L(t) = |sin(π t)|`. -/
theorem trigAbstrMP_counterexample_nonzero_weight_at_endpoints :
    ∃ (L w : ℝ → ℝ) (α : Fin 2 → ℝ),
      (∀ t, L (t + 1) = L t) ∧ (∀ t, L (-t) = L t) ∧ L 0 = 0 ∧ L 1 = 0 ∧
      Tendsto L (𝓝[>] 0) (𝓝 0) ∧ IsStrictlyLogConcaveFactor L ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧ UpperSemicontinuousOn w (Icc 0 1) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      Tendsto w (𝓝[>] 0) (𝓝 0) ∧ Tendsto w (𝓝[<] 1) (𝓝 0) ∧ (∀ j, 0 < α j) ∧
      ¬ ∃ (C : ℝ) (y : Fin 1 → ℝ) (z : Fin 2 → ℝ), 0 < C ∧ y ∈ openSimplex 1 ∧
        (∀ j, z j ∈ relIntIcc (nodeInterval y j)) ∧ 0 < z 0 ∧ z 1 < 1 ∧
        (∀ j, C * w (z j) * ∏ k : Fin 1, L |z j - y k| = α j) ∧
        (∀ j, IsMaxOn (fun t ↦ C * w t * ∏ k : Fin 1, L |t - y k|) (nodeInterval y j) (z j)) := by
  let L : ℝ → ℝ := fun t ↦ |Real.sin (Real.pi * t)|
  let w : ℝ → ℝ := fun t ↦
    indicator ({0, 1} : Set ℝ) (fun _ ↦ (1 : ℝ)) t +
      indicator ({1 / 4, 3 / 4} : Set ℝ) (fun _ ↦ (1 / 100 : ℝ)) t
  let α : Fin 2 → ℝ := ![1, 1]
  have hL_eq : L = fun t ↦ |Real.sin (Real.pi * t)| ^ (1 : ℝ) :=
    funext fun t ↦ (Real.rpow_one _).symm
  obtain ⟨hper, heven, hL0, hL1, hlim0, hL_st⟩ := abs_sin_pi_rpow_spec one_pos
  rw [← hL_eq] at hper heven hL0 hL1 hlim0 hL_st
  have hw0 : w 0 = 1 := by
    dsimp [w]; rw [indicator_of_mem (by simp), indicator_of_notMem (by norm_num)]; norm_num
  have hw14 : w (1 / 4) = 1 / 100 := by
    dsimp [w]; rw [indicator_of_notMem (by norm_num), indicator_of_mem (by simp)]; norm_num
  have hw34 : w (3 / 4) = 1 / 100 := by
    dsimp [w]; rw [indicator_of_notMem (by norm_num), indicator_of_mem (by simp)]; norm_num
  have hw_usc : UpperSemicontinuousOn w (Icc 0 1) :=
    (((finite_singleton (1 : ℝ)).insert 0).isClosed.upperSemicontinuousOn_indicator
      zero_le_one).add
      (((finite_singleton (3 / 4 : ℝ)).insert (1 / 4 : ℝ)).isClosed.upperSemicontinuousOn_indicator
        (by norm_num))
  have hw_lim0 : Tendsto w (𝓝[>] 0) (𝓝 0) := (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    symm; dsimp [w]
    rw [indicator_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl) <;> linarith [ht.1, ht.2]),
      indicator_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl) <;> linarith [ht.1, ht.2]),
      add_zero])
  have hw_lim1 : Tendsto w (𝓝[<] 1) (𝓝 0) := (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with t ht
    symm; dsimp [w]
    rw [indicator_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl) <;> linarith [ht.1, ht.2]),
      indicator_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl) <;> linarith [ht.1, ht.2]),
      add_zero])
  refine ⟨L, w, α, hper, heven, hL0, hL1, hlim0, hL_st,
    fun t _ ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) t)
      (indicator_nonneg (fun _ _ ↦ by norm_num) t),
    hw_usc, ⟨{1 / 4, 3 / 4}, fun t ht ↦ (Finset.mem_insert.mp ht).elim
      (fun h ↦ by subst h; exact ⟨by norm_num, by rw [hw14]; norm_num⟩)
      (fun h ↦ by rw [Finset.mem_singleton.mp h]; exact ⟨by norm_num, by rw [hw34]; norm_num⟩),
      by norm_num⟩, hw_lim0, hw_lim1, Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩, ?_⟩
  rintro ⟨C, y, z, hC, hy, hz, hz0_pos, hz1_lt, heq, hmax⟩
  have hz0_lt : z 0 < y 0 := relIntIcc_lt_node' hy (hz 0) zero_lt_one
  have hz1_gt : y 0 < z 1 := relIntIcc_gt_node' hy (hz 1) zero_lt_one
  have hz_mem : ∀ j : Fin 2, z j = 1 / 4 ∨ z j = 3 / 4 := fun j ↦ by
    have hj01 : z j ∈ Ioo (0 : ℝ) 1 := by
      fin_cases j
      · exact ⟨hz0_pos, hz0_lt.trans ((mem_openSimplex_iff.mp hy).1 0).2⟩
      · exact ⟨((mem_openSimplex_iff.mp hy).1 0).1.trans hz1_gt, hz1_lt⟩
    by_contra hnot; push Not at hnot
    have h0 := heq j; change C * w (z j) * _ = _ at h0
    have hwz : w (z j) = 0 := by
      dsimp [w]
      rw [indicator_of_notMem (by
          simp only [mem_insert_iff, mem_singleton_iff]
          rintro (h | h) <;> linarith [hj01.1, hj01.2, h]),
        indicator_of_notMem (by
          simp only [mem_insert_iff, mem_singleton_iff]
          rintro (h | h); · exact hnot.1 h
          · exact hnot.2 h), add_zero]
    rw [hwz, mul_zero, zero_mul] at h0; fin_cases j <;> norm_num [α] at h0
  have hz0_eq : z 0 = 1 / 4 := (hz_mem 0).elim id fun _ ↦ by
    exfalso; rcases hz_mem 1 with _ | _ <;> linarith
  have hz1_eq : z 1 = 3 / 4 := (hz_mem 1).elim (fun _ ↦ by exfalso; linarith) id
  have hy_gt : (1 / 4 : ℝ) < y 0 := hz0_eq ▸ hz0_lt
  have hy_lt : y 0 < 3 / 4 := hz1_eq ▸ hz1_gt
  have hle : C * w 0 * ∏ k : Fin 1, L |0 - y k| ≤ C * w (z 0) * ∏ k : Fin 1, L |z 0 - y k| :=
    hmax 0 (mem_nodeInterval_iff.mpr ⟨by rw [show (0 : Fin 2).castSucc = 0 from rfl, extNode_zero],
      by
        rw [extNode_succ_eq' y (j := 0) zero_lt_one,
          show y ⟨(0 : Fin 2).1, zero_lt_one⟩ = y 0 from congrArg y (Fin.ext rfl)]
        linarith⟩)
  simp only [Fin.prod_univ_one, zero_sub, abs_neg, hz0_eq, hw0, hw14, mul_one] at hle
  have hsin_ge : (1 / 2 : ℝ) ≤ L |y 0| := by
    dsimp [L]; rw [abs_of_pos (by linarith : 0 < y 0), abs_of_pos
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))]
    rw [← Real.sin_pi_div_six]
    rcases le_total (y 0) (1 / 2) with hle2 | hge2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · rw [← Real.sin_pi_sub (Real.pi * y 0)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hL_le1 : L |1 / 4 - y 0| ≤ 1 := Real.abs_sin_le_one _
  nlinarith

/-! ### Subsection 9.4 Corollary (parts (a), (b), periodicity, and counterexamples) -/

private lemma differentiableAt_sin_pi_abs_sub_rpow {y ν t : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hne : t ≠ y) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Real.sin (Real.pi * |s - y|) ^ ν) t := by
  have habs_lt : |t - y| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy.2], by linarith [ht.2, hy.1]⟩
  have habs_pos : 0 < |t - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsin_pos : 0 < Real.sin (Real.pi * |t - y|) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos habs_pos) (by nlinarith [Real.pi_pos])
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ((by fun_prop : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sin (Real.pi * (y - s)))
        t).rpow_const (Or.inl (by
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hsin_pos
      exact hsin_pos.ne'))).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by
        dsimp only; rw [abs_of_neg (sub_neg.mpr hs), neg_sub])
  · refine ((by fun_prop : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sin (Real.pi * (s - y)))
        t).rpow_const (Or.inl (by
      rw [abs_of_pos (sub_pos.mpr hgt)] at hsin_pos
      exact hsin_pos.ne'))).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ by
        dsimp only; rw [abs_of_pos (sub_pos.mpr hs)])

private lemma eq_zero_at_endpoints_of_cont_tendsto {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 1)) (hw_lim0 : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_lim1 : Tendsto w (𝓝[<] 1) (𝓝 0)) : w 0 = 0 ∧ w 1 = 0 := by
  have h0_nhds : 𝓝[Ioo (0 : ℝ) 1] 0 = 𝓝[>] 0 :=
    le_antisymm (nhdsWithin_mono 0 fun _ h ↦ h.1)
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)))
  have h1_nhds : 𝓝[Ioo (0 : ℝ) 1] 1 = 𝓝[<] 1 :=
    le_antisymm (nhdsWithin_mono 1 fun _ h ↦ h.2)
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)))
  refine ⟨tendsto_nhds_unique ((hw_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (h0_nhds ▸ nhdsWithin_mono 0 Ioo_subset_Icc_self)) hw_lim0,
    tendsto_nhds_unique ((hw_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left
      (h1_nhds ▸ nhdsWithin_mono 1 Ioo_subset_Icc_self)) hw_lim1⟩

private lemma prod_sin_pi_pow_eq_sign {n : ℕ} {ν : Fin n → ℕ} {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) {z : Fin (n + 1) → ℝ}
    (hz : ∀ j, z j ∈ relIntIcc (nodeInterval y j)) (j : Fin (n + 1)) :
    ∏ k : Fin n, Real.sin (Real.pi * (z j - y k)) ^ ν k =
      (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) *
        ∏ k : Fin n, Real.sin (Real.pi * |z j - y k|) ^ (ν k : ℝ) := by
  have hpart : ∀ k : Fin n, Real.sin (Real.pi * (z j - y k)) ^ ν k =
      (if j.1 ≤ k.1 then (-1 : ℝ) ^ ν k else 1) * Real.sin (Real.pi * |z j - y k|) ^ (ν k : ℝ) := by
    intro k; rw [Real.rpow_natCast]
    by_cases hjk : j.1 ≤ k.1
    · simp only [hjk, ↓reduceIte]
      have hlt : z j < y k := by
        have hlt_j : z j < y ⟨j.1, lt_of_le_of_lt hjk k.2⟩ :=
          relIntIcc_lt_node' hy (hz j) (lt_of_le_of_lt hjk k.2)
        rcases eq_or_lt_of_le hjk with heq | hlt'
        · exact (show (⟨j.1, lt_of_le_of_lt hjk k.2⟩ : Fin n) = k from Fin.ext heq) ▸ hlt_j
        · exact hlt_j.trans ((mem_openSimplex_iff.mp hy).2 (show (⟨j.1, _⟩ : Fin n) < k from hlt'))
      rw [abs_of_neg (sub_neg.mpr hlt),
        show Real.pi * -(z j - y k) = -(Real.pi * (z j - y k)) by ring, Real.sin_neg]
      rw [← mul_pow]; simp
    · simp only [hjk, ↓reduceIte, one_mul]
      have hgt : y k < z j := by
        have hjpos : 0 < j.1 := by omega
        have hgt_j : y ⟨j.1 - 1, by have := j.2; omega⟩ < z j :=
          relIntIcc_gt_node' hy (hz j) hjpos
        rcases eq_or_lt_of_le (show k.1 ≤ j.1 - 1 by omega) with heq | hlt'
        · exact (show (⟨j.1 - 1, by have := j.2; omega⟩ : Fin n) = k from
            Fin.ext heq.symm) ▸ hgt_j
        · exact ((mem_openSimplex_iff.mp hy).2 (show k < ⟨j.1 - 1, _⟩ from hlt')).trans hgt_j
      rw [abs_of_pos (sub_pos.mpr hgt)]
  simp_rw [hpart, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_pow_eq_pow_sum]

/-- Repaired Corollary of Subsection 9.4, part (a) (`homeo-arxiv-revision-final.tex:1859-1869`):
for differentiable `w ≥ 0` on `[0, 1]` with `n + 1` nonzero values in `(0, 1)` and vanishing
limits at `0⁺` and `1⁻`, `ν_k > 0`, and `α_j > 0`, there exist unique `C > 0` and
`y ∈ openSimplex n` admitting interlaced interior maximizers
`0 < z_0 < y_1 < z_1 < ... < y_n < z_n < 1` satisfying `w(z_j) * S(z_j) = α_j`,
`deriv (w * S) (z_j) = 0`, and `IsMaxOn (w * S) (nodeInterval y j) (z_j)`. -/
theorem trig_weighted_hermiteFejer_interpolation {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ w (Icc 0 1) t)
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    (hw_lim0 : Tendsto w (𝓝[>] 0) (𝓝 0)) (hw_lim1 : Tendsto w (𝓝[<] 1) (𝓝 0))
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last n) < 1 ∧
        (∀ i : Fin n, z i.castSucc < cy.2 i ∧ cy.2 i < z i.succ) ∧
        (∀ j, w (z j) * (cy.1 * ∏ k : Fin n, Real.sin (Real.pi * |z j - cy.2 k|) ^ ν k) = α j) ∧
        (∀ j, deriv (fun t ↦ w t * (cy.1 * ∏ k : Fin n, Real.sin (Real.pi * |t - cy.2 k|) ^ ν k))
          (z j) = 0) ∧
        (∀ j, IsMaxOn (fun t ↦ w t * (cy.1 * ∏ k : Fin n, Real.sin (Real.pi * |t - cy.2 k|) ^ ν k))
          (nodeInterval cy.2 j) (z j)) := by
  let L : Fin n → ℝ → ℝ := fun i t ↦ |Real.sin (Real.pi * t)| ^ ν i
  have hw_cont : ContinuousOn w (Icc 0 1) := fun t ht ↦ (hw_diff t ht).continuousWithinAt
  obtain ⟨hw0, hw1⟩ := eq_zero_at_endpoints_of_cont_tendsto hw_cont hw_lim0 hw_lim1
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hz0, hzn, hint, heq_G, hmax_G⟩, huniq⟩ :=
    abstract_periodic_even_hermiteFejer_interpolation
      (fun i ↦ (abs_sin_pi_rpow_spec (hν i)).2.2.2.2.2)
      (fun i ↦ (abs_sin_pi_rpow_spec (hν i)).2.2.1)
      (fun i ↦ (abs_sin_pi_rpow_spec (hν i)).2.2.2.2.1)
      (fun i ↦ (abs_sin_pi_rpow_spec (hν i)).1)
      (fun i ↦ (abs_sin_pi_rpow_spec (hν i)).2.1)
      hw_nn hw_cont.upperSemicontinuousOn hw_supp hw0 hw1 (Or.inl hw_lim0) hα
  dsimp only at hC_pos hy_os hz_rel hz_sm hz0 hzn hint heq_G hmax_G
  have hprod_eq : ∀ {y' : Fin n → ℝ}, y' ∈ openSimplex n → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ∀ C' : ℝ, w t * (C' * ∏ k : Fin n, Real.sin (Real.pi * |t - y' k|) ^ ν k) =
        C' * w t * ∏ k : Fin n, L k |t - y' k| := fun {y'} hy' {t} ht C' ↦ by
    have habs_sin : ∀ k : Fin n,
        |Real.sin (Real.pi * |t - y' k|)| = Real.sin (Real.pi * |t - y' k|) := fun k ↦ by
      have hyk := (mem_openSimplex_iff.mp hy').1 k
      have habs_le1 : |t - y' k| ≤ 1 :=
        abs_le.mpr ⟨by linarith [ht.1, hyk.2], by linarith [ht.2, hyk.1]⟩
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (by nlinarith [Real.pi_pos]))
    simp only [L, habs_sin]; ring
  have hz_Ioo : ∀ j, z j ∈ Ioo (0 : ℝ) 1 := fun j ↦
    ⟨hz0.trans_le (hz_sm.monotone (Fin.zero_le j)),
      (hz_sm.monotone (Fin.le_last j)).trans_lt hzn⟩
  have hmax_S : ∀ j, IsMaxOn
      (fun t ↦ w t * (C * ∏ k : Fin n, Real.sin (Real.pi * |t - y k|) ^ ν k))
      (nodeInterval y j) (z j) := fun j t ht ↦ by
    have h1 := hprod_eq hy_os
      (nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy_os) j ht) C
    have h2 := hprod_eq hy_os (Ioo_subset_Icc_self (hz_Ioo j)) C
    change w t * (C * ∏ k : Fin n, Real.sin (Real.pi * |t - y k|) ^ ν k) ≤
      w (z j) * (C * ∏ k : Fin n, Real.sin (Real.pi * |z j - y k|) ^ ν k)
    rw [h1, h2]; exact hmax_G j ht
  have hderiv : ∀ j, deriv
      (fun t ↦ w t * (C * ∏ k : Fin n, Real.sin (Real.pi * |t - y k|) ^ ν k)) (z j) = 0 := by
    intro j
    have hdiff_w : DifferentiableAt ℝ w (z j) :=
      (hw_diff (z j) (Ioo_subset_Icc_self (hz_Ioo j))).differentiableAt
        (Icc_mem_nhds (hz_Ioo j).1 (hz_Ioo j).2)
    have hdiff_S : DifferentiableAt ℝ
        (fun t ↦ C * ∏ k : Fin n, Real.sin (Real.pi * |t - y k|) ^ ν k) (z j) :=
      (DifferentiableAt.fun_finsetProd fun k _ ↦
        differentiableAt_sin_pi_abs_sub_rpow ((mem_openSimplex_iff.mp hy_os).1 k) (hz_Ioo j)
          fun heq ↦ not_mem_relIntIcc_nodeInterval_node hy_os j k (heq ▸ hz_rel j)).const_mul C
    have hloc : IsLocalMax (fun t ↦ w t * (C * ∏ k : Fin n, Real.sin (Real.pi * |t - y k|) ^ ν k))
        (z j) := by
      have ha : extNode y j.castSucc < z j := by
        by_cases hj0 : j.1 = 0
        · rw [show j = 0 from Fin.ext hj0, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
            extNode_zero]; exact hz0
        · rw [extNode_castSucc_eq' y hj0]
          exact relIntIcc_gt_node' hy_os (hz_rel j) (Nat.pos_of_ne_zero hj0)
      have hb : z j < extNode y j.succ := by
        by_cases hjn : j.1 = n
        · rw [show j = Fin.last n from Fin.ext hjn, Fin.succ_last, extNode_last]; exact hzn
        · rw [extNode_succ_eq' y (by have := j.2; omega)]
          exact relIntIcc_lt_node' hy_os (hz_rel j) (by have := j.2; omega)
      exact Eventually.mono (Ioo_mem_nhds ha hb) fun t ht ↦
        hmax_S j (mem_nodeInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)
    exact hloc.deriv_eq_zero
  refine ⟨(C, y), ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hz0, hzn, hint, fun j ↦ by
      rw [hprod_eq hy_os (Ioo_subset_Icc_self (hz_Ioo j)) C]; exact heq_G j, hderiv, hmax_S⟩, ?_⟩
  rintro ⟨C', y'⟩ ⟨hC', hy', z', hz', hsm', hz'0, hz'n, hint', heq', _, hmax'⟩
  refine huniq (C', y') ⟨hC', hy', z', hz', hsm', hz'0, hz'n, hint', fun j ↦ ?_, fun j t ht ↦ ?_⟩
  · have hz'01 := nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy') j
      (relIntIcc_subset _ (hz' j))
    rw [← hprod_eq hy' hz'01 C']; exact heq' j
  · have ht01 := nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy') j ht
    have hz'01 := nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy') j
      (relIntIcc_subset _ (hz' j))
    change C' * w t * ∏ k : Fin n, L k |t - y' k| ≤ C' * w (z' j) * ∏ k : Fin n, L k |z' j - y' k|
    rw [← hprod_eq hy' ht01 C', ← hprod_eq hy' hz'01 C']; exact hmax' j ht

/-- Repaired Corollary of Subsection 9.4, part (b) (`homeo-arxiv-revision-final.tex:1870-1878`):
for positive integers `ν_k : ℕ`, the signed product `T(t) = C * ∏ k, sin(π (t - y_k)) ^ ν_k`
satisfies `w(z_j) * T(z_j) = (-1)^(∑_{k ≥ j} ν_k) * α_j` (in 0-based `Fin n`, `j.1 ≤ k.1`) and
`deriv (w * T) (z_j) = 0`. -/
theorem trig_weighted_hermiteFejer_interpolation_nat {n : ℕ} {ν : Fin n → ℕ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ w (Icc 0 1) t)
    (hw_supp : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = n + 1)
    (hw_lim0 : Tendsto w (𝓝[>] 0) (𝓝 0)) (hw_lim1 : Tendsto w (𝓝[<] 1) (𝓝 0))
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, 0 < α j) :
    ∃! cy : ℝ × (Fin n → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex n ∧ ∃ z : Fin (n + 1) → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧
        0 < z 0 ∧ z (Fin.last n) < 1 ∧
        (∀ i : Fin n, z i.castSucc < cy.2 i ∧ cy.2 i < z i.succ) ∧
        (∀ j, w (z j) * (cy.1 * ∏ k : Fin n, Real.sin (Real.pi * (z j - cy.2 k)) ^ ν k) =
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * α j) ∧
        (∀ j, deriv (fun t ↦ w t * (cy.1 * ∏ k : Fin n, Real.sin (Real.pi * (t - cy.2 k)) ^ ν k))
          (z j) = 0) ∧
        (∀ j, IsMaxOn (fun t ↦ w t * (cy.1 * ∏ k : Fin n,
            Real.sin (Real.pi * |t - cy.2 k|) ^ (ν k : ℝ))) (nodeInterval cy.2 j) (z j)) := by
  obtain ⟨⟨C, y⟩,
      ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hz0, hzn, hint, heq_r, hderiv_r, hmax_r⟩, huniq⟩ :=
    trig_weighted_hermiteFejer_interpolation (fun i ↦ Nat.cast_pos.mpr (hν i))
      hw_nn hw_diff hw_supp hw_lim0 hw_lim1 hα
  dsimp only at hC_pos hy_os hz_rel hz_sm hz0 hzn hint heq_r hderiv_r hmax_r
  have hderiv_T : ∀ j, deriv
      (fun t ↦ w t * (C * ∏ k : Fin n, Real.sin (Real.pi * (t - y k)) ^ ν k)) (z j) = 0 := by
    intro j
    have ha : extNode y j.castSucc < z j := by
      by_cases hj0 : j.1 = 0
      · rw [show j = 0 from Fin.ext hj0, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
          extNode_zero]; exact hz0
      · rw [extNode_castSucc_eq' y hj0]
        exact relIntIcc_gt_node' hy_os (hz_rel j) (Nat.pos_of_ne_zero hj0)
    have hb : z j < extNode y j.succ := by
      by_cases hjn : j.1 = n
      · rw [show j = Fin.last n from Fin.ext hjn, Fin.succ_last, extNode_last]; exact hzn
      · rw [extNode_succ_eq' y (by have := j.2; omega)]
        exact relIntIcc_lt_node' hy_os (hz_rel j) (by have := j.2; omega)
    let ε : ℝ := (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k)
    have hev : (fun t ↦ w t * (C * ∏ k : Fin n, Real.sin (Real.pi * (t - y k)) ^ ν k)) =ᶠ[𝓝 (z j)]
        fun t ↦ ε * (w t * (C * ∏ k : Fin n, Real.sin (Real.pi * |t - y k|) ^ (ν k : ℝ))) := by
      filter_upwards [Ioo_mem_nhds ha hb] with t ht
      have ht_rel : t ∈ relIntIcc (nodeInterval y j) := by
        rw [relIntIcc_nodeInterval_eq hy_os j]
        exact ⟨mem_nodeInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩, fun _ ↦ ht.1, fun _ ↦ ht.2⟩
      have hprod := prod_sin_pi_pow_eq_sign (ν := ν) hy_os
        (z := Function.update z j t) (fun m ↦ by
          by_cases hm : m = j; · subst hm; simpa using ht_rel
          · simpa [Function.update_of_ne hm] using hz_rel m) j
      simp only [Function.update_self] at hprod
      rw [hprod]; dsimp [ε]; ring
    rw [hev.deriv_eq, deriv_const_mul_field, hderiv_r j, mul_zero]
  refine ⟨(C, y), ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hz0, hzn, hint, fun j ↦ ?_, hderiv_T, hmax_r⟩,
      ?_⟩
  · rw [prod_sin_pi_pow_eq_sign hy_os hz_rel j]
    linear_combination
      (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k) * heq_r j
  · rintro ⟨C', y'⟩ ⟨hC', hy', z', hz', hsm', hz'0, hz'n, hint', heq', hderiv', hmax'⟩
    have heq_abs : ∀ j, w (z' j) * (C' * ∏ k : Fin n,
        Real.sin (Real.pi * |z' j - y' k|) ^ (ν k : ℝ)) = α j := fun j ↦ by
      have hz'01 := nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy') j
        (relIntIcc_subset _ (hz' j))
      have hsin_nn : ∀ k : Fin n, 0 ≤ Real.sin (Real.pi * |z' j - y' k|) := fun k ↦ by
        have hyk := (mem_openSimplex_iff.mp hy').1 k
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg _))
          (by nlinarith [Real.pi_pos, (abs_le.mpr ⟨by linarith [hz'01.1, hyk.2],
            by linarith [hz'01.2, hyk.1]⟩ : |z' j - y' k| ≤ 1)])
      have h_abs := congrArg abs (heq' j)
      rw [prod_sin_pi_pow_eq_sign hy' hz' j] at h_abs
      have hsign1 : |(-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k)| = 1 :=
        by simp
      rw [abs_mul, abs_of_nonneg (hw_nn _ hz'01), abs_mul, abs_of_pos hC', abs_mul, hsign1, one_mul,
        abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hsin_nn k) _),
        abs_mul, hsign1, one_mul, abs_of_pos (hα j)] at h_abs
      exact h_abs
    refine huniq (C', y') ⟨hC', hy', z', hz', hsm', hz'0, hz'n, hint', heq_abs, fun j ↦ ?_, hmax'⟩
    have ha : extNode y' j.castSucc < z' j := by
      by_cases hj0 : j.1 = 0
      · rw [show j = 0 from Fin.ext hj0, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
          extNode_zero]; exact hz'0
      · rw [extNode_castSucc_eq' y' hj0]
        exact relIntIcc_gt_node' hy' (hz' j) (Nat.pos_of_ne_zero hj0)
    have hb : z' j < extNode y' j.succ := by
      by_cases hjn : j.1 = n
      · rw [show j = Fin.last n from Fin.ext hjn, Fin.succ_last, extNode_last]; exact hz'n
      · rw [extNode_succ_eq' y' (by have := j.2; omega)]
        exact relIntIcc_lt_node' hy' (hz' j) (by have := j.2; omega)
    let ε : ℝ := (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1), ν k)
    have hε2 : ε * ε = 1 := by dsimp [ε]; rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hev : (fun t ↦ w t * (C' * ∏ k : Fin n, Real.sin (Real.pi * |t - y' k|) ^ (ν k : ℝ)))
        =ᶠ[𝓝 (z' j)]
        fun t ↦ ε * (w t * (C' * ∏ k : Fin n, Real.sin (Real.pi * (t - y' k)) ^ ν k)) := by
      filter_upwards [Ioo_mem_nhds ha hb] with t ht
      have ht_rel : t ∈ relIntIcc (nodeInterval y' j) := by
        rw [relIntIcc_nodeInterval_eq hy' j]
        exact ⟨mem_nodeInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩, fun _ ↦ ht.1, fun _ ↦ ht.2⟩
      have hprod := prod_sin_pi_pow_eq_sign (ν := ν) hy'
        (z := Function.update z' j t) (fun m ↦ by
          by_cases hm : m = j; · subst hm; simpa using ht_rel
          · simpa [Function.update_of_ne hm] using hz' m) j
      simp only [Function.update_self] at hprod
      rw [hprod]; linear_combination
        -(w t * (C' * ∏ k : Fin n, Real.sin (Real.pi * |t - y' k|) ^ (ν k : ℝ))) * hε2
    rw [hev.deriv_eq, deriv_const_mul_field, hderiv' j, mul_zero]

private lemma trigPoly_exists_of_list_even :
    ∀ (d : ℕ) (L : List ℝ), L.length = 2 * d →
      ∃ a b : Fin (d + 1) → ℝ, ∀ t : ℝ, (L.map fun u ↦ Real.sin (Real.pi * (t - u))).prod =
        ∑ m : Fin (d + 1), (a m * Real.cos (2 * Real.pi * (m.1 : ℝ) * t) +
          b m * Real.sin (2 * Real.pi * (m.1 : ℝ) * t)) := by
  intro d; induction d with
  | zero =>
    intro L hL
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hL)
    subst hnil
    exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun t ↦ by simp⟩
  | succ d ih =>
    intro L hL
    rcases L with _ | ⟨u, _ | ⟨v, L'⟩⟩
    · simp at hL
    · simp at hL; omega
    · obtain ⟨a, b, hab⟩ := ih L' (by simp at hL; omega)
      have hpair : ∀ t : ℝ, Real.sin (Real.pi * (t - u)) * Real.sin (Real.pi * (t - v)) =
          (1 / 2 * Real.cos (Real.pi * (u - v))) +
            (-(1 / 2) * Real.cos (Real.pi * (u + v))) * Real.cos (2 * Real.pi * t) +
            (-(1 / 2) * Real.sin (Real.pi * (u + v))) * Real.sin (2 * Real.pi * t) := fun t ↦ by
        have h1 := Real.cos_sub (Real.pi * (t - u)) (Real.pi * (t - v))
        have h2 := Real.cos_add (Real.pi * (t - u)) (Real.pi * (t - v))
        have h3 := Real.cos_sub (2 * Real.pi * t) (Real.pi * (u + v))
        have heq1 : Real.pi * (t - u) - Real.pi * (t - v) = -(Real.pi * (u - v)) := by ring
        have heq2 : Real.pi * (t - u) + Real.pi * (t - v) = 2 * Real.pi * t - Real.pi * (u + v) :=
          by ring
        rw [heq1, Real.cos_neg] at h1; rw [heq2, h3] at h2; linarith
      -- Combine trig poly of degree d with linear combination of 1, cos(2π t), sin(2π t)
      let c₀ : ℝ := 1 / 2 * Real.cos (Real.pi * (u - v))
      let c₁ : ℝ := -(1 / 2) * Real.cos (Real.pi * (u + v))
      let s₁ : ℝ := -(1 / 2) * Real.sin (Real.pi * (u + v))
      -- Helper: represent a single harmonic (m : Fin (d + 1)) multiplied by (c₀ + c₁ cos + s₁ sin)
      have hterm : ∀ m : Fin (d + 1), ∃ am bm : Fin (d + 2) → ℝ, ∀ t : ℝ,
          (c₀ + c₁ * Real.cos (2 * Real.pi * t) + s₁ * Real.sin (2 * Real.pi * t)) *
            (a m * Real.cos (2 * Real.pi * (m.1 : ℝ) * t) +
              b m * Real.sin (2 * Real.pi * (m.1 : ℝ) * t)) =
          ∑ k : Fin (d + 2), (am k * Real.cos (2 * Real.pi * (k.1 : ℝ) * t) +
            bm k * Real.sin (2 * Real.pi * (k.1 : ℝ) * t)) := fun m ↦ by
        let k₀ : Fin (d + 2) := m.castSucc
        let k₁ : Fin (d + 2) := m.succ
        let km : Fin (d + 2) := ⟨if m.1 = 0 then 1 else m.1 - 1, by
          have := m.2; split_ifs <;> omega⟩
        -- Product-to-sum identities for angle A = 2π m t and B = 2π t
        let am : Fin (d + 2) → ℝ := fun k ↦
          (if k = k₀ then c₀ * a m else 0) +
          (if k = k₁ then (c₁ * a m - s₁ * b m) / 2 else 0) +
          (if k = km then (c₁ * a m + s₁ * b m) / 2 else 0)
        let bm : Fin (d + 2) → ℝ := fun k ↦
          (if k = k₀ then c₀ * b m else 0) +
          (if k = k₁ then (c₁ * b m + s₁ * a m) / 2 else 0) +
          (if k = km then (if m.1 = 0 then -(c₁ * b m - s₁ * a m) / 2
            else (c₁ * b m - s₁ * a m) / 2) else 0)
        refine ⟨am, bm, fun t ↦ ?_⟩
        simp only [am, bm, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        set A : ℝ := 2 * Real.pi * (m.1 : ℝ) * t; set B : ℝ := 2 * Real.pi * t
        have hA1 : 2 * Real.pi * (k₁.1 : ℝ) * t = A + B := by
          dsimp [k₁, A, B]; push_cast; ring
        have hA0 : 2 * Real.pi * (k₀.1 : ℝ) * t = A := rfl
        have hcc := Real.cos_add A B; have hcc' := Real.cos_sub A B
        have hss := Real.sin_add A B; have hss' := Real.sin_sub A B
        by_cases hm0 : m.1 = 0
        · have hA_eq : A = 0 := by dsimp [A]; rw [hm0]; simp
          have hAm : 2 * Real.pi * (km.1 : ℝ) * t = B := by
            dsimp [km, B]; simp only [hm0, ↓reduceIte]; simp
          rw [hA0, hA1, hAm]; simp only [hm0, ↓reduceIte]
          rw [hA_eq, Real.cos_zero, Real.sin_zero, zero_add]
          ring
        · have hAm : 2 * Real.pi * (km.1 : ℝ) * t = A - B := by
            dsimp [km, A, B]; simp only [hm0, ↓reduceIte]
            rw [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]; push_cast; ring
          rw [hA0, hA1, hAm]; simp only [hm0, ↓reduceIte]; rw [hcc, hcc', hss, hss']
          ring
      choose am bm hmb using hterm
      refine ⟨fun k ↦ ∑ m : Fin (d + 1), am m k, fun k ↦ ∑ m : Fin (d + 1), bm m k, fun t ↦ ?_⟩
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, hpair t, hab t]
      change (c₀ + c₁ * Real.cos (2 * Real.pi * t) + s₁ * Real.sin (2 * Real.pi * t)) *
        ∑ m : Fin (d + 1), (a m * Real.cos (2 * Real.pi * (m.1 : ℝ) * t) +
          b m * Real.sin (2 * Real.pi * (m.1 : ℝ) * t)) = _
      rw [Finset.mul_sum]; simp_rw [hmb]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_add_distrib]; simp_rw [Finset.sum_mul]

/-- Note in Subsection 9.4 Corollary (`homeo-arxiv-revision-final.tex:1878`): if `∑ k, ν_k` is
even, then `T(t) = C * ∏ k, sin(π (t - y_k)) ^ ν_k` is `1`-periodic and expands as a
trigonometric polynomial of degree at most `(∑ k, ν_k) / 2`. -/
theorem trig_prod_sin_pow_periodic_of_even {n : ℕ} {ν : Fin n → ℕ}
    (heven : Even (∑ k : Fin n, ν k)) (C : ℝ) (y : Fin n → ℝ) :
    (∀ t : ℝ, C * ∏ k : Fin n, Real.sin (Real.pi * (t + 1 - y k)) ^ ν k =
      C * ∏ k : Fin n, Real.sin (Real.pi * (t - y k)) ^ ν k) ∧
    ∃ a b : Fin ((∑ k : Fin n, ν k) / 2 + 1) → ℝ, ∀ t : ℝ,
      C * ∏ k : Fin n, Real.sin (Real.pi * (t - y k)) ^ ν k =
        ∑ m : Fin ((∑ k : Fin n, ν k) / 2 + 1),
          (a m * Real.cos (2 * Real.pi * (m.1 : ℝ) * t) +
            b m * Real.sin (2 * Real.pi * (m.1 : ℝ) * t)) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hsin : ∀ k : Fin n, Real.sin (Real.pi * (t + 1 - y k)) ^ ν k =
        (-1 : ℝ) ^ ν k * Real.sin (Real.pi * (t - y k)) ^ ν k := fun k ↦ by
      rw [show Real.pi * (t + 1 - y k) = Real.pi * (t - y k) + Real.pi by ring,
        Real.sin_add_pi, neg_pow]
    simp_rw [hsin, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, heven.neg_one_pow, one_mul]
  · let L : List ℝ := ((List.finRange n).map fun k ↦ List.replicate (ν k) (y k)).flatten
    have hL_len : L.length = 2 * ((∑ k : Fin n, ν k) / 2) := by
      have hsum : L.length = ∑ k : Fin n, ν k := by
        dsimp [L]; rw [List.length_flatten, List.map_map]
        simp only [Function.comp_def, List.length_replicate]
        rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
      obtain ⟨d, hd⟩ := heven; omega
    have hL_prod : ∀ t : ℝ, (L.map fun u ↦ Real.sin (Real.pi * (t - u))).prod =
        ∏ k : Fin n, Real.sin (Real.pi * (t - y k)) ^ ν k := fun t ↦ by
      dsimp [L]; rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
      simp only [Function.comp_def, List.map_replicate, List.prod_replicate]
      rw [← List.prod_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
    obtain ⟨a, b, hab⟩ := trigPoly_exists_of_list_even ((∑ k : Fin n, ν k) / 2) L hL_len
    refine ⟨fun m ↦ C * a m, fun m ↦ C * b m, fun t ↦ ?_⟩
    rw [← hL_prod t, hab t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Erratum counterexample for `arXiv:2112.11029v3`, Subsection 9.4 Corollary part (a)
(`homeo-arxiv-revision-final.tex:1859-1869`): without the global interval-maximality condition
`IsMaxOn`, the stationary-point condition `deriv (w * S) (z_j) = 0` allows a spurious solution
`(C', y') = (1, ![1/2])` with a non-global stationary point `z'_0 = 1/4`, so uniqueness fails. -/
theorem trigWeightedMP_local_extrema_not_unique :
    ∃ (w : ℝ → ℝ) (α : Fin 2 → ℝ) (C' : ℝ) (y' : Fin 1 → ℝ) (z' : Fin 2 → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ w (Icc 0 1) t) ∧
      (∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2) ∧
      Tendsto w (𝓝[>] 0) (𝓝 0) ∧ Tendsto w (𝓝[<] 1) (𝓝 0) ∧ (∀ j, 0 < α j) ∧
      0 < C' ∧ y' ∈ openSimplex 1 ∧ (∀ j, z' j ∈ relIntIcc (nodeInterval y' j)) ∧ StrictMono z' ∧
      0 < z' 0 ∧ z' 1 < 1 ∧
      (∀ j, w (z' j) * (C' * ∏ k : Fin 1, Real.sin (Real.pi * |z' j - y' k|) ^ (1 : ℝ)) = α j) ∧
      (∀ j, deriv (fun t ↦ w t * (C' * ∏ k : Fin 1, Real.sin (Real.pi * |t - y' k|) ^ (1 : ℝ)))
        (z' j) = 0) ∧
      ¬ IsMaxOn (fun t ↦ w t * (C' * ∏ k : Fin 1, Real.sin (Real.pi * |t - y' k|) ^ (1 : ℝ)))
        (nodeInterval y' 0) (z' 0) ∧
      ¬ ∃! cy : ℝ × (Fin 1 → ℝ), 0 < cy.1 ∧ cy.2 ∈ openSimplex 1 ∧ ∃ z : Fin 2 → ℝ,
        (∀ j, z j ∈ relIntIcc (nodeInterval cy.2 j)) ∧ StrictMono z ∧ 0 < z 0 ∧ z 1 < 1 ∧
        (∀ j, w (z j) * (cy.1 * ∏ k : Fin 1, Real.sin (Real.pi * |z j - cy.2 k|) ^ (1 : ℝ)) = α j) ∧
        (∀ j, deriv (fun t ↦ w t * (cy.1 * ∏ k : Fin 1,
          Real.sin (Real.pi * |t - cy.2 k|) ^ (1 : ℝ))) (z j) = 0) := by
  let w : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t) * (1 + 100 * (t - 1 / 4) ^ 2)
  let y' : Fin 1 → ℝ := ![1 / 2]
  let g : ℝ → ℝ := fun t ↦ w t * (1 * ∏ k : Fin 1, Real.sin (Real.pi * |t - y' k|) ^ (1 : ℝ))
  have hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht ↦
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [Real.pi_pos, ht.2])) (by nlinarith [sq_nonneg (t - 1 / 4)])
  have hw_diff : Differentiable ℝ w :=
    (Real.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)).mul
      ((differentiable_const _).add ((differentiable_const _).mul
        ((differentiable_id.sub_const _).pow 2)))
  have hw_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t := fun t ht ↦
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by nlinarith [Real.pi_pos, ht.2])) (by nlinarith [sq_nonneg (t - 1 / 4)])
  have hw0 : w 0 = 0 := by dsimp [w]; simp
  have hw1 : w 1 = 0 := by dsimp [w]; simp
  have hw_lim0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    simpa [hw0] using (hw_diff 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw_lim1 : Tendsto w (𝓝[<] 1) (𝓝 0) := by
    simpa [hw1] using (hw_diff 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hy' : y' ∈ openSimplex 1 := (mem_openSimplex_iff).mpr
    ⟨fun i ↦ by fin_cases i; norm_num [y'], fun _ _ hij ↦ by omega⟩
  have hg_cont : Continuous g := by
    refine hw_diff.continuous.mul (continuous_const.mul (continuous_finsetProd _ fun k _ ↦ ?_))
    have h1 : Continuous fun t : ℝ ↦ Real.sin (Real.pi * |t - y' k|) :=
      Real.continuous_sin.comp
        (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))
    exact h1.rpow_const fun _ ↦ Or.inr zero_le_one
  obtain ⟨z₁, hz₁_mem, hz₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)) hg_cont.continuousOn
  have hg_34 : 0 < g (3 / 4) := by
    have h1 : Real.sin (Real.pi * |(3 / 4 : ℝ) - 1 / 2|) = Real.sin (Real.pi / 4) := by
      congr 1; norm_num; ring
    have hpos : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])
    dsimp [g, y']
    simp only [Fin.prod_univ_one, Real.rpow_one, one_mul, Matrix.cons_val_zero, h1]
    exact mul_pos (hw_pos (3 / 4) (by norm_num)) hpos
  have hz₁_pos : 0 < g z₁ := hg_34.trans_le (hz₁_max (by norm_num : (3 / 4 : ℝ) ∈ Icc (1 / 2) 1))
  have hz₁_Ioo : z₁ ∈ Ioo (1 / 2 : ℝ) 1 := ⟨lt_of_le_of_ne hz₁_mem.1 fun h ↦ by
      rw [← h] at hz₁_pos; dsimp [g, y'] at hz₁_pos; simp at hz₁_pos,
    lt_of_le_of_ne hz₁_mem.2 fun h ↦ by
      rw [h] at hz₁_pos; dsimp [g, y'] at hz₁_pos; simp [hw1] at hz₁_pos⟩
  have hg_left : ∀ {t : ℝ}, t < 1 / 2 →
      g t = (1 / 2) * Real.sin (2 * Real.pi * t) * (1 + 100 * (t - 1 / 4) ^ 2) := fun {t} ht ↦ by
    dsimp [g, w, y']
    simp only [Fin.prod_univ_one, Real.rpow_one, one_mul, Matrix.cons_val_zero]
    rw [abs_of_neg (sub_neg.mpr ht), neg_sub,
      show Real.pi * (1 / 2 - t) = Real.pi / 2 - Real.pi * t by ring, Real.sin_pi_div_two_sub]
    have h2 := Real.sin_two_mul (Real.pi * t)
    rw [show 2 * (Real.pi * t) = 2 * Real.pi * t by ring] at h2; rw [h2]; ring
  have hg_14 : g (1 / 4) = 1 / 2 := by
    rw [hg_left (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hg_112 : g (1 / 12) = 17 / 18 := by
    rw [hg_left (by norm_num : (1 / 12 : ℝ) < 1 / 2)]
    rw [show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num
  let z' : Fin 2 → ℝ := ![1 / 4, z₁]; let α : Fin 2 → ℝ := ![1 / 2, g z₁]
  have hS : ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 ∧ w t ≠ 0) ∧ S.card = 2 :=
    ⟨{1 / 4, 3 / 4}, fun t ht ↦ (Finset.mem_insert.mp ht).elim
      (fun h ↦ by subst h; exact ⟨by norm_num, (hw_pos _ (by norm_num)).ne'⟩)
      (fun h ↦ by
        rw [Finset.mem_singleton.mp h]; exact ⟨by norm_num, (hw_pos _ (by norm_num)).ne'⟩),
      by norm_num⟩
  have hα : ∀ j, 0 < α j := Fin.forall_fin_two.mpr ⟨by norm_num [α], hz₁_pos⟩
  have hz'_rel : ∀ j, z' j ∈ relIntIcc (nodeInterval y' j) := fun j ↦ by
    fin_cases j
    · rw [relIntIcc_nodeInterval_of_val_eq_zero hy' zero_lt_one rfl]; norm_num [z', y']
    · rw [relIntIcc_nodeInterval_of_val_eq_n hy' zero_lt_one rfl]
      exact ⟨hz₁_Ioo.1, hz₁_Ioo.2.le⟩
  have hz'_sm : StrictMono z' := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exact (by norm_num : (1 / 4 : ℝ) < 1 / 2).trans hz₁_Ioo.1
  have hderiv0 : deriv g (1 / 4) = 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * Real.pi * t)) 0 (1 / 4) := by
      have h := ((Real.hasDerivAt_sin (2 * Real.pi * (1 / 4 : ℝ))).comp (1 / 4 : ℝ)
        (by simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi))).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + 100 * (t - 1 / 4) ^ 2) 0 (1 / 4) := by
      have h := (hasDerivAt_const (1 / 4 : ℝ) 1).add
        ((((hasDerivAt_id' (1 / 4 : ℝ)).sub_const (1 / 4 : ℝ)).pow 2).const_mul 100)
      exact h.congr_deriv (by norm_num)
    exact ((hd1.mul hd2).congr_of_eventuallyEq (Eventually.mono
      (Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)) fun t ht ↦ hg_left ht)).deriv.trans
      (by ring)
  have hderiv1 : deriv g z₁ = 0 :=
    (show IsLocalMax g z₁ from Eventually.mono (Ioo_mem_nhds hz₁_Ioo.1 hz₁_Ioo.2) fun _ ht ↦
      hz₁_max (Ioo_subset_Icc_self ht)).deriv_eq_zero
  have hderiv' : ∀ j, deriv g (z' j) = 0 := Fin.forall_fin_two.mpr ⟨hderiv0, hderiv1⟩
  have hnot_max : ¬ IsMaxOn g (nodeInterval y' 0) (z' 0) := fun hmax ↦ by
    have hle : g (1 / 12) ≤ g (1 / 4) := hmax (mem_nodeInterval_iff.mpr
      ⟨by rw [show (0 : Fin 2).castSucc = 0 from rfl, extNode_zero]; norm_num,
        by rw [extNode_succ_eq' y' (j := 0) zero_lt_one]; norm_num [y']⟩)
    rw [hg_112, hg_14] at hle; norm_num at hle
  refine ⟨w, α, 1, y', z', hw_nn, fun t _ ↦ (hw_diff t).differentiableWithinAt, hS, hw_lim0,
    hw_lim1, hα, one_pos, hy', hz'_rel, hz'_sm, by norm_num [z'], hz₁_Ioo.2,
    Fin.forall_fin_two.mpr ⟨hg_14, rfl⟩, hderiv', hnot_max, fun ⟨cy, _, huniq⟩ ↦ ?_⟩
  obtain ⟨⟨C, y⟩, ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hz0, hzn, _, heq, hderiv, hmax⟩, _⟩ :=
    trig_weighted_hermiteFejer_interpolation (ν := fun _ : Fin 1 ↦ 1) (fun _ ↦ one_pos)
      hw_nn (fun t _ ↦ (hw_diff t).differentiableWithinAt) hS hw_lim0 hw_lim1 hα
  have hcy_eq := (huniq (1, y') ⟨one_pos, hy', z', hz'_rel, hz'_sm, by norm_num [z'], hz₁_Ioo.2,
    Fin.forall_fin_two.mpr ⟨hg_14, rfl⟩, hderiv'⟩).trans
    (huniq (C, y) ⟨hC_pos, hy_os, z, hz_rel, hz_sm, hz0, hzn, heq, hderiv⟩).symm
  have hC1 : C = 1 := (congrArg Prod.fst hcy_eq).symm
  have hy1 : y = y' := (congrArg Prod.snd hcy_eq).symm
  have hle : g (1 / 12) ≤ α 0 := by
    have hmem : (1 / 12 : ℝ) ∈ nodeInterval y 0 := mem_nodeInterval_iff.mpr
      ⟨by rw [show (0 : Fin 2).castSucc = 0 from rfl, extNode_zero]; norm_num,
        by rw [extNode_succ_eq' y (j := 0) zero_lt_one, hy1]; norm_num [y']⟩
    have hm := hmax 0 hmem
    have he0 := heq 0; dsimp only at hm he0; rw [hC1, hy1] at hm he0; rw [he0] at hm; exact hm
  rw [hg_112] at hle; norm_num [α] at hle

/-- Erratum counterexample for `arXiv:2112.11029v3`, Subsection 9.4 Corollary part (b)
(`homeo-arxiv-revision-final.tex:1876`, sign index typo): for `n = 1`, `w(t) = sin(π t)`,
`ν = ![1]`, and `α = ![1, 1]`, `(C, y, z) = (2, ![1/2], ![1/4, 3/4])` has
`w(z_1) * (C * sin(π(z_1 - y_0))) = +1`, whereas `(-1)^(∑_{k=1}^1 ν_k) * α_1 = -1`. -/
theorem trigWeightedMP_sign_typo_counterexample :
    ∃ (w : ℝ → ℝ) (ν : Fin 1 → ℕ) (α : Fin 2 → ℝ) (C : ℝ) (y : Fin 1 → ℝ) (z : Fin 2 → ℝ),
      (∀ i, 0 < ν i) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      0 < C ∧ y ∈ openSimplex 1 ∧ (∀ j, z j ∈ relIntIcc (nodeInterval y j)) ∧
      (∀ j, w (z j) * (C * ∏ k : Fin 1, Real.sin (Real.pi * (z j - y k)) ^ ν k) =
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ j.1 ≤ k.1), ν k) * α j) ∧
      w (z 1) * (C * ∏ k : Fin 1, Real.sin (Real.pi * (z 1 - y k)) ^ ν k) ≠
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (1 : ℕ) ≤ k.1 + 1), ν k) * α 1 := by
  have hy : (![1 / 2] : Fin 1 → ℝ) ∈ openSimplex 1 := (mem_openSimplex_iff).mpr
    ⟨fun i ↦ by fin_cases i; norm_num, fun _ _ hij ↦ by omega⟩
  have hsin_34 : Real.sin (Real.pi * (3 / 4 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hval0 : Real.sin (Real.pi * (1 / 4 : ℝ)) *
      (2 * Real.sin (Real.pi * ((1 / 4 : ℝ) - 1 / 2))) = -1 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      show Real.pi * ((1 / 4 : ℝ) - 1 / 2) = -(Real.pi / 4) by ring, Real.sin_neg,
      Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hval1 : Real.sin (Real.pi * (3 / 4 : ℝ)) *
      (2 * Real.sin (Real.pi * ((3 / 4 : ℝ) - 1 / 2))) = 1 := by
    rw [hsin_34, show Real.pi * ((3 / 4 : ℝ) - 1 / 2) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨fun t ↦ Real.sin (Real.pi * t), ![1], ![1, 1], 2, ![1 / 2], ![1 / 4, 3 / 4],
    fun i ↦ by fin_cases i; norm_num,
    fun t ht ↦ Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [Real.pi_pos, ht.2]),
    by norm_num, hy, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> [rw [relIntIcc_nodeInterval_of_val_eq_zero hy zero_lt_one rfl];
      rw [relIntIcc_nodeInterval_of_val_eq_n hy zero_lt_one rfl]] <;> norm_num
  · fin_cases j <;> [simpa using hval0; simpa using hval1]
  · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.prod_univ_one, pow_one,
      hval1]; norm_num

end Papers.arxiv_2112_11029

