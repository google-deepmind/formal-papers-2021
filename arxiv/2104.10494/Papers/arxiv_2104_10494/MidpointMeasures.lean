module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10494.Defs
public import PaperLib.Analysis.SequenceSpace.JamesTreeSpace
public import PaperLib.Dynamics.FixedPoints.KuratowskiMeasure

import PaperLib.Analysis.BanachLocalTheory.SzlenkRenorming
import Papers.arxiv_2104_10494.MidpointConvexity
import Papers.arxiv_2104_10494.SubspaceApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Midpoint Measures, `AMUC`/`AMUC^*` Equivalence, and James Tree Corollaries

Formalization of Proposition 3.7 (Section 3.1), Lemma 3.9, Proposition 3.10, Corollary 3.11,
and Remark 5 (Section 3.2), and Proposition 3.12 (Section 3.3) of Yoël Perreau,
*On the embeddability of countably branching bundle graphs into dual spaces*
(`arXiv:2104.10494v1`).

## Main declarations

- Proposition 3.7 (`L572–586`): `hasPropertyNotStar_of_hasEquivWeakStarAMUC`,
  `hasPropertyNotStar_of_isWeakStarAMUC`.
- Lemma 3.9 (`L627–632`, proved under standard Lean axioms):
  `isAMUC_iff_kuratowskiMeasure_approxMidpoints`.
- Proposition 3.10 (`L639–663`): `isAMUC_strongDual_iff_isWeakStarAMUC`,
  `hasEquivWeakStarAMUC_of_hasEquivAMUC_strongDual`.
- Corollary 3.11 & Remark 5 (`L667–685`): `isWeakStarAMUC_jamesTreeSpace`,
  `not_hasEquivDualWeakStarAUC_jamesTreeSpace`, `hasPropertyNotStar_jamesTreeSpace`,
  `exists_separable_weakStarAMUC_not_equivDualWeakStarAUC`.
- Proposition 3.12 (`L690–694`): `exists_branch_norm_gt_one_of_isAMUC`.

## Source correspondence

* `cbbg_in_dual_spaces.tex` (`L572–695`):
  - Section 3.1 Proposition 3.7 (`L572–586`).
  - Section 3.2 Lemma 3.9 (`L627–632`), Proposition 3.10 (`L639–663`), Corollary 3.11
    (`L667–677`), and Remark 5 (`L680–685`).
  - Section 3.3 Proposition 3.12 (`L690–694`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open AsymptoticConvexity NormedSpace

section PrivateHelpers

private lemma max_norm_ge_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u w : E) :
    ‖u‖ ≤ max ‖u + w‖ ‖u - w‖ := by
  have h2 : (2 : ℝ) * ‖u‖ ≤ ‖u + w‖ + ‖u - w‖ := by
    have hsum : (2 : ℝ) • u = (u + w) + (u - w) := by rw [two_smul]; abel
    have hnorm : ‖(2 : ℝ) • u‖ = 2 * ‖u‖ := by rw [norm_smul, Real.norm_ofNat]
    linarith [hnorm ▸ hsum ▸ norm_add_le (u + w) (u - w)]
  linarith [le_max_left ‖u + w‖ ‖u - w‖, le_max_right ‖u + w‖ ‖u - w‖]

private lemma max_norm_ge_of_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) {t : ℝ} (hy : 1 ≤ ‖y‖) :
    max ‖x + t • (‖y‖⁻¹ • y)‖ ‖x - t • (‖y‖⁻¹ • y)‖ ≤ max ‖x + t • y‖ ‖x - t • y‖ := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  set lam : ℝ := ‖y‖⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr hy_pos
  have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ hy
  have hconv_pos : x + t • (lam • y) = (1 - lam) • x + lam • (x + t • y) := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, smul_smul,
      mul_comm]
  have hconv_neg : x - t • (lam • y) = (1 - lam) • x + lam • (x - t • y) := by
    rw [smul_sub, ← add_sub_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, smul_smul,
      mul_comm]
  have hpos : ‖x + t • (lam • y)‖ ≤ (1 - lam) + lam * max ‖x + t • y‖ ‖x - t • y‖ := by
    rw [hconv_pos]
    calc ‖(1 - lam) • x + lam • (x + t • y)‖
        ≤ ‖(1 - lam) • x‖ + ‖lam • (x + t • y)‖ := norm_add_le _ _
      _ = (1 - lam) + lam * ‖x + t • y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hlam_pos.le, hx, mul_one]
      _ ≤ (1 - lam) + lam * max ‖x + t • y‖ ‖x - t • y‖ := by
          gcongr; exact le_max_left _ _
  have hneg : ‖x - t • (lam • y)‖ ≤ (1 - lam) + lam * max ‖x + t • y‖ ‖x - t • y‖ := by
    rw [hconv_neg]
    calc ‖(1 - lam) • x + lam • (x - t • y)‖
        ≤ ‖(1 - lam) • x‖ + ‖lam • (x - t • y)‖ := norm_add_le _ _
      _ = (1 - lam) + lam * ‖x - t • y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hlam_pos.le, hx, mul_one]
      _ ≤ (1 - lam) + lam * max ‖x + t • y‖ ‖x - t • y‖ := by
          gcongr; exact le_max_right _ _
  have hmax_le : max ‖x + t • (lam • y)‖ ‖x - t • (lam • y)‖ ≤
      (1 - lam) + lam * max ‖x + t • y‖ ‖x - t • y‖ := max_le hpos hneg
  have hge1 : 1 ≤ max ‖x + t • y‖ ‖x - t • y‖ := by simpa [hx] using max_norm_ge_self x (t • y)
  nlinarith

private lemma max_norm_ge_of_ge_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) {Z : Submodule ℝ E} {t δ : ℝ} (ht : 0 < t)
    (hZ : ∀ z : Z, ‖(z : E)‖ = 1 → 1 + δ ≤ max ‖x + t • (z : E)‖ ‖x - t • (z : E)‖)
    {w : E} (hwZ : w ∈ Z) (htw : t ≤ ‖w‖) :
    1 + δ ≤ max ‖x + w‖ ‖x - w‖ := by
  have hw_pos : 0 < ‖w‖ := ht.trans_le htw
  let u : Z := ⟨‖w‖⁻¹ • w, Z.smul_mem _ hwZ⟩
  have hu_norm : ‖(u : E)‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hbound : 1 + δ ≤ max ‖x + t • (u : E)‖ ‖x - t • (u : E)‖ := hZ u hu_norm
  let y : E := t⁻¹ • w
  have hy_norm : 1 ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]
    exact (one_le_div ht).mpr htw
  have hy_unit : ‖y‖⁻¹ • y = (u : E) := by
    change (‖t⁻¹ • w‖⁻¹) • (t⁻¹ • w) = ‖w‖⁻¹ • w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_inv, inv_inv, smul_smul]
    congr 1
    field_simp [ht.ne', hw_pos.ne']
  have hty : t • y = w := by dsimp [y]; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hconv := max_norm_ge_of_unit_le hx (t := t) hy_norm
  rw [hy_unit, hty] at hconv
  exact hbound.trans hconv

private lemma exists_unit_eval_ge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {xStar : StrongDual ℝ X} (hx : ‖xStar‖ = 1) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ u : X, ‖u‖ = 1 ∧ 1 - η ≤ |xStar u| := by
  have hex : ∃ x : X, ‖x‖ ≤ 1 ∧ 1 - η < |xStar x| := by
    by_contra hall; push Not at hall
    have hle : ‖xStar‖ ≤ 1 - η :=
      ContinuousLinearMap.opNorm_le_bound xStar (by linarith) fun x ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
              inv_mul_cancel₀ hxpos.ne']
          have h1 := hall (‖x‖⁻¹ • x) hunit
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos)] at h1
          rw [Real.norm_eq_abs, mul_comm]
          exact (inv_mul_le_iff₀ hxpos).mp h1
    linarith
  obtain ⟨x, hx_le, hx_gt⟩ := hex
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero, abs_zero] at hx_gt; linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
    refine le_of_mul_le_mul_left ?_ hx_pos
    rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
    nlinarith

private def buildSeq {α : Type*} (step : ∀ k : ℕ, (Fin k → α) → α) : ℕ → α
  | k => step k (fun j ↦ buildSeq step j.1)
termination_by k => k
decreasing_by exact j.2

private lemma buildSeq_eq {α : Type*} (step : ∀ k : ℕ, (Fin k → α) → α) (k : ℕ) :
    buildSeq step k = step k (fun j ↦ buildSeq step j.1) := by
  rw [buildSeq]

private lemma exists_pow_ge_of_pos {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ N : ℕ, M ≤ (1 + δ) ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
  refine ⟨N, ?_⟩
  have h1 : M < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have h2 : 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := one_add_mul_le_pow (by linarith) N
  linarith

private lemma exists_branch_norm_ge_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {y : CountableTreeSeq n → E}
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) {z₀ : E} (hz₀ : ‖z₀‖ = 1)
    (hstep : ∀ (t : CountableTreeSeq n) (ht : t.1.length < n) (u : E),
      1 ≤ ‖u‖ → ‖u‖ ≤ M →
        ∃ m : ℕ, ‖u‖ * (1 + δ) <
          max ‖u + y (childTreeSeq t m ht)‖ ‖u - y (childTreeSeq t m ht)‖) :
    ∀ k, k ≤ n →
      ∃ (s : CountableTreeSeq n) (_hs : s.1.length = k) (sign : Fin k → ℝ),
        (∀ i : Fin k, |sign i| = 1) ∧
          min M ((1 + δ) ^ k) ≤
            ‖z₀ + ∑ i : Fin k, sign i • y (truncTreeSeq s (i.1 + 1))‖ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rootTreeSeq n, by simp, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp [hz₀, hM]
  | succ k ih =>
    intro hk1
    obtain ⟨s, hs, sign, hsign, hnorm⟩ := ih (Nat.le_of_succ_le hk1)
    set u : E := z₀ + ∑ i : Fin k, sign i • y (truncTreeSeq s (i.1 + 1))
    have ht : s.1.length < n := by omega
    have hstep_choice : ∃ (m : ℕ) (ε_new : ℝ), |ε_new| = 1 ∧
        min M ((1 + δ) ^ (k + 1)) ≤ ‖u + ε_new • y (childTreeSeq s m ht)‖ := by
      by_cases huM : M ≤ ‖u‖
      · have hmax := max_norm_ge_self u (y (childTreeSeq s 0 ht))
        rcases le_total ‖u + y (childTreeSeq s 0 ht)‖ ‖u - y (childTreeSeq s 0 ht)‖ with hle | hle
        · rw [max_eq_right hle] at hmax
          refine ⟨0, -1, by norm_num, ?_⟩
          have heq : u + (-1 : ℝ) • y (childTreeSeq s 0 ht) = u - y (childTreeSeq s 0 ht) := by
            rw [neg_one_smul, sub_eq_add_neg]
          rw [heq]
          exact (min_le_left _ _).trans (huM.trans hmax)
        · rw [max_eq_left hle] at hmax
          refine ⟨0, 1, by norm_num, ?_⟩
          rw [one_smul]
          exact (min_le_left _ _).trans (huM.trans hmax)
      · push Not at huM
        have hpow_ge_one : (1 : ℝ) ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
        have hu_ge_one : 1 ≤ ‖u‖ := (le_min hM hpow_ge_one).trans hnorm
        have hpow_le_u : (1 + δ) ^ k ≤ ‖u‖ := by
          rcases le_total M ((1 + δ) ^ k) with hle | hle
          · rw [min_eq_left hle] at hnorm; linarith
          · rwa [min_eq_right hle] at hnorm
        obtain ⟨m, hm⟩ := hstep s ht u hu_ge_one huM.le
        have hpow_lt : (1 + δ) ^ (k + 1) <
            max ‖u + y (childTreeSeq s m ht)‖ ‖u - y (childTreeSeq s m ht)‖ := by
          calc (1 + δ) ^ (k + 1) = (1 + δ) ^ k * (1 + δ) := pow_succ _ _
            _ ≤ ‖u‖ * (1 + δ) := mul_le_mul_of_nonneg_right hpow_le_u (by linarith)
            _ < max ‖u + y (childTreeSeq s m ht)‖ ‖u - y (childTreeSeq s m ht)‖ := hm
        rcases le_total ‖u + y (childTreeSeq s m ht)‖ ‖u - y (childTreeSeq s m ht)‖ with hle | hle
        · rw [max_eq_right hle] at hpow_lt
          refine ⟨m, -1, by norm_num, ?_⟩
          have heq : u + (-1 : ℝ) • y (childTreeSeq s m ht) = u - y (childTreeSeq s m ht) := by
            rw [neg_one_smul, sub_eq_add_neg]
          rw [heq]
          exact (min_le_right _ _).trans hpow_lt.le
        · rw [max_eq_left hle] at hpow_lt
          refine ⟨m, 1, by norm_num, ?_⟩
          rw [one_smul]
          exact (min_le_right _ _).trans hpow_lt.le
    obtain ⟨m, ε_new, hε_new, hbound⟩ := hstep_choice
    let s' : CountableTreeSeq n := childTreeSeq s m ht
    have hs' : s'.1.length = k + 1 := by
      simp [s', val_childTreeSeq, hs]
    let sign' : Fin (k + 1) → ℝ := Fin.snoc sign ε_new
    refine ⟨s', hs', sign', ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [sign', hε_new]
      · simp [sign', hsign j]
    · have hsum : z₀ + ∑ i : Fin (k + 1), sign' i • y (truncTreeSeq s' (i.1 + 1)) =
          u + ε_new • y s' := by
        rw [Fin.sum_univ_castSucc, ← add_assoc]
        congr 1
        · dsimp only [u]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsign_eq : sign' i.castSucc = sign i := Fin.snoc_castSucc _ _ i
          have htrunc : truncTreeSeq s' (i.1 + 1) = truncTreeSeq s (i.1 + 1) := by
            apply Subtype.ext
            simp only [s', val_truncTreeSeq, val_childTreeSeq]
            exact List.take_append_of_le_length (by omega)
          rw [hsign_eq, Fin.val_castSucc, htrunc]
        · have hlast_sign : sign' (Fin.last k) = ε_new := Fin.snoc_last _ _
          have hlast_trunc : truncTreeSeq s' ((Fin.last k).1 + 1) = s' :=
            truncTreeSeq_of_length_le s' (by rw [hs']; rfl)
          rw [hlast_sign, hlast_trunc]
      rw [hsum]
      exact hbound

private lemma mem_approxMidpoints_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x z : E} (hx : ‖x‖ = 1) {δ : ℝ} :
    z ∈ approxMidpoints x (-x) δ ↔ max ‖x + z‖ ‖x - z‖ ≤ 1 + δ := by
  rw [mem_approxMidpoints_iff]
  have hdist_x_neg : dist x (-x) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat, hx, mul_one]
  have hdist_x : dist x z = ‖x - z‖ := dist_eq_norm x z
  have hdist_neg : dist (-x) z = ‖x + z‖ := by
    rw [dist_eq_norm]
    have hrew : -x - z = -(x + z) := by abel
    rw [hrew, norm_neg]
  rw [hdist_x_neg, hdist_x, hdist_neg, max_comm]
  ring_nf

private lemma norm_le_of_mem_approxMidpoints_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x z : E} (hx : ‖x‖ = 1) {δ : ℝ}
    (hz : z ∈ approxMidpoints x (-x) δ) :
    ‖z‖ ≤ 1 + δ := by
  rw [mem_approxMidpoints_neg_iff hx] at hz
  have h2z : (2 : ℝ) * ‖z‖ ≤ ‖x + z‖ + ‖x - z‖ := by
    have hsum : (2 : ℝ) • z = (x + z) - (x - z) := by rw [two_smul]; abel
    have hnorm : ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := by rw [norm_smul, Real.norm_ofNat]
    linarith [hnorm ▸ hsum ▸ norm_sub_le (x + z) (x - z)]
  linarith [le_max_left ‖x + z‖ ‖x - z‖, le_max_right ‖x + z‖ ‖x - z‖]

private lemma isBounded_approxMidpoints_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) (δ : ℝ) :
    Bornology.IsBounded (approxMidpoints x (-x) δ) := by
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1 + δ)).subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_approxMidpoints_neg hx hz

private lemma le_kuratowskiMeasure_of_separated_seq
    {M : Type*} [PseudoMetricSpace M] {A : Set M} (hA : Bornology.IsBounded A)
    {seq : ℕ → M} (hmem : ∀ k : ℕ, seq k ∈ A) {c : ℝ}
    (hsep : ∀ j k : ℕ, j ≠ k → c ≤ dist (seq j) (seq k)) :
    c ≤ Dynamics.kuratowskiMeasure A := by
  by_contra hlt
  push Not at hlt
  have hη : 0 < (c - Dynamics.kuratowskiMeasure A) / 2 := by linarith
  obtain ⟨d, hcov, hd_lt⟩ := Dynamics.exists_isFiniteDiamCover_lt hA hη
  have hd_lt_c : d < c := by linarith
  rw [Dynamics.isFiniteDiamCover_iff] at hcov
  obtain ⟨_, F, hsub, hF⟩ := hcov
  have hchoose (k : ℕ) : ∃ U : {U : Set M // U ∈ F}, seq k ∈ U.1 := by
    have hk : seq k ∈ ⋃ U ∈ F, U := hsub (hmem k)
    rcases Set.mem_iUnion₂.mp hk with ⟨U, hUF, hkU⟩
    exact ⟨⟨U, hUF⟩, hkU⟩
  let g : ℕ → {U : Set M // U ∈ F} := fun k ↦ (hchoose k).choose
  have hg_mem (k : ℕ) : seq k ∈ (g k).1 := (hchoose k).choose_spec
  obtain ⟨j, k, hjk, hge⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hU_bdd : Bornology.IsBounded (g j).1 := (hF (g j).1 (g j).2).1
  have hU_diam : Metric.diam (g j).1 ≤ d := (hF (g j).1 (g j).2).2
  have hk_in : seq k ∈ (g j).1 := hge ▸ hg_mem k
  have hdist_le : dist (seq j) (seq k) ≤ Metric.diam (g j).1 :=
    Metric.dist_le_diam_of_mem hU_bdd (hg_mem j) hk_in
  have hdist_ge : c ≤ dist (seq j) (seq k) := hsep j k hjk
  linarith

end PrivateHelpers

section Proposition39

private lemma eventually_max_norm_gt_of_equivWeakStarAMUC
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : StrongDual ℝ X ≃L[ℝ] Y)
    (he : ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖e xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces ℝ X,
        ∀ zStar : Z, ‖e (zStar : StrongDual ℝ X)‖ = 1 →
          1 + δ ≤ max ‖e (xStar + t • (zStar : StrongDual ℝ X))‖
            ‖e (xStar - t • (zStar : StrongDual ℝ X))‖)
    {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖e xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, t ≤ ‖e (seq k)‖) →
        ∀ᶠ k in atTop, 1 + δ < max ‖e xStar + e (seq k)‖ ‖e xStar - e (seq k)‖ := by
  obtain ⟨δ₀, hδ₀, hamuc⟩ := he (t / 2) (half_pos ht)
  let A : ℝ := max ‖e.toContinuousLinearMap‖ 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_ge : ∀ z : StrongDual ℝ X, ‖e z‖ ≤ A * ‖z‖ := fun z ↦
    (e.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  refine ⟨δ₀ / 2, half_pos hδ₀, fun xStar hxStar seq hnull hnorm ↦ ?_⟩
  obtain ⟨Z, hZ, hz⟩ := hamuc xStar hxStar
  have hμ_pos : 0 < min (t / 2) (δ₀ / 2) / A :=
    div_pos (lt_min (half_pos ht) (half_pos hδ₀)) hA_pos
  refine (weakStarNull_eventually_close_subspace hnull hZ hμ_pos).mono fun k ⟨z, hzZ, hdist⟩ ↦ ?_
  have he_dist : ‖e (seq k) - e z‖ < min (t / 2) (δ₀ / 2) := by
    rw [← map_sub]
    calc ‖e (seq k - z)‖ ≤ A * ‖seq k - z‖ := hA_ge _
      _ < A * (min (t / 2) (δ₀ / 2) / A) := mul_lt_mul_of_pos_left hdist hA_pos
      _ = min (t / 2) (δ₀ / 2) := mul_div_cancel₀ _ hA_pos.ne'
  have hdist1 : ‖e (seq k) - e z‖ < t / 2 := lt_of_lt_of_le he_dist (min_le_left _ _)
  have hdist2 : ‖e (seq k) - e z‖ < δ₀ / 2 := lt_of_lt_of_le he_dist (min_le_right _ _)
  have hz_ge : t / 2 ≤ ‖e z‖ := by
    have htri := norm_sub_norm_le (e (seq k)) (e z)
    linarith [hnorm k]
  let ZY : Submodule ℝ Y := Z.map e.toLinearMap
  have hZY : ∀ u : ZY, ‖(u : Y)‖ = 1 →
      1 + δ₀ ≤ max ‖e xStar + (t / 2) • (u : Y)‖ ‖e xStar - (t / 2) • (u : Y)‖ := by
    intro u hu
    obtain ⟨w, hwZ, hwu⟩ := Submodule.mem_map.mp u.2
    have h1 := hz ⟨w, hwZ⟩ (by change ‖e w‖ = 1; rw [show e w = (u : Y) from hwu]; exact hu)
    simpa [map_add, map_sub, map_smul, show e w = (u : Y) from hwu] using h1
  have hge : 1 + δ₀ ≤ max ‖e xStar + e z‖ ‖e xStar - e z‖ :=
    max_norm_ge_of_ge_t hxStar (half_pos ht) hZY (Submodule.mem_map_of_mem hzZ) hz_ge
  have htri_pos : ‖e xStar + e z‖ - ‖e xStar + e (seq k)‖ ≤ ‖e (seq k) - e z‖ := by
    have hrew : (e xStar + e z) - (e xStar + e (seq k)) = -(e (seq k) - e z) := by abel
    have := norm_sub_norm_le (e xStar + e z) (e xStar + e (seq k))
    rwa [hrew, norm_neg] at this
  have htri_neg : ‖e xStar - e z‖ - ‖e xStar - e (seq k)‖ ≤ ‖e (seq k) - e z‖ := by
    have hrew : (e xStar - e z) - (e xStar - e (seq k)) = e (seq k) - e z := by abel
    have := norm_sub_norm_le (e xStar - e z) (e xStar - e (seq k))
    rwa [hrew] at this
  rcases le_total ‖e xStar + e z‖ ‖e xStar - e z‖ with hle | hle
  · rw [max_eq_right hle] at hge
    linarith [le_max_right ‖e xStar + e (seq k)‖ ‖e xStar - e (seq k)‖]
  · rw [max_eq_left hle] at hge
    linarith [le_max_left ‖e xStar + e (seq k)‖ ‖e xStar - e (seq k)‖]

/-- **Proposition 3.7 (equivalent-norm form)**: if `StrongDual ℝ X` admits an equivalent norm that
is `AMUC^*` with respect to the weak$^*$ topology from `X`, then `X` has property `¬(*)`. -/
theorem hasPropertyNotStar_of_hasEquivWeakStarAMUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasEquivWeakStarAMUC X) :
    HasPropertyNotStar X := by
  rw [hasEquivWeakStarAMUC_iff] at h
  obtain ⟨Y, _, _, _, e, he⟩ := h
  rw [hasPropertyNotStar_iff]
  intro ε hε
  let A : ℝ := max ‖e.toContinuousLinearMap‖ 1
  let B : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hA_ge : ∀ z : StrongDual ℝ X, ‖e z‖ ≤ A * ‖z‖ := fun z ↦
    (e.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  have hB_ge : ∀ z : StrongDual ℝ X, ‖z‖ ≤ B * ‖e z‖ := fun z ↦ by
    have h1 := e.symm.toContinuousLinearMap.le_opNorm (e z)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let M : ℝ := 2 * A + 2
  have hM_ge_one : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  let t : ℝ := ε / (B * M)
  have ht_pos : 0 < t := div_pos hε (mul_pos hB_pos hM_pos)
  obtain ⟨δ, hδ, hev⟩ := eventually_max_norm_gt_of_equivWeakStarAMUC e he ht_pos
  obtain ⟨N₀, hN₀⟩ := exists_pow_ge_of_pos hδ M
  refine ⟨max N₀ 1, le_max_right _ _, fun n hn xStar hnull hroot hsep ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  let s₁ : CountableTreeSeq n := childTreeSeq (rootTreeSeq n) 0 (by simp; omega)
  have hs₁_ne : s₁ ≠ rootTreeSeq n := childTreeSeq_ne_root _ _ _
  have hs₁_norm_pos : 0 < ‖e (xStar s₁)‖ := by
    have h1 : ε ≤ B * ‖e (xStar s₁)‖ := (hsep s₁ hs₁_ne).trans (hB_ge (xStar s₁))
    nlinarith
  let z₀ : Y := ‖e (xStar s₁)‖⁻¹ • e (xStar s₁)
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁_norm_pos.le),
      inv_mul_cancel₀ hs₁_norm_pos.ne']
  have hstep : ∀ (tNode : CountableTreeSeq n) (ht : tNode.1.length < n) (u : Y),
      1 ≤ ‖u‖ → ‖u‖ ≤ M →
        ∃ m : ℕ, ‖u‖ * (1 + δ) <
          max ‖u + e (xStar (childTreeSeq tNode m ht))‖
            ‖u - e (xStar (childTreeSeq tNode m ht))‖ := by
    intro tNode ht u hu1 huM
    have hu_pos : 0 < ‖u‖ := zero_lt_one.trans_le hu1
    let uStar : StrongDual ℝ X := e.symm (‖u‖⁻¹ • u)
    have huStar_norm : ‖e uStar‖ = 1 := by
      dsimp only [uStar]
      rw [e.apply_symm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    let seq : ℕ → StrongDual ℝ X := fun m ↦ ‖u‖⁻¹ • xStar (childTreeSeq tNode m ht)
    have hseq_null : ∀ w : X, Tendsto (fun m ↦ seq m w) atTop (𝓝 0) := fun w ↦ by
      have h1 := (isWeakStarNullTree_iff.mp hnull tNode ht w).const_mul ‖u‖⁻¹
      simpa [seq, mul_zero] using h1
    have hseq_ge : ∀ m : ℕ, t ≤ ‖e (seq m)‖ := fun m ↦ by
      have hm_ne : childTreeSeq tNode m ht ≠ rootTreeSeq n := childTreeSeq_ne_root _ _ _
      have h1 : ε ≤ B * ‖e (xStar (childTreeSeq tNode m ht))‖ :=
        (hsep _ hm_ne).trans (hB_ge _)
      have h2 : ‖e (seq m)‖ = ‖u‖⁻¹ * ‖e (xStar (childTreeSeq tNode m ht))‖ := by
        dsimp only [seq]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
      rw [h2]
      have h3 : ε / B ≤ ‖e (xStar (childTreeSeq tNode m ht))‖ := (div_le_iff₀' hB_pos).mpr h1
      have h4 : M⁻¹ ≤ ‖u‖⁻¹ := inv_anti₀ hu_pos huM
      calc t = M⁻¹ * (ε / B) := by dsimp [t]; field_simp [hB_pos.ne', hM_pos.ne']
        _ ≤ ‖u‖⁻¹ * ‖e (xStar (childTreeSeq tNode m ht))‖ :=
            mul_le_mul h4 h3 (div_nonneg hε.le hB_pos.le) (inv_nonneg.mpr hu_pos.le)
    obtain ⟨m, hm⟩ := (hev uStar huStar_norm seq hseq_null hseq_ge).exists
    refine ⟨m, ?_⟩
    have hscale_pos : ‖e uStar + e (seq m)‖ =
        ‖u‖⁻¹ * ‖u + e (xStar (childTreeSeq tNode m ht))‖ := by
      dsimp only [uStar, seq]
      rw [e.apply_symm_apply, map_smul, ← smul_add, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    have hscale_neg : ‖e uStar - e (seq m)‖ =
        ‖u‖⁻¹ * ‖u - e (xStar (childTreeSeq tNode m ht))‖ := by
      dsimp only [uStar, seq]
      rw [e.apply_symm_apply, map_smul, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    rw [hscale_pos, hscale_neg, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hu_pos.le)] at hm
    have := mul_lt_mul_of_pos_left hm hu_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at this
  obtain ⟨s, hs, sign, hsign, hge⟩ :=
    exists_branch_norm_ge_min (y := fun s ↦ e (xStar s)) hM_ge_one hδ hz₀_norm hstep n (le_refl n)
  have hM_le_pow : M ≤ (1 + δ) ^ n :=
    hN₀.trans (pow_le_pow_right₀ (by linarith) hnN₀)
  rw [min_eq_left hM_le_pow] at hge
  refine ⟨s, hs, sign, hsign, ?_⟩
  let sumVec : StrongDual ℝ X :=
    ∑ i : Fin n, sign i • xStar (truncTreeSeq s (i.1 + 1))
  have he_sum : e sumVec =
      ∑ i : Fin n, sign i • e (xStar (truncTreeSeq s (i.1 + 1))) := by
    dsimp only [sumVec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul e _ _
  have hroot_le : ‖e (xStar (rootTreeSeq n))‖ ≤ A := by
    calc ‖e (xStar (rootTreeSeq n))‖ ≤ A * ‖xStar (rootTreeSeq n)‖ := hA_ge _
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hroot hA_pos.le
      _ = A := mul_one A
  have hdiff_le : ‖z₀ - e (xStar (rootTreeSeq n))‖ ≤ 1 + A := by
    calc ‖z₀ - e (xStar (rootTreeSeq n))‖
        ≤ ‖z₀‖ + ‖e (xStar (rootTreeSeq n))‖ := norm_sub_le _ _
      _ ≤ 1 + A := by linarith
  have htri : ‖z₀ + e sumVec‖ - ‖e (xStar (rootTreeSeq n)) + e sumVec‖ ≤
      ‖z₀ - e (xStar (rootTreeSeq n))‖ := by
    have hrew : (z₀ + e sumVec) - (e (xStar (rootTreeSeq n)) + e sumVec) =
        z₀ - e (xStar (rootTreeSeq n)) := by abel
    have := norm_sub_norm_le (z₀ + e sumVec) (e (xStar (rootTreeSeq n)) + e sumVec)
    rwa [hrew] at this
  have hgt_A : A < ‖e (xStar (rootTreeSeq n) + sumVec)‖ := by
    rw [map_add]
    have hge' : M ≤ ‖z₀ + e sumVec‖ := by simpa only [he_sum] using hge
    dsimp only [M] at hge'
    linarith
  have hle_A_mul := hA_ge (xStar (rootTreeSeq n) + sumVec)
  have hlt_mul : A * 1 < A * ‖xStar (rootTreeSeq n) + sumVec‖ := by linarith
  exact lt_of_mul_lt_mul_left hlt_mul hA_pos.le

/-- **Proposition 3.7** (`L572–586`): if `StrongDual ℝ X` is `AMUC^*`, then `X`
has property `¬(*)`. -/
theorem hasPropertyNotStar_of_isWeakStarAMUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsWeakStarAMUC ℝ X) :
    HasPropertyNotStar X := by
  refine hasPropertyNotStar_of_hasEquivWeakStarAMUC ?_
  rw [hasEquivWeakStarAMUC_iff]
  refine ⟨StrongDual ℝ X, inferInstance, inferInstance, inferInstance,
    ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X), ?_⟩
  simpa [isWeakStarAMUC_iff] using h

end Proposition39

section Lemma311

/-- **Lemma 3.9** (Dilworth--Kutzarova--Randrianarivony--Revalski--Zhivkov, Theorem 2.1,
`L627–632`, proved under standard Lean axioms): a real normed space `X` is `AMUC` if and only if
the Kuratowski measure of non-compactness `α(Mid(x, -x, δ))` tends to `0` as `δ → 0` uniformly on
the unit sphere `S_X`. -/
theorem isAMUC_iff_kuratowskiMeasure_approxMidpoints
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsAMUC ℝ X ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
        Dynamics.kuratowskiMeasure (approxMidpoints x (-x) δ) ≤ ε := by
  constructor
  · intro hamuc ε hε
    let t : ℝ := ε / 4
    have ht : 0 < t := by dsimp [t]; linarith
    obtain ⟨δ₀, hδ₀, hmod⟩ := isAMUC_iff.mp hamuc t ht
    let δ : ℝ := δ₀ / 2
    have hδ : 0 < δ := half_pos hδ₀
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨Y, hY, hY_bound⟩ := hmod x hx
    let μ : ℝ := min (δ₀ / 4) (ε / 8)
    have hμ : 0 < μ := lt_min (by linarith) (by linarith)
    obtain ⟨d, f, η, hη, happrox⟩ := exists_weak_approx_of_mem_cofSubspaces hY hμ
    let T : X →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi f
    have hA_bdd : Bornology.IsBounded (approxMidpoints x (-x) δ) :=
      isBounded_approxMidpoints_neg hx δ
    have hTA_bdd : Bornology.IsBounded (T '' approxMidpoints x (-x) δ) :=
      T.lipschitzWith.isBounded_image hA_bdd
    have hTA_tb : TotallyBounded (T '' approxMidpoints x (-x) δ) :=
      hTA_bdd.isCompact_closure.totallyBounded.subset subset_closure
    obtain ⟨C, hC_fin, hC_cov⟩ := Metric.totallyBounded_iff.mp hTA_tb (η / 2) (half_pos hη)
    let U : (Fin d → ℝ) → Set X :=
      fun c ↦ approxMidpoints x (-x) δ ∩ T ⁻¹' Metric.ball c (η / 2)
    refine Dynamics.kuratowskiMeasure_le_of_isFiniteDiamCover ?_
    rw [Dynamics.isFiniteDiamCover_iff]
    refine ⟨hε.le, hC_fin.toFinset.image U, ?_, ?_⟩
    · intro z hz
      have hTz : T z ∈ ⋃ c ∈ C, Metric.ball c (η / 2) := hC_cov ⟨z, hz, rfl⟩
      rcases Set.mem_iUnion₂.mp hTz with ⟨c, hcC, hTzc⟩
      refine Set.mem_iUnion₂.mpr ⟨U c, Finset.mem_image.mpr ⟨c, hC_fin.mem_toFinset.mpr hcC, rfl⟩,
        ⟨hz, hTzc⟩⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, _, rfl⟩
      refine ⟨hA_bdd.subset Set.inter_subset_left, ?_⟩
      refine Metric.diam_le_of_forall_dist_le hε.le fun z hz w hw ↦ ?_
      have hTz : dist (T z) c < η / 2 := hz.2
      have hTw : dist (T w) c < η / 2 := hw.2
      have hTzw : dist (T z) (T w) < η := by
        calc dist (T z) (T w) ≤ dist (T z) c + dist c (T w) := dist_triangle _ _ _
          _ = dist (T z) c + dist (T w) c := by rw [dist_comm c (T w)]
          _ < η / 2 + η / 2 := add_lt_add hTz hTw
          _ = η := add_halves η
      let v : X := (2⁻¹ : ℝ) • (z - w)
      have hfv : ∀ i : Fin d, |f i v| < η := fun i ↦ by
        have h1 : |f i (z - w)| ≤ dist (T z) (T w) := by
          rw [dist_eq_norm, ← map_sub]
          simpa [T, Real.norm_eq_abs] using norm_le_pi_norm (T (z - w)) i
        have h2 : |f i v| = (2⁻¹ : ℝ) * |f i (z - w)| := by
          dsimp only [v]
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        rw [h2]
        linarith
      obtain ⟨y, hyY, hvy⟩ := happrox v hfv
      have hz_mid := (mem_approxMidpoints_neg_iff hx).mp hz.1
      have hw_mid := (mem_approxMidpoints_neg_iff hx).mp hw.1
      have hxv_pos : ‖x + v‖ ≤ 1 + δ := by
        have hrew : x + v = (2⁻¹ : ℝ) • (x + z) + (2⁻¹ : ℝ) • (x - w) := by
          dsimp only [v]
          rw [smul_add, smul_sub, smul_sub]
          module
        rw [hrew]
        calc ‖(2⁻¹ : ℝ) • (x + z) + (2⁻¹ : ℝ) • (x - w)‖
            ≤ ‖(2⁻¹ : ℝ) • (x + z)‖ + ‖(2⁻¹ : ℝ) • (x - w)‖ := norm_add_le _ _
          _ = (2⁻¹ : ℝ) * ‖x + z‖ + (2⁻¹ : ℝ) * ‖x - w‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (2⁻¹ : ℝ) * (1 + δ) + (2⁻¹ : ℝ) * (1 + δ) := by
              linarith [le_max_left ‖x + z‖ ‖x - z‖, le_max_right ‖x + w‖ ‖x - w‖]
          _ = 1 + δ := by ring
      have hxv_neg : ‖x - v‖ ≤ 1 + δ := by
        have hrew : x - v = (2⁻¹ : ℝ) • (x - z) + (2⁻¹ : ℝ) • (x + w) := by
          dsimp only [v]
          rw [smul_sub, smul_sub, smul_add]
          module
        rw [hrew]
        calc ‖(2⁻¹ : ℝ) • (x - z) + (2⁻¹ : ℝ) • (x + w)‖
            ≤ ‖(2⁻¹ : ℝ) • (x - z)‖ + ‖(2⁻¹ : ℝ) • (x + w)‖ := norm_add_le _ _
          _ = (2⁻¹ : ℝ) * ‖x - z‖ + (2⁻¹ : ℝ) * ‖x + w‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (2⁻¹ : ℝ) * (1 + δ) + (2⁻¹ : ℝ) * (1 + δ) := by
              linarith [le_max_right ‖x + z‖ ‖x - z‖, le_max_left ‖x + w‖ ‖x - w‖]
          _ = 1 + δ := by ring
      have hvy_δ : ‖v - y‖ < δ₀ / 4 := lt_of_lt_of_le hvy (min_le_left _ _)
      have hvy_ε : ‖v - y‖ < ε / 8 := lt_of_lt_of_le hvy (min_le_right _ _)
      have hxy_pos : ‖x + y‖ < 1 + δ₀ := by
        have hrew : x + y = (x + v) - (v - y) := by abel
        calc ‖x + y‖ = ‖(x + v) - (v - y)‖ := congrArg norm hrew
          _ ≤ ‖x + v‖ + ‖v - y‖ := norm_sub_le _ _
          _ < (1 + δ) + δ₀ / 4 := by linarith
          _ < 1 + δ₀ := by dsimp [δ]; linarith
      have hxy_neg : ‖x - y‖ < 1 + δ₀ := by
        have hrew : x - y = (x - v) + (v - y) := by abel
        calc ‖x - y‖ = ‖(x - v) + (v - y)‖ := congrArg norm hrew
          _ ≤ ‖x - v‖ + ‖v - y‖ := norm_add_le _ _
          _ < (1 + δ) + δ₀ / 4 := by linarith
          _ < 1 + δ₀ := by dsimp [δ]; linarith
      have hy_lt_t : ‖y‖ < t := by
        by_contra hge_t
        push Not at hge_t
        have h1 := max_norm_ge_of_ge_t hx ht (fun u hu ↦ by simpa using hY_bound u hu) hyY hge_t
        have h2 : max ‖x + y‖ ‖x - y‖ < 1 + δ₀ := max_lt hxy_pos hxy_neg
        linarith
      have hv_lt : ‖v‖ < 3 * ε / 8 := by
        have hrew : v = y + (v - y) := by abel
        calc ‖v‖ = ‖y + (v - y)‖ := congrArg norm hrew
          _ ≤ ‖y‖ + ‖v - y‖ := norm_add_le _ _
          _ < t + ε / 8 := add_lt_add hy_lt_t hvy_ε
          _ = 3 * ε / 8 := by dsimp [t]; ring
      have hdist_zw : dist z w = 2 * ‖v‖ := by
        rw [dist_eq_norm]
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring
      linarith
  · intro hkur
    by_contra hnot
    rw [isAMUC_iff] at hnot
    push Not at hnot
    obtain ⟨t, ht, hfail⟩ := hnot
    obtain ⟨δ, hδ, hkur_δ⟩ := hkur (t / 2) (half_pos ht)
    obtain ⟨x, hx, hsub⟩ := hfail δ hδ
    have hstep : ∀ (k : ℕ) (prev : Fin k → X × StrongDual ℝ X),
        ∃ p : X × StrongDual ℝ X,
          ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1 ∧
          (∀ j : Fin k, (prev j).2 p.1 = 0) ∧
          t • p.1 ∈ approxMidpoints x (-x) δ := by
      intro k prev
      let Y : Submodule ℝ X := kerInterSubspace ℝ X (fun j : Fin k ↦ (prev j).2)
      obtain ⟨y, hy_norm, hy_lt⟩ := hsub Y (kerInterSubspace_mem_cofSubspaces ℝ X _)
      have hy_ne : ‖(y : X)‖ ≠ 0 := by rw [hy_norm]; exact one_ne_zero
      obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ (y : X) hy_ne
      refine ⟨((y : X), g), hy_norm, hg_norm, by simpa [hy_norm] using hg_val, ?_, ?_⟩
      · intro j
        exact (mem_kerInterSubspace_iff ℝ X _ (y : X)).mp y.2 j
      · rw [mem_approxMidpoints_neg_iff hx]
        simpa using hy_lt.le
    let seq : ℕ → X × StrongDual ℝ X := buildSeq fun k prev ↦ (hstep k prev).choose
    have hseq_spec (k : ℕ) :
        ‖(seq k).1‖ = 1 ∧ ‖(seq k).2‖ = 1 ∧ (seq k).2 (seq k).1 = 1 ∧
        (∀ j : Fin k, (seq j.1).2 (seq k).1 = 0) ∧
        t • (seq k).1 ∈ approxMidpoints x (-x) δ := by
      have hspec := (hstep k (fun j ↦ seq j.1)).choose_spec
      have hseq_k : seq k = (hstep k (fun j ↦ seq j.1)).choose := buildSeq_eq _ k
      rwa [← hseq_k] at hspec
    have hsep_lt : ∀ {j k : ℕ}, j < k → t ≤ dist (t • (seq j).1) (t • (seq k).1) := by
      intro j k hjk
      have hfj_norm : ‖(seq j).2‖ = 1 := (hseq_spec j).2.1
      have hfj_self : (seq j).2 (seq j).1 = 1 := (hseq_spec j).2.2.1
      have hfj_zero : (seq j).2 (seq k).1 = 0 := (hseq_spec k).2.2.2.1 ⟨j, hjk⟩
      have heval : (seq j).2 (t • (seq j).1 - t • (seq k).1) = t := by
        rw [map_sub, map_smul, map_smul, hfj_self, hfj_zero, smul_eq_mul, smul_eq_mul]
        ring
      have hle := (seq j).2.le_opNorm (t • (seq j).1 - t • (seq k).1)
      rw [hfj_norm, one_mul, heval, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm] at hle
      exact hle
    have hsep : ∀ j k : ℕ, j ≠ k → t ≤ dist (t • (seq j).1) (t • (seq k).1) := by
      intro j k hjk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact hsep_lt hlt
      · rw [dist_comm]; exact hsep_lt hgt
    have hge_t : t ≤ Dynamics.kuratowskiMeasure (approxMidpoints x (-x) δ) :=
      le_kuratowskiMeasure_of_separated_seq (isBounded_approxMidpoints_neg hx δ)
        (fun k ↦ (hseq_spec k).2.2.2.2) hsep
    have hle_half := hkur_δ x hx
    linarith

end Lemma311

section Proposition312

private lemma weakStarAMUC_equiv_of_isAMUC
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : StrongDual ℝ X ≃L[ℝ] Y) (hY : IsAMUC ℝ Y) :
    ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖e xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces ℝ X,
        ∀ zStar : Z, ‖e (zStar : StrongDual ℝ X)‖ = 1 →
          1 + δ ≤ max ‖e (xStar + t • (zStar : StrongDual ℝ X))‖
            ‖e (xStar - t • (zStar : StrongDual ℝ X))‖ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t, ht, hfail⟩ := hnot
  let A : ℝ := max ‖e.toContinuousLinearMap‖ 1
  let B : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hA_ge : ∀ z : StrongDual ℝ X, ‖e z‖ ≤ A * ‖z‖ := fun z ↦
    (e.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  have hB_ge : ∀ z : StrongDual ℝ X, ‖z‖ ≤ B * ‖e z‖ := fun z ↦ by
    have h1 := e.symm.toContinuousLinearMap.le_opNorm (e z)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let c : ℝ := t / (2 * A * B)
  have hc : 0 < c := div_pos ht (by positivity)
  obtain ⟨δ, hδ, hkur⟩ := isAMUC_iff_kuratowskiMeasure_approxMidpoints.mp hY (c / 2) (half_pos hc)
  obtain ⟨xStar, hxStar, hsub⟩ := hfail δ hδ
  have hstep : ∀ (k : ℕ) (prev : Fin k → StrongDual ℝ X × X),
      ∃ p : StrongDual ℝ X × X,
        ‖e p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ 1 / (2 * A) ≤ |p.1 p.2| ∧
        (∀ j : Fin k, p.1 (prev j).2 = 0) ∧
        t • e p.1 ∈ approxMidpoints (e xStar) (-(e xStar)) δ := by
    intro k prev
    let Z : Submodule ℝ (StrongDual ℝ X) :=
      weakStarKerInterSubspace ℝ X (fun j : Fin k ↦ (prev j).2)
    obtain ⟨z, hz_norm, hz_lt⟩ := hsub Z (weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X _)
    have hz_pos : 0 < ‖(z : StrongDual ℝ X)‖ := by
      have h1 : (1 : ℝ) ≤ A * ‖(z : StrongDual ℝ X)‖ := hz_norm ▸ hA_ge (z : StrongDual ℝ X)
      nlinarith
    have hz_ge_inv : 1 / A ≤ ‖(z : StrongDual ℝ X)‖ := by
      rw [div_le_iff₀' hA_pos]
      exact hz_norm ▸ hA_ge (z : StrongDual ℝ X)
    let wStar : StrongDual ℝ X := ‖(z : StrongDual ℝ X)‖⁻¹ • (z : StrongDual ℝ X)
    have hw_norm : ‖wStar‖ = 1 := by
      dsimp only [wStar]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    obtain ⟨u, hu_norm, hu_eval⟩ :=
      exists_unit_eval_ge hw_norm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hzu : 1 / (2 * A) ≤ |(z : StrongDual ℝ X) u| := by
      have hrew : |wStar u| = ‖(z : StrongDual ℝ X)‖⁻¹ * |(z : StrongDual ℝ X) u| := by
        dsimp only [wStar]
        rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hz_pos)]
      rw [hrew] at hu_eval
      have hmul : (1 / 2 : ℝ) * ‖(z : StrongDual ℝ X)‖ ≤ |(z : StrongDual ℝ X) u| := by
        have := mul_le_mul_of_nonneg_left hu_eval hz_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul] at this
        linarith
      calc 1 / (2 * A) = (1 / 2 : ℝ) * (1 / A) := by ring
        _ ≤ (1 / 2 : ℝ) * ‖(z : StrongDual ℝ X)‖ := by linarith
        _ ≤ |(z : StrongDual ℝ X) u| := hmul
    refine ⟨((z : StrongDual ℝ X), u), hz_norm, hu_norm, hzu, ?_, ?_⟩
    · intro j
      exact (mem_weakStarKerInterSubspace_iff ℝ X _ (z : StrongDual ℝ X)).mp z.2 j
    · rw [mem_approxMidpoints_neg_iff hxStar]
      simpa [map_add, map_sub, map_smul] using hz_lt.le
  let seq : ℕ → StrongDual ℝ X × X := buildSeq fun k prev ↦ (hstep k prev).choose
  have hseq_spec (k : ℕ) :
      ‖e (seq k).1‖ = 1 ∧ ‖(seq k).2‖ = 1 ∧ 1 / (2 * A) ≤ |(seq k).1 (seq k).2| ∧
      (∀ j : Fin k, (seq k).1 (seq j.1).2 = 0) ∧
      t • e (seq k).1 ∈ approxMidpoints (e xStar) (-(e xStar)) δ := by
    have hspec := (hstep k (fun j ↦ seq j.1)).choose_spec
    have hseq_k : seq k = (hstep k (fun j ↦ seq j.1)).choose := buildSeq_eq _ k
    rwa [← hseq_k] at hspec
  have hsep_lt : ∀ {j k : ℕ}, j < k → c ≤ dist (t • e (seq j).1) (t • e (seq k).1) := by
    intro j k hjk
    have huj_norm : ‖(seq j).2‖ = 1 := (hseq_spec j).2.1
    have hj_eval : 1 / (2 * A) ≤ |(seq j).1 (seq j).2| := (hseq_spec j).2.2.1
    have hk_zero : (seq k).1 (seq j).2 = 0 := (hseq_spec k).2.2.2.1 ⟨j, hjk⟩
    have hnorm_diff : 1 / (2 * A) ≤ ‖(seq j).1 - (seq k).1‖ := by
      have h1 := ((seq j).1 - (seq k).1).le_opNorm (seq j).2
      rw [huj_norm, mul_one, sub_apply, hk_zero, sub_zero, Real.norm_eq_abs] at h1
      exact hj_eval.trans h1
    have he_diff : 1 / (2 * A * B) ≤ ‖e (seq j).1 - e (seq k).1‖ := by
      have h1 : 1 / (2 * A) ≤ B * ‖e ((seq j).1 - (seq k).1)‖ :=
        hnorm_diff.trans (hB_ge _)
      rw [map_sub] at h1
      rw [div_le_iff₀ (by positivity : 0 < 2 * A * B)]
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * A)).mp h1
      nlinarith
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    calc c = t * (1 / (2 * A * B)) := by dsimp [c]; ring
      _ ≤ t * ‖e (seq j).1 - e (seq k).1‖ := mul_le_mul_of_nonneg_left he_diff ht.le
  have hsep : ∀ j k : ℕ, j ≠ k → c ≤ dist (t • e (seq j).1) (t • e (seq k).1) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hsep_lt hlt
    · rw [dist_comm]; exact hsep_lt hgt
  have hge_c : c ≤ Dynamics.kuratowskiMeasure (approxMidpoints (e xStar) (-(e xStar)) δ) :=
    le_kuratowskiMeasure_of_separated_seq (isBounded_approxMidpoints_neg hxStar δ)
      (fun k ↦ (hseq_spec k).2.2.2.2) hsep
  have hle_half := hkur (e xStar) hxStar
  linarith

/-- **Proposition 3.10** (`L639–663`): the dual norm on `StrongDual ℝ X` is `AMUC` if and only if
it is `AMUC^*`. -/
theorem isAMUC_strongDual_iff_isWeakStarAMUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsAMUC ℝ (StrongDual ℝ X) ↔ IsWeakStarAMUC ℝ X := by
  constructor
  · intro h
    rw [isWeakStarAMUC_iff]
    simpa using weakStarAMUC_equiv_of_isAMUC (ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)) h
  · exact isWeakStarAMUC_to_isAMUC_dual

/-- **Proposition 3.10 (equivalent-norm form)**: if `StrongDual ℝ X` admits an equivalent `AMUC`
norm, then `StrongDual ℝ X` admits an equivalent `AMUC^*` norm (for the weak$^*$ topology from
`X`). -/
theorem hasEquivWeakStarAMUC_of_hasEquivAMUC_strongDual
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasEquivAMUC (StrongDual ℝ X)) :
    HasEquivWeakStarAMUC X := by
  rw [hasEquivAMUC_iff] at h
  obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := h
  rw [hasEquivWeakStarAMUC_iff]
  exact ⟨Y, inferInstance, inferInstance, inferInstance, e, weakStarAMUC_equiv_of_isAMUC e hY⟩

end Proposition312

section Corollary313

/-- **Corollary 3.11 (first part)**: the dual norm of the James tree space `JT` is `AMUC^*`. -/
theorem isWeakStarAMUC_jamesTreeSpace :
    IsWeakStarAMUC ℝ SequenceSpace.JamesTreeSpace :=
  isAMUC_strongDual_iff_isWeakStarAMUC.mp SequenceSpace.isAMUC_strongDual_jamesTreeSpace

/-- **Corollary 3.11 (second part)**: the James tree space `JT` admits no equivalent norm whose
dual norm is `AUC^*`. -/
theorem not_hasEquivDualWeakStarAUC_jamesTreeSpace :
    ¬ HasEquivDualWeakStarAUC SequenceSpace.JamesTreeSpace := by
  intro h
  rw [hasEquivDualWeakStarAUC_iff] at h
  obtain ⟨Y, _, _, _, ⟨e⟩, hY⟩ := h
  have hSzY : szlenkIndex ℝ Y ≤ (Ordinal.omega0 : WithTop Ordinal.{0}) :=
    szlenkIndex_le_omega_of_isWeakStarAUC hY
  have hSzJT : szlenkIndex ℝ SequenceSpace.JamesTreeSpace ≤
      (Ordinal.omega0 : WithTop Ordinal.{0}) :=
    (szlenkIndex_congr e).symm ▸ hSzY
  have hne_top : szlenkIndex ℝ SequenceSpace.JamesTreeSpace ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hSzJT
  have hsep : SeparableSpace (StrongDual ℝ SequenceSpace.JamesTreeSpace) :=
    separableSpace_strongDual_of_szlenkIndex_ne_top hne_top
  exact SequenceSpace.not_separableSpace_strongDual_jamesTreeSpace hsep

/-- **Remark 5** (`L680–685`): the James tree space `JT` has property
`¬(*)`. -/
theorem hasPropertyNotStar_jamesTreeSpace :
    HasPropertyNotStar SequenceSpace.JamesTreeSpace :=
  hasPropertyNotStar_of_isWeakStarAMUC isWeakStarAMUC_jamesTreeSpace

/-- **Corollary 3.11** (`L667–677`): there exists a separable real Banach space whose dual norm is
`AMUC^*` but which admits no equivalent norm whose dual norm is `AUC^*`. -/
theorem exists_separable_weakStarAMUC_not_equivDualWeakStarAUC :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : SeparableSpace X),
      IsWeakStarAMUC ℝ X ∧ ¬ HasEquivDualWeakStarAUC X :=
  ⟨SequenceSpace.JamesTreeSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    isWeakStarAMUC_jamesTreeSpace, not_hasEquivDualWeakStarAUC_jamesTreeSpace⟩

end Corollary313

section Proposition314

private lemma eventually_max_norm_gt_of_isAMUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsAMUC ℝ X) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : X, ‖u‖ = 1 →
      ∀ seq : ℕ → X,
        (∀ f : StrongDual ℝ X, Tendsto (fun k ↦ f (seq k)) atTop (𝓝 0)) →
        (∀ k : ℕ, t ≤ ‖seq k‖) →
        ∀ᶠ k in atTop, 1 + δ < max ‖u + seq k‖ ‖u - seq k‖ := by
  obtain ⟨δ₀, hδ₀, hamuc⟩ := isAMUC_iff.mp h (t / 2) (half_pos ht)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun u hu seq hnull hnorm ↦ ?_⟩
  obtain ⟨Y, hY, hy⟩ := hamuc u hu
  have hμ : 0 < min (t / 2) (δ₀ / 2) := lt_min (half_pos ht) (half_pos hδ₀)
  refine (weakNull_eventually_close_subspace hnull hY hμ).mono fun k ⟨y, hyY, hdist⟩ ↦ ?_
  have hdist1 : ‖seq k - y‖ < t / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : ‖seq k - y‖ < δ₀ / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hy_ge : t / 2 ≤ ‖y‖ := by
    have htri := norm_sub_norm_le (seq k) y
    linarith [hnorm k]
  have hge : 1 + δ₀ ≤ max ‖u + y‖ ‖u - y‖ :=
    max_norm_ge_of_ge_t hu (half_pos ht) (fun v hv ↦ by simpa using hy v hv) hyY hy_ge
  have htri_pos : ‖u + y‖ - ‖u + seq k‖ ≤ ‖seq k - y‖ := by
    have hrew : (u + y) - (u + seq k) = -(seq k - y) := by abel
    have := norm_sub_norm_le (u + y) (u + seq k)
    rwa [hrew, norm_neg] at this
  have htri_neg : ‖u - y‖ - ‖u - seq k‖ ≤ ‖seq k - y‖ := by
    have hrew : (u - y) - (u - seq k) = seq k - y := by abel
    have := norm_sub_norm_le (u - y) (u - seq k)
    rwa [hrew] at this
  rcases le_total ‖u + y‖ ‖u - y‖ with hle | hle
  · rw [max_eq_right hle] at hge
    linarith [le_max_right ‖u + seq k‖ ‖u - seq k‖]
  · rw [max_eq_left hle] at hge
    linarith [le_max_left ‖u + seq k‖ ‖u - seq k‖]

/-- **Proposition 3.12** (`L690–694`): if `X` is `AMUC`, then for every `ε > 0` there exists
`N ≥ 1` such that every `ε`-separated weakly null tree of height `n ≥ N` rooted in the closed unit
ball of `X` admits a branch and a choice of signs whose signed sum leaves the closed unit ball. -/
theorem exists_branch_norm_gt_one_of_isAMUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsAMUC ℝ X) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ x : CountableTreeSeq n → X,
        IsWeakNullTree x →
        ‖x (rootTreeSeq n)‖ ≤ 1 →
        (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ε ≤ ‖x s‖) →
        ∃ (s : CountableTreeSeq n) (_hs : s.1.length = n) (sign : Fin n → ℝ),
          (∀ i : Fin n, |sign i| = 1) ∧
            1 < ‖x (rootTreeSeq n) +
              ∑ i : Fin n, sign i • x (truncTreeSeq s (i.1 + 1))‖ := by
  intro ε hε
  let M : ℝ := 4
  have hM_ge_one : 1 ≤ M := by norm_num [M]
  have hM_pos : 0 < M := by norm_num [M]
  let t : ℝ := ε / M
  have ht_pos : 0 < t := div_pos hε hM_pos
  obtain ⟨δ, hδ, hev⟩ := eventually_max_norm_gt_of_isAMUC h ht_pos
  obtain ⟨N₀, hN₀⟩ := exists_pow_ge_of_pos hδ M
  refine ⟨max N₀ 1, le_max_right _ _, fun n hn x hnull hroot hsep ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  let s₁ : CountableTreeSeq n := childTreeSeq (rootTreeSeq n) 0 (by simp; omega)
  have hs₁_ne : s₁ ≠ rootTreeSeq n := childTreeSeq_ne_root _ _ _
  have hs₁_norm_pos : 0 < ‖x s₁‖ := hε.trans_le (hsep s₁ hs₁_ne)
  let z₀ : X := ‖x s₁‖⁻¹ • x s₁
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁_norm_pos.le),
      inv_mul_cancel₀ hs₁_norm_pos.ne']
  have hstep : ∀ (tNode : CountableTreeSeq n) (ht : tNode.1.length < n) (u : X),
      1 ≤ ‖u‖ → ‖u‖ ≤ M →
        ∃ m : ℕ, ‖u‖ * (1 + δ) <
          max ‖u + x (childTreeSeq tNode m ht)‖ ‖u - x (childTreeSeq tNode m ht)‖ := by
    intro tNode ht u hu1 huM
    have hu_pos : 0 < ‖u‖ := zero_lt_one.trans_le hu1
    let u₁ : X := ‖u‖⁻¹ • u
    have hu₁_norm : ‖u₁‖ = 1 := by
      dsimp only [u₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    let seq : ℕ → X := fun m ↦ ‖u‖⁻¹ • x (childTreeSeq tNode m ht)
    have hseq_null : ∀ f : StrongDual ℝ X, Tendsto (fun m ↦ f (seq m)) atTop (𝓝 0) := fun f ↦ by
      have h1 := (isWeakNullTree_iff.mp hnull tNode ht f).const_mul ‖u‖⁻¹
      simpa [seq, map_smul, mul_zero] using h1
    have hseq_ge : ∀ m : ℕ, t ≤ ‖seq m‖ := fun m ↦ by
      have hm_ne : childTreeSeq tNode m ht ≠ rootTreeSeq n := childTreeSeq_ne_root _ _ _
      have h1 : ε ≤ ‖x (childTreeSeq tNode m ht)‖ := hsep _ hm_ne
      have h2 : ‖seq m‖ = ‖u‖⁻¹ * ‖x (childTreeSeq tNode m ht)‖ := by
        dsimp only [seq]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
      rw [h2]
      have h3 : M⁻¹ ≤ ‖u‖⁻¹ := inv_anti₀ hu_pos huM
      calc t = M⁻¹ * ε := by dsimp [t]; ring
        _ ≤ ‖u‖⁻¹ * ‖x (childTreeSeq tNode m ht)‖ :=
            mul_le_mul h3 h1 hε.le (inv_nonneg.mpr hu_pos.le)
    obtain ⟨m, hm⟩ := (hev u₁ hu₁_norm seq hseq_null hseq_ge).exists
    refine ⟨m, ?_⟩
    have hscale_pos : ‖u₁ + seq m‖ = ‖u‖⁻¹ * ‖u + x (childTreeSeq tNode m ht)‖ := by
      dsimp only [u₁, seq]
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    have hscale_neg : ‖u₁ - seq m‖ = ‖u‖⁻¹ * ‖u - x (childTreeSeq tNode m ht)‖ := by
      dsimp only [u₁, seq]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    rw [hscale_pos, hscale_neg, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hu_pos.le)] at hm
    have := mul_lt_mul_of_pos_left hm hu_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at this
  obtain ⟨s, hs, sign, hsign, hge⟩ :=
    exists_branch_norm_ge_min hM_ge_one hδ hz₀_norm hstep n (le_refl n)
  have hM_le_pow : M ≤ (1 + δ) ^ n :=
    hN₀.trans (pow_le_pow_right₀ (by linarith) hnN₀)
  rw [min_eq_left hM_le_pow] at hge
  refine ⟨s, hs, sign, hsign, ?_⟩
  let sumVec : X := ∑ i : Fin n, sign i • x (truncTreeSeq s (i.1 + 1))
  have hdiff_le : ‖z₀ - x (rootTreeSeq n)‖ ≤ 2 := by
    calc ‖z₀ - x (rootTreeSeq n)‖ ≤ ‖z₀‖ + ‖x (rootTreeSeq n)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  have htri : ‖z₀ + sumVec‖ - ‖x (rootTreeSeq n) + sumVec‖ ≤ ‖z₀ - x (rootTreeSeq n)‖ := by
    have hrew : (z₀ + sumVec) - (x (rootTreeSeq n) + sumVec) = z₀ - x (rootTreeSeq n) := by abel
    have := norm_sub_norm_le (z₀ + sumVec) (x (rootTreeSeq n) + sumVec)
    rwa [hrew] at this
  dsimp only [M, sumVec] at hge htri ⊢
  linarith

end Proposition314

end Papers.arxiv_2104_10494

end
