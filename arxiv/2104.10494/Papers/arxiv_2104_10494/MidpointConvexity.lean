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
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.BanachLocalTheory.SzlenkRenorming
import Papers.arxiv_2104_10494.SubspaceApprox
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weak$^*$ Asymptotic Midpoint Convexity in Dual Spaces (`arXiv:2104.10494v1`, Section 3.1)

Formalization of Section 3.1 of Yoël Perreau, *On the embeddability of countably branching bundle
graphs into dual spaces* (`arXiv:2104.10494v1`).

## Main declarations

- Section 3.1 Remark 3: `weakStarAucModulusAt_eq_iInf_ge_one`,
  `weakStarAmucModulusAt_eq_iInf_ge_one`.
- Lemmas 3.1, 3.2 & Remark 4: `eventually_norm_add_gt_of_isWeakStarAUC`,
  `limsup_norm_add_gt_of_isWeakStarAUC`, `eventually_max_norm_gt_of_isWeakStarAMUC`,
  `limsup_max_norm_gt_of_isWeakStarAMUC`, `isWeakStarAUC_of_sequential_separable`,
  `isWeakStarAMUC_of_sequential_separable`.
- Lemma 3.3, Theorem 3.4 & counterexample: `isWeakStarAUC_iff_isUKKStar`,
  `szlenkIndex_le_omega_tfae`, `not_exists_unbounded_pWeakStarAUC_equiv_lp_two` (proved under
  standard Lean axioms).
- Lemmas 3.5 & 3.6: `isWeakStarAMUC_iff_isSymmetricUKKStar`,
  `isWeakStarAMUC_iff_sequential_symmetricUKKStar`.

## Source correspondence

* `cbbg_in_dual_spaces.tex` (Section 3.1, `L452–565`):
  - Remark 3 (`L461–465`), Lemmas 3.1–3.2 & Remark 4 (`L469–485`), Lemma 3.3 (`L490–494`),
    Theorem 3.4 (`L498–512`), Lemmas 3.5–3.6 (`L521–564`).

## Formalization notes

* Remark 3 (`L461–465`): `weakStarAucModulusAt_eq_iInf_ge_one` and
  `weakStarAmucModulusAt_eq_iInf_ge_one` include `¬ FiniteDimensional ℝ X` so that every
  `Y ∈ weakStarCofSubspaces ℝ X` has a nonempty unit sphere, avoiding Mathlib's `sInf ∅ = 0`
  totalization convention.
* Theorem 3.4(3) (`L508`): the source states `δ̄^*_X(t) ≥ c t^p` for all `t > 0`, whereas the
  linear upper bound `δ̄^*_X(t) ≤ t` and a Hilbert-space orthogonality argument rule out any
  unbounded `t > 0` power lower bound even on `ℓ₂(ℕ, ℝ)`
  (`not_exists_unbounded_pWeakStarAUC_equiv_lp_two`). The true power-type characterization
  restricts to `t ∈ (0, 1]` (`szlenkIndex_le_omega_tfae`).
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open AsymptoticConvexity NormedSpace

section PrivateConvexityHelpers

private lemma norm_add_ge_of_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) {t : ℝ} (hy : 1 ≤ ‖y‖)
    (h1 : 1 ≤ ‖x + t • (‖y‖⁻¹ • y)‖) :
    ‖x + t • (‖y‖⁻¹ • y)‖ ≤ ‖x + t • y‖ := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  set lam : ℝ := ‖y‖⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr hy_pos
  have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ hy
  have hconv : x + t • (lam • y) = (1 - lam) • x + lam • (x + t • y) := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, smul_smul,
      mul_comm]
  have htri : ‖x + t • (lam • y)‖ ≤ (1 - lam) + lam * ‖x + t • y‖ := by
    rw [hconv]
    calc ‖(1 - lam) • x + lam • (x + t • y)‖
        ≤ ‖(1 - lam) • x‖ + ‖lam • (x + t • y)‖ := norm_add_le _ _
      _ = (1 - lam) + lam * ‖x + t • y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hlam_pos.le, hx, mul_one]
  have hdiff_nonneg : 0 ≤ ‖x + t • y‖ - 1 := by nlinarith
  nlinarith

private lemma max_norm_ge_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x w : E} (hx : ‖x‖ = 1) :
    1 ≤ max ‖x + w‖ ‖x - w‖ := by
  have h2 : (2 : ℝ) ≤ ‖x + w‖ + ‖x - w‖ := by
    have hsum : (2 : ℝ) • x = (x + w) + (x - w) := by rw [two_smul]; abel
    have hnorm : ‖(2 : ℝ) • x‖ = 2 := by rw [norm_smul, Real.norm_ofNat, hx, mul_one]
    linarith [hnorm ▸ hsum ▸ norm_add_le (x + w) (x - w)]
  linarith [le_max_left ‖x + w‖ ‖x - w‖, le_max_right ‖x + w‖ ‖x - w‖]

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
  have hge1 : 1 ≤ max ‖x + t • y‖ ‖x - t • y‖ := max_norm_ge_one hx
  nlinarith

private lemma norm_add_ge_of_ge_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) {Z : Submodule ℝ E} {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ)
    (hZ : ∀ z : Z, ‖(z : E)‖ = 1 → 1 + δ ≤ ‖x + t • (z : E)‖)
    {w : E} (hwZ : w ∈ Z) (htw : t ≤ ‖w‖) :
    1 + δ ≤ ‖x + w‖ := by
  have hw_pos : 0 < ‖w‖ := ht.trans_le htw
  let u : Z := ⟨‖w‖⁻¹ • w, Z.smul_mem _ hwZ⟩
  have hu_norm : ‖(u : E)‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hbound : 1 + δ ≤ ‖x + t • (u : E)‖ := hZ u hu_norm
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
  have hconv := norm_add_ge_of_unit_le hx (t := t) hy_norm (by rw [hy_unit]; linarith)
  rw [hy_unit, hty] at hconv
  exact hbound.trans hconv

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

end PrivateConvexityHelpers

section Remark31

/-- **Section 3.1 Remark (`AUC^*` modulus)**: by convexity, replacing `‖y^*‖ = 1` by `‖y^*‖ ≥ 1`
leaves the local weak$^*$ asymptotic uniform convexity modulus unchanged on any infinite-dimensional
Banach space. -/
theorem weakStarAucModulusAt_eq_iInf_ge_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) {t : ℝ} (ht : 0 < t)
    {xStar : StrongDual ℝ X} (hx : ‖xStar‖ = 1) :
    (⨆ Y : weakStarCofSubspaces ℝ X,
      ⨅ y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)) =
    (⨆ Y : weakStarCofSubspaces ℝ X,
      ⨅ y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)) := by
  have hinf_dual := not_finiteDimensional_strongDual_of_not_finiteDimensional hinf
  have hne_sub : Nonempty (weakStarCofSubspaces ℝ X) := ⟨⟨⊤, top_mem_weakStarCofSubspaces ℝ X⟩⟩
  have hne_eq (Y : weakStarCofSubspaces ℝ X) :
      Nonempty {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1} := by
    obtain ⟨y, hy⟩ := exists_unit_mem_of_mem_cofSubspaces ℝ hinf_dual
      (weakStarCofSubspaces_subset_cofSubspaces ℝ X Y.2)
    exact ⟨⟨y, hy⟩⟩
  have hne_ge (Y : weakStarCofSubspaces ℝ X) :
      Nonempty {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} := by
    obtain ⟨y⟩ := hne_eq Y
    exact ⟨⟨y.1, y.2.ge⟩⟩
  have hbdd_lo_eq (Y : weakStarCofSubspaces ℝ X) :
      BddBelow (Set.range fun y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1} ↦
        ‖xStar + t • (y : StrongDual ℝ X)‖ - 1) :=
    ⟨-1, by rintro _ ⟨y, rfl⟩; linarith [norm_nonneg (xStar + t • (y : StrongDual ℝ X))]⟩
  have hbdd_lo_ge (Y : weakStarCofSubspaces ℝ X) :
      BddBelow (Set.range fun y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} ↦
        ‖xStar + t • (y : StrongDual ℝ X)‖ - 1) :=
    ⟨-1, by rintro _ ⟨y, rfl⟩; linarith [norm_nonneg (xStar + t • (y : StrongDual ℝ X))]⟩
  have hbdd_hi_eq : BddAbove (Set.range fun Y : weakStarCofSubspaces ℝ X ↦
      ⨅ y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨Y, rfl⟩
    obtain ⟨y₀⟩ := hne_eq Y
    refine (ciInf_le (hbdd_lo_eq Y) y₀).trans ?_
    have htri := norm_add_le xStar (t • (y₀ : StrongDual ℝ X))
    rw [hx, norm_smul, Real.norm_of_nonneg ht.le, y₀.2, mul_one] at htri
    linarith
  have hbdd_hi_ge : BddAbove (Set.range fun Y : weakStarCofSubspaces ℝ X ↦
      ⨅ y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨Y, rfl⟩
    obtain ⟨y₀⟩ := hne_eq Y
    refine (ciInf_le (hbdd_lo_ge Y) ⟨y₀.1, y₀.2.ge⟩).trans ?_
    have htri := norm_add_le xStar (t • (y₀ : StrongDual ℝ X))
    rw [hx, norm_smul, Real.norm_of_nonneg ht.le, y₀.2, mul_one] at htri
    linarith
  have hrhs_nonneg : 0 ≤ ⨆ Y : weakStarCofSubspaces ℝ X,
      ⨅ y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set η' : ℝ := min η (1 / 2)
    have hη'_pos : 0 < η' := lt_min hη (by norm_num)
    have hη'_lt : η' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨u, hu_norm, hu_eval⟩ := exists_unit_eval_ge hx hη'_pos hη'_lt
    let Z₀ : weakStarCofSubspaces ℝ X :=
      ⟨weakStarKerInterSubspace ℝ X ![u],
        weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X ![u]⟩
    have : Nonempty {y : Z₀.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} := hne_ge Z₀
    have hinf_ge : -η' ≤ ⨅ y : {y : Z₀.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1) := by
      refine le_ciInf fun y ↦ ?_
      have hy0 : (y : StrongDual ℝ X) u = 0 :=
        (mem_weakStarKerInterSubspace_iff ℝ X ![u] _).mp y.1.2 0
      have hge : 1 - η' ≤ ‖xStar + t • (y : StrongDual ℝ X)‖ := by
        calc 1 - η' ≤ |xStar u| := hu_eval
          _ = |(xStar + t • (y : StrongDual ℝ X)) u| := by simp [hy0]
          _ = ‖(xStar + t • (y : StrongDual ℝ X)) u‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖xStar + t • (y : StrongDual ℝ X)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖xStar + t • (y : StrongDual ℝ X)‖ := by rw [hu_norm, mul_one]
      linarith
    have hle := hinf_ge.trans (le_ciSup hbdd_hi_ge Z₀)
    have hη'_le : η' ≤ η := min_le_left _ _
    linarith
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun Y ↦ ?_
    by_cases hpos : 0 ≤ ⨅ y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1},
        (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)
    · have : Nonempty {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} := hne_ge Y
      refine (le_ciInf fun y ↦ ?_).trans (le_ciSup hbdd_hi_ge Y)
      have hy_pos : 0 < ‖(y : StrongDual ℝ X)‖ := zero_lt_one.trans_le y.2
      let u : {u : Y.1 // ‖(u : StrongDual ℝ X)‖ = 1} :=
        ⟨⟨‖(y : StrongDual ℝ X)‖⁻¹ • y.1, Y.1.smul_mem _ y.1.2⟩, by
          change ‖‖(y : StrongDual ℝ X)‖⁻¹ • (y : StrongDual ℝ X)‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
            inv_mul_cancel₀ hy_pos.ne']⟩
      have hu_ge : 0 ≤ ‖xStar + t • (u : StrongDual ℝ X)‖ - 1 :=
        hpos.trans (ciInf_le (hbdd_lo_eq Y) u)
      have hconv := norm_add_ge_of_unit_le hx (t := t) y.2
        (by linarith : 1 ≤ ‖xStar + t • (‖(y : StrongDual ℝ X)‖⁻¹ • (y : StrongDual ℝ X))‖)
      exact (ciInf_le (hbdd_lo_eq Y) u).trans (sub_le_sub_right hconv 1)
    · linarith
  · refine ciSup_le fun Y ↦ ?_
    have : Nonempty {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1} := hne_eq Y
    have hinf_le :
        (⨅ y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖},
          (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)) ≤
        (⨅ y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1},
          (‖xStar + t • (y : StrongDual ℝ X)‖ - 1)) :=
      le_ciInf fun y ↦ ciInf_le (hbdd_lo_ge Y) ⟨y.1, y.2.ge⟩
    exact hinf_le.trans (le_ciSup hbdd_hi_eq Y)

/-- **Section 3.1 Remark (`AMUC^*` modulus)**: by convexity, replacing `‖y^*‖ = 1` by `‖y^*‖ ≥ 1`
leaves the local weak$^*$ asymptotic midpoint uniform convexity modulus unchanged on any
infinite-dimensional Banach space. -/
theorem weakStarAmucModulusAt_eq_iInf_ge_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (t : ℝ)
    {xStar : StrongDual ℝ X} (hx : ‖xStar‖ = 1) :
    (⨆ Y : weakStarCofSubspaces ℝ X,
      ⨅ y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1},
        (max ‖xStar + t • (y : StrongDual ℝ X)‖ ‖xStar - t • (y : StrongDual ℝ X)‖ - 1)) =
    (⨆ Y : weakStarCofSubspaces ℝ X,
      ⨅ y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖},
        (max ‖xStar + t • (y : StrongDual ℝ X)‖ ‖xStar - t • (y : StrongDual ℝ X)‖ - 1)) := by
  have hinf_dual := not_finiteDimensional_strongDual_of_not_finiteDimensional hinf
  have hne_eq (Y : weakStarCofSubspaces ℝ X) :
      Nonempty {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1} := by
    obtain ⟨y, hy⟩ := exists_unit_mem_of_mem_cofSubspaces ℝ hinf_dual
      (weakStarCofSubspaces_subset_cofSubspaces ℝ X Y.2)
    exact ⟨⟨y, hy⟩⟩
  have hne_ge (Y : weakStarCofSubspaces ℝ X) :
      Nonempty {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} := by
    obtain ⟨y⟩ := hne_eq Y; exact ⟨⟨y.1, y.2.ge⟩⟩
  congr 1
  ext Y
  have : Nonempty {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1} := hne_eq Y
  have : Nonempty {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} := hne_ge Y
  have hbdd_lo_eq : BddBelow (Set.range fun y : {y : Y.1 // ‖(y : StrongDual ℝ X)‖ = 1} ↦
      max ‖xStar + t • (y : StrongDual ℝ X)‖ ‖xStar - t • (y : StrongDual ℝ X)‖ - 1) :=
    ⟨-1, by
      rintro _ ⟨y, rfl⟩
      have h0 : 0 ≤ max ‖xStar + t • (y : StrongDual ℝ X)‖ ‖xStar - t • (y : StrongDual ℝ X)‖ :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      linarith⟩
  have hbdd_lo_ge : BddBelow (Set.range fun y : {y : Y.1 // 1 ≤ ‖(y : StrongDual ℝ X)‖} ↦
      max ‖xStar + t • (y : StrongDual ℝ X)‖ ‖xStar - t • (y : StrongDual ℝ X)‖ - 1) :=
    ⟨-1, by
      rintro _ ⟨y, rfl⟩
      have h0 : 0 ≤ max ‖xStar + t • (y : StrongDual ℝ X)‖ ‖xStar - t • (y : StrongDual ℝ X)‖ :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      linarith⟩
  refine le_antisymm (le_ciInf fun y ↦ ?_) (le_ciInf fun y ↦ ciInf_le hbdd_lo_ge ⟨y.1, y.2.ge⟩)
  have hy_pos : 0 < ‖(y : StrongDual ℝ X)‖ := zero_lt_one.trans_le y.2
  let u : {u : Y.1 // ‖(u : StrongDual ℝ X)‖ = 1} :=
    ⟨⟨‖(y : StrongDual ℝ X)‖⁻¹ • y.1, Y.1.smul_mem _ y.1.2⟩, by
      change ‖‖(y : StrongDual ℝ X)‖⁻¹ • (y : StrongDual ℝ X)‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']⟩
  have hconv := max_norm_ge_of_unit_le hx (t := t) y.2
  exact (ciInf_le hbdd_lo_eq u).trans (sub_le_sub_right hconv 1)

end Remark31

section SequentialCharacterization

/-- Eventual lower bound version of **Lemma 3.1** (with `t ≤ ‖x_k^*‖`, following Remark): if
`StrongDual ℝ X` is `AUC^*`, then for every `t > 0` there is `δ > 0` such that for every unit
functional `x^*` and every weak$^*$-null sequence `(x_k^*)` with `t ≤ ‖x_k^*‖`, eventually
`1 + δ < ‖x^* + x_k^*‖`. -/
theorem eventually_norm_add_gt_of_isWeakStarAUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsWeakStarAUC ℝ X) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, t ≤ ‖seq k‖) →
        ∀ᶠ k in atTop, 1 + δ < ‖xStar + seq k‖ := by
  obtain ⟨δ₀, hδ₀, hauc⟩ := isWeakStarAUC_iff.mp h (t / 2) (half_pos ht)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun xStar hxStar seq hnull hnorm ↦ ?_⟩
  obtain ⟨Z, hZ, hz⟩ := hauc xStar hxStar
  have hμ : 0 < min (t / 2) (δ₀ / 2) := lt_min (half_pos ht) (half_pos hδ₀)
  refine (weakStarNull_eventually_close_subspace hnull hZ hμ).mono fun k ⟨z, hzZ, hdist⟩ ↦ ?_
  have hdist1 : ‖seq k - z‖ < t / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : ‖seq k - z‖ < δ₀ / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hz_ge : t / 2 ≤ ‖z‖ := by
    have htri := norm_sub_norm_le (seq k) z
    linarith [hnorm k]
  have hge : 1 + δ₀ ≤ ‖xStar + z‖ :=
    norm_add_ge_of_ge_t hxStar (half_pos ht) hδ₀.le
      (fun u hu ↦ by simpa using hz u hu) hzZ hz_ge
  have htri : ‖xStar + z‖ - ‖xStar + seq k‖ ≤ ‖seq k - z‖ := by
    have hrew : (xStar + z) - (xStar + seq k) = -(seq k - z) := by abel
    have := norm_sub_norm_le (xStar + z) (xStar + seq k)
    rwa [hrew, norm_neg] at this
  linarith

/-- **Lemma 3.1** (`L469–473`): if `StrongDual ℝ X` is `AUC^*`, then for every `t > 0` there is
`δ > 0` such that for every unit functional `x^*` and every weak$^*$-null sequence `(x_k^*)` with
`‖x_k^*‖ = t`, `1 + δ < limsup ‖x^* + x_k^*‖`. -/
theorem limsup_norm_add_gt_of_isWeakStarAUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsWeakStarAUC ℝ X) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, ‖seq k‖ = t) →
        1 + δ < Filter.limsup (fun k ↦ ‖xStar + seq k‖) atTop := by
  obtain ⟨δ₀, hδ₀, hev⟩ := eventually_norm_add_gt_of_isWeakStarAUC h ht
  refine ⟨δ₀ / 2, half_pos hδ₀, fun xStar hxStar seq hnull hnorm ↦ ?_⟩
  have hge := hev xStar hxStar seq hnull (fun k ↦ (hnorm k).ge)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖xStar + seq k‖) :=
    ⟨1 + t, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ by
      calc ‖xStar + seq k‖ ≤ ‖xStar‖ + ‖seq k‖ := norm_add_le _ _
        _ = 1 + t := by rw [hxStar, hnorm k])⟩
  have hlim_ge : 1 + δ₀ ≤ Filter.limsup (fun k ↦ ‖xStar + seq k‖) atTop :=
    Filter.le_limsup_of_frequently_le (hge.mono fun _ hk ↦ hk.le).frequently hbdd
  linarith

/-- Eventual lower bound version of **Lemma 3.2** (with `t ≤ ‖x_k^*‖`, following Remark): if
`StrongDual ℝ X` is `AMUC^*`, then for every `t > 0` there is `δ > 0` such that for every unit
functional `x^*` and every weak$^*$-null sequence `(x_k^*)` with `t ≤ ‖x_k^*‖`, eventually
`1 + δ < max ‖x^* + x_k^*‖ ‖x^* - x_k^*‖`. -/
theorem eventually_max_norm_gt_of_isWeakStarAMUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsWeakStarAMUC ℝ X) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, t ≤ ‖seq k‖) →
        ∀ᶠ k in atTop, 1 + δ < max ‖xStar + seq k‖ ‖xStar - seq k‖ := by
  obtain ⟨δ₀, hδ₀, hamuc⟩ := isWeakStarAMUC_iff.mp h (t / 2) (half_pos ht)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun xStar hxStar seq hnull hnorm ↦ ?_⟩
  obtain ⟨Z, hZ, hz⟩ := hamuc xStar hxStar
  have hμ : 0 < min (t / 2) (δ₀ / 2) := lt_min (half_pos ht) (half_pos hδ₀)
  refine (weakStarNull_eventually_close_subspace hnull hZ hμ).mono fun k ⟨z, hzZ, hdist⟩ ↦ ?_
  have hdist1 : ‖seq k - z‖ < t / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : ‖seq k - z‖ < δ₀ / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hz_ge : t / 2 ≤ ‖z‖ := by
    have htri := norm_sub_norm_le (seq k) z
    linarith [hnorm k]
  have hge : 1 + δ₀ ≤ max ‖xStar + z‖ ‖xStar - z‖ :=
    max_norm_ge_of_ge_t hxStar (half_pos ht) (fun u hu ↦ by simpa using hz u hu) hzZ hz_ge
  have htri_pos : ‖xStar + z‖ - ‖xStar + seq k‖ ≤ ‖seq k - z‖ := by
    have hrew : (xStar + z) - (xStar + seq k) = -(seq k - z) := by abel
    have := norm_sub_norm_le (xStar + z) (xStar + seq k)
    rwa [hrew, norm_neg] at this
  have htri_neg : ‖xStar - z‖ - ‖xStar - seq k‖ ≤ ‖seq k - z‖ := by
    have hrew : (xStar - z) - (xStar - seq k) = seq k - z := by abel
    have := norm_sub_norm_le (xStar - z) (xStar - seq k)
    rwa [hrew] at this
  rcases le_total ‖xStar + z‖ ‖xStar - z‖ with hle | hle
  · rw [max_eq_right hle] at hge
    linarith [le_max_right ‖xStar + seq k‖ ‖xStar - seq k‖]
  · rw [max_eq_left hle] at hge
    linarith [le_max_left ‖xStar + seq k‖ ‖xStar - seq k‖]

/-- **Lemma 3.2** (`L477–481`): if `StrongDual ℝ X` is `AMUC^*`, then for every `t > 0` there is
`δ > 0` such that for every unit functional `x^*` and every weak$^*$-null sequence `(x_k^*)` with
`‖x_k^*‖ = t`, `1 + δ < limsup max ‖x^* + x_k^*‖ ‖x^* - x_k^*‖`. -/
theorem limsup_max_norm_gt_of_isWeakStarAMUC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsWeakStarAMUC ℝ X) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, ‖seq k‖ = t) →
        1 + δ < Filter.limsup (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) atTop := by
  obtain ⟨δ₀, hδ₀, hev⟩ := eventually_max_norm_gt_of_isWeakStarAMUC h ht
  refine ⟨δ₀ / 2, half_pos hδ₀, fun xStar hxStar seq hnull hnorm ↦ ?_⟩
  have hge := hev xStar hxStar seq hnull (fun k ↦ (hnorm k).ge)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) :=
    ⟨1 + t, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ max_le
      (by calc ‖xStar + seq k‖ ≤ ‖xStar‖ + ‖seq k‖ := norm_add_le _ _
            _ = 1 + t := by rw [hxStar, hnorm k])
      (by calc ‖xStar - seq k‖ ≤ ‖xStar‖ + ‖seq k‖ := norm_sub_le _ _
            _ = 1 + t := by rw [hxStar, hnorm k]))⟩
  have hlim_ge : 1 + δ₀ ≤ Filter.limsup (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) atTop :=
    Filter.le_limsup_of_frequently_le (hge.mono fun _ hk ↦ hk.le).frequently hbdd
  linarith

private lemma weakStarNull_of_vanish_dense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd : DenseRange d) {seq : ℕ → StrongDual ℝ X} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ k, ‖seq k‖ ≤ M) (hvan : ∀ k (i : Fin k), seq k (d i.1) = 0) :
    ∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0) := by
  intro y
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd y) (ε / (M + 1))
    (div_pos hε (by linarith))
  refine ⟨n + 1, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hk_zero : seq k (d n) = 0 := hvan k ⟨n, by omega⟩
  have hdiff : seq k y = seq k (y - d n) := by rw [map_sub, hk_zero, sub_zero]
  rw [hdiff]
  calc |seq k (y - d n)| = ‖seq k (y - d n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖seq k‖ * ‖y - d n‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * dist y (d n) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hbdd k) (norm_nonneg _)
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hn.le hM
    _ < (M + 1) * (ε / (M + 1)) := by
        nlinarith [div_pos hε (by linarith : 0 < M + 1)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Section 3.1 Remark** (`L483–485`, `AUC^*` converse for separable spaces): if `X` is separable
and satisfies the sequential weak$^*$-null limsup lower bound, then `StrongDual ℝ X` is `AUC^*`. -/
theorem isWeakStarAUC_of_sequential_separable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hseq : ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, ‖seq k‖ = t) →
        1 + δ < Filter.limsup (fun k ↦ ‖xStar + seq k‖) atTop) :
    IsWeakStarAUC ℝ X := by
  by_cases hsub : Subsingleton X
  · have : FiniteDimensional ℝ X := ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
    exact isWeakStarAUC_of_finiteDimensional
  · have : Nonempty X := ⟨0⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    rw [isWeakStarAUC_iff]
    intro t ht
    obtain ⟨δ, hδ, hlim⟩ := hseq t ht
    refine ⟨δ, hδ, fun xStar hxStar ↦ ?_⟩
    by_contra hnot; push Not at hnot
    let Z : ℕ → Submodule ℝ (StrongDual ℝ X) := fun k ↦
      weakStarKerInterSubspace ℝ X (fun i : Fin k ↦ d i.1)
    have hZ_mem (k : ℕ) : Z k ∈ weakStarCofSubspaces ℝ X :=
      weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X _
    have hex (k : ℕ) : ∃ z : Z k, ‖(z : StrongDual ℝ X)‖ = 1 ∧
        ‖xStar + t • (z : StrongDual ℝ X)‖ < 1 + δ := by
      obtain ⟨z, hz_norm, hz_lt⟩ := hnot (Z k) (hZ_mem k)
      exact ⟨z, hz_norm, by simpa using hz_lt⟩
    let z : ∀ k : ℕ, Z k := fun k ↦ (hex k).choose
    have hz_norm (k : ℕ) : ‖(z k : StrongDual ℝ X)‖ = 1 := (hex k).choose_spec.1
    have hz_lt (k : ℕ) : ‖xStar + t • (z k : StrongDual ℝ X)‖ < 1 + δ := (hex k).choose_spec.2
    let seq : ℕ → StrongDual ℝ X := fun k ↦ t • (z k : StrongDual ℝ X)
    have hseq_norm (k : ℕ) : ‖seq k‖ = t := by
      dsimp only [seq]
      rw [norm_smul, Real.norm_of_nonneg ht.le, hz_norm k, mul_one]
    have hseq_null : ∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0) :=
      weakStarNull_of_vanish_dense hd ht.le (fun k ↦ (hseq_norm k).le) fun k i ↦ by
        dsimp only [seq]
        rw [smul_apply, smul_eq_mul,
          (mem_weakStarKerInterSubspace_iff ℝ X _ _).mp (z k).2 i, mul_zero]
    have hgt := hlim xStar hxStar seq hseq_null hseq_norm
    have hbdd_lo : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖xStar + seq k‖) :=
      Filter.isCoboundedUnder_le_of_le atTop (fun _ ↦ norm_nonneg _)
    have hle : Filter.limsup (fun k ↦ ‖xStar + seq k‖) atTop ≤ 1 + δ :=
      Filter.limsup_le_of_le hbdd_lo (Eventually.of_forall fun k ↦ (hz_lt k).le)
    linarith

/-- **Section 3.1 Remark** (`L483–485`, `AMUC^*` converse for separable spaces): if `X` is separable
and satisfies the sequential weak$^*$-null symmetric limsup lower bound, then `StrongDual ℝ X` is
`AMUC^*`. -/
theorem isWeakStarAMUC_of_sequential_separable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hseq : ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual ℝ X, ‖xStar‖ = 1 →
      ∀ seq : ℕ → StrongDual ℝ X,
        (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
        (∀ k : ℕ, ‖seq k‖ = t) →
        1 + δ < Filter.limsup (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) atTop) :
    IsWeakStarAMUC ℝ X := by
  by_cases hsub : Subsingleton X
  · have : FiniteDimensional ℝ X := ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
    exact isWeakStarAMUC_of_finiteDimensional
  · have : Nonempty X := ⟨0⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    rw [isWeakStarAMUC_iff]
    intro t ht
    obtain ⟨δ, hδ, hlim⟩ := hseq t ht
    refine ⟨δ, hδ, fun xStar hxStar ↦ ?_⟩
    by_contra hnot; push Not at hnot
    let Z : ℕ → Submodule ℝ (StrongDual ℝ X) := fun k ↦
      weakStarKerInterSubspace ℝ X (fun i : Fin k ↦ d i.1)
    have hZ_mem (k : ℕ) : Z k ∈ weakStarCofSubspaces ℝ X :=
      weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X _
    have hex (k : ℕ) : ∃ z : Z k, ‖(z : StrongDual ℝ X)‖ = 1 ∧
        max ‖xStar + t • (z : StrongDual ℝ X)‖ ‖xStar - t • (z : StrongDual ℝ X)‖ < 1 + δ := by
      obtain ⟨z, hz_norm, hz_lt⟩ := hnot (Z k) (hZ_mem k)
      exact ⟨z, hz_norm, by simpa using hz_lt⟩
    let z : ∀ k : ℕ, Z k := fun k ↦ (hex k).choose
    have hz_norm (k : ℕ) : ‖(z k : StrongDual ℝ X)‖ = 1 := (hex k).choose_spec.1
    have hz_lt (k : ℕ) :
        max ‖xStar + t • (z k : StrongDual ℝ X)‖ ‖xStar - t • (z k : StrongDual ℝ X)‖ < 1 + δ :=
      (hex k).choose_spec.2
    let seq : ℕ → StrongDual ℝ X := fun k ↦ t • (z k : StrongDual ℝ X)
    have hseq_norm (k : ℕ) : ‖seq k‖ = t := by
      dsimp only [seq]
      rw [norm_smul, Real.norm_of_nonneg ht.le, hz_norm k, mul_one]
    have hseq_null : ∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0) :=
      weakStarNull_of_vanish_dense hd ht.le (fun k ↦ (hseq_norm k).le) fun k i ↦ by
        dsimp only [seq]
        rw [smul_apply, smul_eq_mul,
          (mem_weakStarKerInterSubspace_iff ℝ X _ _).mp (z k).2 i, mul_zero]
    have hgt := hlim xStar hxStar seq hseq_null hseq_norm
    have hbdd_lo :
        IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) :=
      Filter.isCoboundedUnder_le_of_le atTop (fun _ ↦ le_max_of_le_left (norm_nonneg _))
    have hle : Filter.limsup (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) atTop ≤ 1 + δ :=
      Filter.limsup_le_of_le hbdd_lo (Eventually.of_forall fun k ↦ (hz_lt k).le)
    linarith

end SequentialCharacterization

section SzlenkRenormingAndCounterexample

/-- **Lemma 3.3** (`L490–494`): `StrongDual ℝ X` is `AUC^*` if and only if it
satisfies `UKK^*`. -/
theorem isWeakStarAUC_iff_isUKKStar
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsWeakStarAUC ℝ X ↔ IsUKKStar ℝ X :=
  NormedSpace.isWeakStarAUC_iff_isUKKStar

/-- **Theorem 3.4** (`L498–512`, repaired power-type condition on `(0, 1]`):
for a real Banach space `X`, `Sz(X) ≤ ω`, existence of an equivalent `AUC^*` dual norm, and
existence of an equivalent `p`-`AUC^*` dual norm (`p ≥ 1`, `t ∈ (0, 1]`) are equivalent. -/
theorem szlenkIndex_le_omega_tfae
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    List.TFAE
      [ szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}),
        HasEquivDualWeakStarAUC X,
        ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
          Nonempty (X ≃L[ℝ] Y) ∧ ∃ p : ℝ, IsPWeakStarAUC ℝ p Y ] := by
  tfae_have 1 ↔ 2 := by
    rw [hasEquivDualWeakStarAUC_iff]
    exact szlenkIndex_le_omega_iff_exists_weakStarAUC_equiv
  tfae_have 1 ↔ 3 := szlenkIndex_le_omega_iff_exists_pWeakStarAUC_equiv
  tfae_finish

private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let d : ℕ := Module.finrank ℝ E
  let v : Fin (d + 1) → E := fun i ↦ lp.single 2 i.1 (1 : ℝ)
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum i
    have hval := congrArg (fun x : E ↦ x i.1) hsum
    have hsum_eval : (∑ j : Fin (d + 1), g j • v j) i.1 =
        ∑ j : Fin (d + 1), g j * (v j) i.1 := by
      have h1 : ∀ s : Finset (Fin (d + 1)),
          (∑ j ∈ s, g j • v j) i.1 = ∑ j ∈ s, g j * (v j) i.1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact h1 Finset.univ
    rw [hsum_eval, lp.coeFn_zero, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i] at hval
    · dsimp only [v] at hval
      rw [lp.single_apply_self, mul_one] at hval
      exact hval
    · intro j _ hji
      dsimp only [v]
      have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      rw [lp.coeFn_single, Pi.single_eq_of_ne hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcard := hv_li.fintype_card_le_finrank
  simp only [Fintype.card_fin, d] at hcard
  omega

private lemma finiteDimensional_quotient_inf {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Z W : Submodule ℝ E} [FiniteDimensional ℝ (E ⧸ Z)] [FiniteDimensional ℝ (E ⧸ W)] :
    FiniteDimensional ℝ (E ⧸ (Z ⊓ W)) := by
  let f : E →ₗ[ℝ] (E ⧸ Z) × (E ⧸ W) := Z.mkQ.prod W.mkQ
  have hker : Z ⊓ W ≤ LinearMap.ker f := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero Z).mpr hx.1)
      ((Submodule.Quotient.mk_eq_zero W).mpr hx.2)
  let qMap : (E ⧸ (Z ⊓ W)) →ₗ[ℝ] (E ⧸ Z) × (E ⧸ W) := Submodule.liftQ _ f hker
  have hinj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨(Submodule.Quotient.mk_eq_zero Z).mp (congrArg Prod.fst hy),
      (Submodule.Quotient.mk_eq_zero W).mp (congrArg Prod.snd hy)⟩
  exact FiniteDimensional.of_injective qMap hinj

private lemma not_isPWeakStarAUC_one_of_equiv_lp_two
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] Y) :
    ¬ IsPWeakStarAUC ℝ 1 Y := by
  intro hp1
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  have hinfE : ¬ FiniteDimensional ℝ E := not_finiteDimensional_lp_two
  have hinfY : ¬ FiniteDimensional ℝ Y := fun hfinY ↦
    hinfE (Module.Finite.equiv e.toLinearEquiv.symm)
  have hinfYd : ¬ FiniteDimensional ℝ (StrongDual ℝ Y) :=
    not_finiteDimensional_strongDual_of_not_finiteDimensional hinfY
  obtain ⟨_, c, hc, hbound⟩ := isPWeakStarAUC_iff.mp hp1
  let φ : StrongDual ℝ Y →ₗ[ℝ] E :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ E).symm (u.comp e.toContinuousLinearMap)
      map_add' := fun u v ↦ by
        change (InnerProductSpace.toDual ℝ E).symm ((u + v).comp e.toContinuousLinearMap) = _
        rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun a u ↦ by
        change (InnerProductSpace.toDual ℝ E).symm ((a • u).comp e.toContinuousLinearMap) = _
        rw [ContinuousLinearMap.smul_comp, map_smul]; rfl }
  have hφ_inner (u v : StrongDual ℝ Y) : inner ℝ (φ v) (φ u) = v (e (φ u)) := by
    simp [φ]
  have hφ_le (u : StrongDual ℝ Y) : ‖φ u‖ ≤ ‖u‖ * ‖e.toContinuousLinearMap‖ := by
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_comp_le u e.toContinuousLinearMap
  have hnorm_le_φ (u : StrongDual ℝ Y) : ‖u‖ ≤ ‖φ u‖ * ‖e.symm.toContinuousLinearMap‖ := by
    have hcomp : (u.comp e.toContinuousLinearMap).comp e.symm.toContinuousLinearMap = u := by
      ext y; simp
    calc ‖u‖ = ‖(u.comp e.toContinuousLinearMap).comp e.symm.toContinuousLinearMap‖ := by
            rw [hcomp]
      _ ≤ ‖u.comp e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖φ u‖ * ‖e.symm.toContinuousLinearMap‖ := by
            dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
            rw [LinearIsometryEquiv.norm_map]
  have hbuild : ∀ n : ℕ, ∃ u : Fin (n + 1) → StrongDual ℝ Y,
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → inner ℝ (φ (u i)) (φ (u j)) = 0) ∧
      1 + (n : ℝ) * c ≤ ‖∑ i : Fin (n + 1), u i‖ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_mem_cofSubspaces ℝ hinfYd
        (top_mem_cofSubspaces ℝ (StrongDual ℝ Y))
      refine ⟨fun _ ↦ (u₀ : StrongDual ℝ Y), fun _ ↦ hu₀,
        fun i j hij ↦ absurd (Fin.ext (by omega)) hij, ?_⟩
      simp [hu₀]
    | succ n ih =>
      obtain ⟨u, hu_norm, hu_orth, hu_sum⟩ := ih
      set S : StrongDual ℝ Y := ∑ i : Fin (n + 1), u i
      have hS_ge : 1 ≤ ‖S‖ := by
        have hnc : 0 ≤ (n : ℝ) * c := mul_nonneg (Nat.cast_nonneg n) hc.le
        linarith
      have hS_pos : 0 < ‖S‖ := zero_lt_one.trans_le hS_ge
      set t : ℝ := ‖S‖⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hS_pos
      have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ hS_ge
      let xStar : StrongDual ℝ Y := t • S
      have hxStar_norm : ‖xStar‖ = 1 := by
        dsimp only [xStar, t]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), inv_mul_cancel₀ hS_pos.ne']
      obtain ⟨Z, hZ, hz⟩ := hbound t ht_pos ht_le xStar hxStar_norm
      let W : Submodule ℝ (StrongDual ℝ Y) :=
        weakStarKerInterSubspace ℝ Y (fun i : Fin (n + 1) ↦ e (φ (u i)))
      have hW_mem : W ∈ weakStarCofSubspaces ℝ Y :=
        weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ Y _
      have hZW_cof : Z ⊓ W ∈ cofSubspaces ℝ (StrongDual ℝ Y) := by
        have hZ_cof := (mem_cofSubspaces_iff ℝ (StrongDual ℝ Y)).mp
          (weakStarCofSubspaces_subset_cofSubspaces ℝ Y hZ)
        have hW_cof := (mem_cofSubspaces_iff ℝ (StrongDual ℝ Y)).mp
          (weakStarCofSubspaces_subset_cofSubspaces ℝ Y hW_mem)
        have : FiniteDimensional ℝ (StrongDual ℝ Y ⧸ Z) := hZ_cof.2
        have : FiniteDimensional ℝ (StrongDual ℝ Y ⧸ W) := hW_cof.2
        exact (mem_cofSubspaces_iff ℝ (StrongDual ℝ Y)).mpr
          ⟨hZ_cof.1.inter hW_cof.1, finiteDimensional_quotient_inf⟩
      obtain ⟨v, hv_norm⟩ := exists_unit_mem_of_mem_cofSubspaces ℝ hinfYd hZW_cof
      have hv_Z : (v : StrongDual ℝ Y) ∈ Z := v.2.1
      have hv_W : (v : StrongDual ℝ Y) ∈ W := v.2.2
      have hstep := hz ⟨(v : StrongDual ℝ Y), hv_Z⟩ hv_norm
      simp only [Real.rpow_one, RCLike.ofReal_real_eq_id, id_eq] at hstep
      have hnorm_Sv : ‖S‖ + c ≤ ‖S + (v : StrongDual ℝ Y)‖ := by
        have hrew : xStar + t • (v : StrongDual ℝ Y) = t • (S + (v : StrongDual ℝ Y)) := by
          dsimp only [xStar]; rw [smul_add]
        rw [hrew, norm_smul, Real.norm_of_nonneg ht_pos.le] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep hS_pos.le
        have hlhs : ‖S‖ * (1 + c * t) = ‖S‖ + c := by
          dsimp only [t]; field_simp [hS_pos.ne']
        have hrhs : ‖S‖ * (t * ‖S + (v : StrongDual ℝ Y)‖) = ‖S + (v : StrongDual ℝ Y)‖ := by
          dsimp only [t]; field_simp [hS_pos.ne']
        linarith
      refine ⟨Fin.snoc u (v : StrongDual ℝ Y), ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hv_norm
        · simpa using hu_norm j
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro j
          refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [hφ_inner]
          exact (mem_weakStarKerInterSubspace_iff ℝ Y _ _).mp hv_W j'
        · intro j
          refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [real_inner_comm, hφ_inner]
            exact (mem_weakStarKerInterSubspace_iff ℝ Y _ _).mp hv_W i'
          · simp only [Fin.snoc_castSucc]
            exact hu_orth i' j' fun h ↦ hij' (congrArg Fin.castSucc h)
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        push_cast
        linarith
  let A : ℝ := ‖e.toContinuousLinearMap‖
  let B : ℝ := ‖e.symm.toContinuousLinearMap‖
  let K : ℝ := (B * A) ^ 2 + 1
  have hK_pos : 0 < K := by positivity
  let N : ℕ := Nat.ceil (K / c ^ 2) + 2
  obtain ⟨u, hu_norm, hu_orth, hu_sum⟩ := hbuild N
  have hpyth : ‖∑ i : Fin (N + 1), φ (u i)‖ ^ 2 = ∑ i : Fin (N + 1), ‖φ (u i)‖ ^ 2 := by
    have hinner : ∀ s : Finset (Fin (N + 1)),
        ‖∑ i ∈ s, φ (u i)‖ ^ 2 = ∑ i ∈ s, ‖φ (u i)‖ ^ 2 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
        have hzero : inner ℝ (φ (u a)) (∑ i ∈ s, φ (u i)) = 0 := by
          rw [inner_sum]
          exact Finset.sum_eq_zero fun i hi ↦ hu_orth a i fun h ↦ ha (h ▸ hi)
        rw [hzero]; ring
    exact hinner Finset.univ
  have hsum_φ : ∑ i : Fin (N + 1), φ (u i) = φ (∑ i : Fin (N + 1), u i) := (map_sum φ _ _).symm
  have hφ_sum_sq : ‖φ (∑ i : Fin (N + 1), u i)‖ ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * A ^ 2 := by
    rw [← hsum_φ, hpyth]
    calc ∑ i : Fin (N + 1), ‖φ (u i)‖ ^ 2
        ≤ ∑ _i : Fin (N + 1), A ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖φ (u i)‖ ≤ A := by simpa [A, hu_norm i] using hφ_le (u i)
          exact sq_le_sq' (by linarith [norm_nonneg (φ (u i))]) h1
      _ = ((N + 1 : ℕ) : ℝ) * A ^ 2 := by simp
  have hnorm_sq : ‖∑ i : Fin (N + 1), u i‖ ^ 2 ≤ K * ((N : ℝ) + 1) := by
    have h1 := hnorm_le_φ (∑ i : Fin (N + 1), u i)
    have h2 : ‖∑ i : Fin (N + 1), u i‖ ^ 2 ≤
        ‖φ (∑ i : Fin (N + 1), u i)‖ ^ 2 * B ^ 2 := by
      have : (‖φ (∑ i : Fin (N + 1), u i)‖ * B) ^ 2 =
          ‖φ (∑ i : Fin (N + 1), u i)‖ ^ 2 * B ^ 2 := by ring
      rw [← this]
      exact sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin (N + 1), u i)]) h1
    have h3 : ‖φ (∑ i : Fin (N + 1), u i)‖ ^ 2 * B ^ 2 ≤ ((N : ℝ) + 1) * (B * A) ^ 2 := by
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hφ_sum_sq
      nlinarith [sq_nonneg B]
    have h4 : ((N : ℝ) + 1) * (B * A) ^ 2 ≤ ((N : ℝ) + 1) * K := by
      dsimp only [K]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hlo_sq : (1 + (N : ℝ) * c) ^ 2 ≤ ‖∑ i : Fin (N + 1), u i‖ ^ 2 :=
    sq_le_sq' (by nlinarith [Nat.cast_nonneg (α := ℝ) N, hc.le]) hu_sum
  have hN_ge : K / c ^ 2 + 2 ≤ (N : ℝ) := by
    dsimp only [N]; push_cast
    linarith [Nat.le_ceil (K / c ^ 2)]
  have hN_c2 : K + 2 * c ^ 2 ≤ (N : ℝ) * c ^ 2 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have := mul_le_mul_of_nonneg_right hN_ge hc2.le
    rw [add_mul, div_mul_cancel₀ _ hc2.ne'] at this
    exact this
  have hN_ge_two : (2 : ℝ) ≤ (N : ℝ) := by
    have : 0 ≤ K / c ^ 2 := div_nonneg hK_pos.le (sq_nonneg c)
    linarith
  have hquad : K * ((N : ℝ) + 1) < (1 + (N : ℝ) * c) ^ 2 := by
    have h1 : K * (N : ℝ) + K ≤ (N : ℝ) * ((N : ℝ) * c ^ 2 - 2 * c ^ 2) + K := by nlinarith
    have h2 : (N : ℝ) * K ≤ (N : ℝ) ^ 2 * c ^ 2 - 2 * (N : ℝ) * c ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hc]
  linarith

/-- **Theorem 3.4(3) Counterexample** (`cbbg_in_dual_spaces.tex:508`, proved under standard Lean
axioms ONLY): `ℓ₂(ℕ, ℝ)` satisfies `Sz(ℓ₂) ≤ ω`, yet no Banach space isomorphic to `ℓ₂(ℕ, ℝ)`
satisfies the unbounded `t > 0` power lower bound `c * t ^ p ≤ δ̄^*_Y(t)` for any `p ≥ 1` and
`c > 0`. -/
theorem not_exists_unbounded_pWeakStarAUC_equiv_lp_two :
    szlenkIndex ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ≤ (Ordinal.omega0 : WithTop Ordinal.{0}) ∧
      ¬ ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
        Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] Y) ∧
        ∃ p c : ℝ, 1 ≤ p ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → c * t ^ p ≤ weakStarAucModulus ℝ Y t := by
  refine ⟨szlenkIndex_lp_two_le_omega, ?_⟩
  rintro ⟨Y, _, _, _, ⟨e⟩, p, c, hp, hc, hmod⟩
  have hinfY : ¬ FiniteDimensional ℝ Y := fun hfinY ↦
    not_finiteDimensional_lp_two (Module.Finite.equiv e.toLinearEquiv.symm)
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have hp1 : IsPWeakStarAUC ℝ 1 Y :=
      (isPWeakStarAUC_iff_modulus_ge hinfY).mpr
        ⟨le_rfl, c, hc, fun t ht _ ↦ hmod t ht⟩
    exact not_isPWeakStarAUC_one_of_equiv_lp_two e hp1
  · have hpm1 : 0 < p - 1 := sub_pos.mpr hp_gt
    set M : ℝ := max 2 (2 / c)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    set t : ℝ := M ^ (p - 1)⁻¹
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos _
    have hle_t : c * t ^ p ≤ t := (hmod t ht_pos).trans (weakStarAucModulus_le_self hinfY ht_pos.le)
    have htp : t ^ p = t ^ (p - 1) * t := by
      have h1 : t ^ ((p - 1) + 1) = t ^ (p - 1) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (p - 1) 1
      simpa using h1
    have htm : t ^ (p - 1) = M := by
      dsimp only [t]
      rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hpm1.ne', Real.rpow_one]
    rw [htp, htm] at hle_t
    have hcM : c * M ≤ 1 := by
      have : c * M * t ≤ 1 * t := by linarith
      exact le_of_mul_le_mul_right this ht_pos
    have hM_ge : 2 / c ≤ M := le_max_right _ _
    have h2_le : 2 ≤ c * M := by
      have := mul_le_mul_of_nonneg_left hM_ge hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith

end SzlenkRenormingAndCounterexample

section SymmetricUKKStar

/-- **Lemma 3.5** (`L521–551`): `StrongDual ℝ X` is `AMUC^*` if and only if it satisfies the
symmetric weak$^*$ uniform Kadec--Klee property (`IsSymmetricUKKStar`). -/
theorem isWeakStarAMUC_iff_isSymmetricUKKStar
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsWeakStarAMUC ℝ X ↔ IsSymmetricUKKStar ℝ X := by
  constructor
  · intro hamuc
    rw [isSymmetricUKKStar_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := isWeakStarAMUC_iff.mp hamuc (ε / 2) (half_pos hε)
    set Δ : ℝ := min (1 / 2) (δ / (4 * (1 + δ)))
    have hΔ_pos : 0 < Δ := lt_min (by norm_num) (div_pos hδ (by positivity))
    refine ⟨Δ, hΔ_pos, fun xStar hx_ball hx_gt ↦ ?_⟩
    have hx_le : ‖xStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hΔ_le_half : Δ ≤ 1 / 2 := min_le_left _ _
    have hx_pos : 0 < ‖xStar‖ := by linarith
    let uStar : StrongDual ℝ X := ‖xStar‖⁻¹ • xStar
    have hu_norm : ‖uStar‖ = 1 := by
      dsimp only [uStar]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨Z, hZ, hz⟩ := hmod uStar hu_norm
    set μ : ℝ := min (ε / 4) (δ / 4)
    have hμ_pos : 0 < μ := lt_min (by positivity) (by positivity)
    obtain ⟨d, x, η, hη, happrox⟩ := exists_weakStar_approx_of_mem_weakStarCofSubspaces hZ hμ_pos
    let V : Set (WeakDual ℝ X) :=
      ⋂ i : Fin d, {w : WeakDual ℝ X | |w (x i) - xStar (x i)| < η}
    have hV_nhds : V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar) := by
      refine Filter.iInter_mem.mpr fun i ↦ ?_
      have hopen : IsOpen {w : WeakDual ℝ X | |w (x i) - xStar (x i)| < η} :=
        isOpen_lt ((WeakDual.eval_continuous (x i)).sub continuous_const).abs continuous_const
      refine hopen.mem_nhds ?_
      change |xStar (x i) - xStar (x i)| < η
      simpa using hη
    refine ⟨V, hV_nhds, fun yStar hy_ge ↦ ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨⟨hpos_V, hpos_B⟩, ⟨hneg_V, hneg_B⟩⟩ := hnot
    have hpos_le : ‖xStar + yStar‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hpos_B
    have hneg_le : ‖xStar - yStar‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hneg_B
    have hy_small (i : Fin d) : |yStar (x i)| < η := by
      have hi := Set.mem_iInter.mp hpos_V i
      change |(xStar + yStar) (x i) - xStar (x i)| < η at hi
      simpa [add_sub_cancel_left] using hi
    obtain ⟨z, hzZ, hdist⟩ := happrox yStar hy_small
    have hdist_eps : ‖yStar - z‖ < ε / 4 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist_δ : ‖yStar - z‖ < δ / 4 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hz_ge : ε / 2 ≤ ‖z‖ := by
      have htri := norm_sub_norm_le yStar z
      linarith
    have hscaled_mem : ‖xStar‖⁻¹ • z ∈ Z := Z.smul_mem _ hzZ
    have hscaled_ge : ε / 2 ≤ ‖‖xStar‖⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      have hinv_ge : 1 ≤ ‖xStar‖⁻¹ := one_le_inv₀ hx_pos |>.mpr hx_le
      nlinarith
    have hmax_ge : 1 + δ ≤ max ‖uStar + ‖xStar‖⁻¹ • z‖ ‖uStar - ‖xStar‖⁻¹ • z‖ :=
      max_norm_ge_of_ge_t hu_norm (half_pos hε) (fun w hw ↦ by simpa using hz w hw)
        hscaled_mem hscaled_ge
    have hpos_z : ‖xStar + z‖ ≤ 1 + μ := by
      have hrew : xStar + z = (xStar + yStar) - (yStar - z) := by abel
      rw [hrew]
      linarith [norm_sub_le (xStar + yStar) (yStar - z)]
    have hneg_z : ‖xStar - z‖ ≤ 1 + μ := by
      have hrew : xStar - z = (xStar - yStar) + (yStar - z) := by abel
      rw [hrew]
      linarith [norm_add_le (xStar - yStar) (yStar - z)]
    have hmax_le : max ‖uStar + ‖xStar‖⁻¹ • z‖ ‖uStar - ‖xStar‖⁻¹ • z‖ ≤ ‖xStar‖⁻¹ * (1 + μ) := by
      refine max_le ?_ ?_
      · have hrew : uStar + ‖xStar‖⁻¹ • z = ‖xStar‖⁻¹ • (xStar + z) := by
          dsimp only [uStar]; rw [smul_add]
        rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        exact mul_le_mul_of_nonneg_left hpos_z (inv_nonneg.mpr hx_pos.le)
      · have hrew : uStar - ‖xStar‖⁻¹ • z = ‖xStar‖⁻¹ • (xStar - z) := by
          dsimp only [uStar]; rw [smul_sub]
        rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        exact mul_le_mul_of_nonneg_left hneg_z (inv_nonneg.mpr hx_pos.le)
    have hmul : (1 + δ) * ‖xStar‖ ≤ 1 + μ := by
      have := mul_le_mul_of_nonneg_left (hmax_ge.trans hmax_le) hx_pos.le
      have hrhs : ‖xStar‖ * (‖xStar‖⁻¹ * (1 + μ)) = 1 + μ := by field_simp [hx_pos.ne']
      linarith
    have hΔ_le_frac : Δ ≤ δ / (4 * (1 + δ)) := min_le_right _ _
    have hΔ_bound : (1 + δ) * Δ ≤ δ / 4 := by
      have h4 : 0 < 4 * (1 + δ) := by positivity
      have := mul_le_mul_of_nonneg_left hΔ_le_frac h4.le
      rw [mul_div_cancel₀ _ h4.ne'] at this
      linarith
    have hμ_le : μ ≤ δ / 4 := min_le_right _ _
    nlinarith
  · intro hsym
    rw [isWeakStarAMUC_iff]
    intro t ht
    obtain ⟨Δ₀, hΔ₀, hukk⟩ := isSymmetricUKKStar_iff.mp hsym (t / 2) (half_pos ht)
    set Δ : ℝ := min Δ₀ (1 / 2)
    have hΔ_pos : 0 < Δ := lt_min hΔ₀ (by norm_num)
    have hΔ_le_half : Δ ≤ 1 / 2 := min_le_right _ _
    set δ : ℝ := Δ / 2
    have hδ_pos : 0 < δ := half_pos hΔ_pos
    refine ⟨δ, hδ_pos, fun xStar hxStar ↦ ?_⟩
    let uStar : StrongDual ℝ X := (1 + δ)⁻¹ • xStar
    have hu_norm : ‖uStar‖ = (1 + δ)⁻¹ := by
      dsimp only [uStar]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), hxStar, mul_one]
    have hu_ball : uStar ∈ closedBall (0 : StrongDual ℝ X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hu_gt : 1 - Δ₀ < ‖uStar‖ := by
      rw [hu_norm]
      have h1 : (1 - Δ) * (1 + δ) < 1 := by dsimp only [δ]; nlinarith
      have h2 : 1 - Δ < (1 + δ)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by linarith : 0 < 1 + δ)]
        exact h1
      linarith [min_le_left Δ₀ (1 / 2)]
    obtain ⟨V, hV, hy_out⟩ := hukk uStar hu_ball hu_gt
    let w0 : WeakDual ℝ X := StrongDual.toWeakDual (𝕜 := ℝ) (E := X) uStar
    have hU1 : (fun w : WeakDual ℝ X ↦ w0 + w) ⁻¹' V ∈ 𝓝 (0 : WeakDual ℝ X) := by
      refine (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ?_
      simpa using hV
    have hU2 : (fun w : WeakDual ℝ X ↦ w0 - w) ⁻¹' V ∈ 𝓝 (0 : WeakDual ℝ X) := by
      refine (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds ?_
      simpa using hV
    obtain ⟨m, x, hsub⟩ :=
      exists_weakStarKerInterSubspace_subset_nhds_zero (Filter.inter_mem hU1 hU2)
    refine ⟨weakStarKerInterSubspace ℝ X x,
      weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X x, fun zStar hzStar ↦ ?_⟩
    let yStar : StrongDual ℝ X := (t * (1 + δ)⁻¹) • (zStar : StrongDual ℝ X)
    have hy_mem : yStar ∈ weakStarKerInterSubspace ℝ X x := Submodule.smul_mem _ _ zStar.2
    have hy_V := hsub yStar hy_mem
    have hy_ge : t / 2 ≤ ‖yStar‖ := by
      dsimp only [yStar]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.le (inv_nonneg.mpr (by linarith))),
        hzStar, mul_one]
      have h1 : 1 + δ ≤ 2 := by dsimp only [δ]; linarith
      have h2 : (2 : ℝ)⁻¹ ≤ (1 + δ)⁻¹ := inv_anti₀ (by linarith) h1
      have h3 : t * (2 : ℝ)⁻¹ ≤ t * (1 + δ)⁻¹ := mul_le_mul_of_nonneg_left h2 ht.le
      linarith
    have hpos_V : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (uStar + yStar) ∈ V := by
      rw [map_add]; exact hy_V.1
    have hneg_V : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (uStar - yStar) ∈ V := by
      rw [map_sub]; exact hy_V.2
    have hout := hy_out yStar hy_ge
    have hgt1 : 1 < max ‖uStar + yStar‖ ‖uStar - yStar‖ := by
      rcases hout with hnot | hnot
      · have hnotB : uStar + yStar ∉ closedBall (0 : StrongDual ℝ X) 1 := fun hB ↦ hnot ⟨hpos_V, hB⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotB
        exact hnotB.trans_le (le_max_left _ _)
      · have hnotB : uStar - yStar ∉ closedBall (0 : StrongDual ℝ X) 1 := fun hB ↦ hnot ⟨hneg_V, hB⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotB
        exact hnotB.trans_le (le_max_right _ _)
    have hrew_pos : uStar + yStar = (1 + δ)⁻¹ • (xStar + t • (zStar : StrongDual ℝ X)) := by
      dsimp only [uStar, yStar]
      rw [smul_add, smul_smul, mul_comm]
    have hrew_neg : uStar - yStar = (1 + δ)⁻¹ • (xStar - t • (zStar : StrongDual ℝ X)) := by
      dsimp only [uStar, yStar]
      rw [smul_sub, smul_smul, mul_comm]
    rw [hrew_pos, hrew_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))] at hgt1
    have hmax_eq : max ((1 + δ)⁻¹ * ‖xStar + t • (zStar : StrongDual ℝ X)‖)
        ((1 + δ)⁻¹ * ‖xStar - t • (zStar : StrongDual ℝ X)‖) =
        (1 + δ)⁻¹ * max ‖xStar + t • (zStar : StrongDual ℝ X)‖
          ‖xStar - t • (zStar : StrongDual ℝ X)‖ :=
      (mul_max_of_nonneg _ _ (inv_nonneg.mpr (by linarith))).symm
    rw [hmax_eq] at hgt1
    have hmul := mul_lt_mul_of_pos_left hgt1 (by linarith : 0 < 1 + δ)
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at hmul
    simpa using hmul.le

/-- **Lemma 3.6** (`L560–564`): for a separable Banach space `X`, `StrongDual ℝ X` is `AMUC^*`
if and only if it satisfies the sequential symmetric `UKK^*` condition. -/
theorem isWeakStarAMUC_iff_sequential_symmetricUKKStar
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] :
    IsWeakStarAMUC ℝ X ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ xStar : StrongDual ℝ X, 1 - δ < ‖xStar‖ →
        ∀ seq : ℕ → StrongDual ℝ X,
          (∀ y : X, Tendsto (fun k ↦ seq k y) atTop (𝓝 0)) →
          (∀ k : ℕ, ε ≤ ‖seq k‖) →
          ∃ k : ℕ, 1 < ‖xStar + seq k‖ ∨ 1 < ‖xStar - seq k‖ := by
  constructor
  · intro hamuc ε hε
    obtain ⟨δ₁, hδ₁, hev⟩ := eventually_max_norm_gt_of_isWeakStarAMUC hamuc hε
    set δ : ℝ := δ₁ / (2 * (1 + δ₁))
    have hδ_pos : 0 < δ := div_pos hδ₁ (by positivity)
    have hδ_lt : δ < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun xStar hx_gt seq hnull hnorm ↦ ?_⟩
    by_cases hx_le : ‖xStar‖ ≤ 1
    · have hx_pos : 0 < ‖xStar‖ := by linarith
      let uStar : StrongDual ℝ X := ‖xStar‖⁻¹ • xStar
      have hu_norm : ‖uStar‖ = 1 := by
        dsimp only [uStar]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      let seq' : ℕ → StrongDual ℝ X := fun k ↦ ‖xStar‖⁻¹ • seq k
      have hseq'_null : ∀ y : X, Tendsto (fun k ↦ seq' k y) atTop (𝓝 0) := fun y ↦ by
        have h1 := (hnull y).const_mul (‖xStar‖⁻¹)
        simpa [seq', mul_zero] using h1
      have hseq'_norm (k : ℕ) : ε ≤ ‖seq' k‖ := by
        dsimp only [seq']
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        have hinv_ge : 1 ≤ ‖xStar‖⁻¹ := (one_le_inv₀ hx_pos).mpr hx_le
        nlinarith [hnorm k]
      obtain ⟨k, hk⟩ := (hev uStar hu_norm seq' hseq'_null hseq'_norm).exists
      have hrew_pos : uStar + seq' k = ‖xStar‖⁻¹ • (xStar + seq k) := by
        dsimp only [uStar, seq']; rw [smul_add]
      have hrew_neg : uStar - seq' k = ‖xStar‖⁻¹ • (xStar - seq k) := by
        dsimp only [uStar, seq']; rw [smul_sub]
      rw [hrew_pos, hrew_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hx_pos.le)] at hk
      have hmul := mul_lt_mul_of_pos_left hk hx_pos
      rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at hmul
      have hprod : 1 < (1 - δ) * (1 + δ₁) := by
        have h1 : δ * (1 + δ₁) = δ₁ / 2 := by
          dsimp only [δ]; field_simp [show 1 + δ₁ ≠ 0 by linarith]
        nlinarith
      have hgt : 1 < max ‖xStar + seq k‖ ‖xStar - seq k‖ := by nlinarith
      exact ⟨k, lt_max_iff.mp hgt⟩
    · have hx_gt1 : 1 < ‖xStar‖ := lt_of_not_ge hx_le
      have h2 : 2 * ‖xStar‖ ≤ ‖xStar + seq 0‖ + ‖xStar - seq 0‖ := by
        have hsum : (2 : ℝ) • xStar = (xStar + seq 0) + (xStar - seq 0) := by
          rw [two_smul]; abel
        have hnorm2 : ‖(2 : ℝ) • xStar‖ = 2 * ‖xStar‖ := by rw [norm_smul, Real.norm_ofNat]
        linarith [hnorm2 ▸ hsum ▸ norm_add_le (xStar + seq 0) (xStar - seq 0)]
      have hgt : 1 < max ‖xStar + seq 0‖ ‖xStar - seq 0‖ := by
        linarith [le_max_left ‖xStar + seq 0‖ ‖xStar - seq 0‖,
          le_max_right ‖xStar + seq 0‖ ‖xStar - seq 0‖]
      exact ⟨0, lt_max_iff.mp hgt⟩
  · intro hseq
    refine isWeakStarAMUC_of_sequential_separable fun t ht ↦ ?_
    obtain ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, hprop⟩ := hseq (t / 2) (half_pos ht)
    set δ : ℝ := min δ₀ (1 / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    set c : ℝ := 1 - δ / 2
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc_lt1 : c < 1 := by dsimp only [c]; linarith
    have hc_gt : 1 - δ₀ < c := by
      have : δ ≤ δ₀ := min_le_left _ _
      dsimp only [c]; linarith
    have hc_ge_half : 1 / 2 ≤ c := by dsimp only [c]; linarith
    set η : ℝ := (c⁻¹ - 1) / 2
    have hc_inv_gt : 1 < c⁻¹ := one_lt_inv₀ hc_pos |>.mpr hc_lt1
    have hη_pos : 0 < η := half_pos (sub_pos.mpr hc_inv_gt)
    refine ⟨η, hη_pos, fun xStar hxStar seq hnull hnorm ↦ ?_⟩
    have hfreq : ∃ᶠ k in atTop, c⁻¹ ≤ max ‖xStar + seq k‖ ‖xStar - seq k‖ := by
      rw [Filter.frequently_atTop]
      intro N
      let seqN : ℕ → StrongDual ℝ X := fun k ↦ c • seq (k + N)
      have hseqN_null : ∀ y : X, Tendsto (fun k ↦ seqN k y) atTop (𝓝 0) := fun y ↦ by
        have hshift : Tendsto (fun k ↦ seq (k + N) y) atTop (𝓝 0) :=
          (hnull y).comp (tendsto_add_atTop_nat N)
        simpa [seqN, mul_zero] using hshift.const_mul c
      have hseqN_norm (k : ℕ) : t / 2 ≤ ‖seqN k‖ := by
        dsimp only [seqN]
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hnorm (k + N)]
        nlinarith
      have hcx_gt : 1 - δ₀ < ‖c • xStar‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hxStar, mul_one]; exact hc_gt
      obtain ⟨k, hk⟩ := hprop (c • xStar) hcx_gt seqN hseqN_null hseqN_norm
      have hk_max : 1 < max ‖c • xStar + seqN k‖ ‖c • xStar - seqN k‖ := lt_max_iff.mpr hk
      have hrew1 : c • xStar + seqN k = c • (xStar + seq (k + N)) := by
        dsimp only [seqN]; rw [smul_add]
      have hrew2 : c • xStar - seqN k = c • (xStar - seq (k + N)) := by
        dsimp only [seqN]; rw [smul_sub]
      rw [hrew1, hrew2, norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le,
        ← mul_max_of_nonneg _ _ hc_pos.le] at hk_max
      have hge : c⁻¹ < max ‖xStar + seq (k + N)‖ ‖xStar - seq (k + N)‖ := by
        have := mul_lt_mul_of_pos_left hk_max (inv_pos.mpr hc_pos)
        rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
      exact ⟨k + N, Nat.le_add_left N k, hge.le⟩
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ max ‖xStar + seq k‖ ‖xStar - seq k‖) :=
      ⟨1 + t, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ max_le
        (by calc ‖xStar + seq k‖ ≤ ‖xStar‖ + ‖seq k‖ := norm_add_le _ _
              _ = 1 + t := by rw [hxStar, hnorm k])
        (by calc ‖xStar - seq k‖ ≤ ‖xStar‖ + ‖seq k‖ := norm_sub_le _ _
              _ = 1 + t := by rw [hxStar, hnorm k]))⟩
    have hlim_ge := Filter.le_limsup_of_frequently_le hfreq hbdd
    dsimp only [η]
    linarith

end SymmetricUKKStar

end Papers.arxiv_2104_10494

end
